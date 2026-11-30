"""Exact certificate for the Clebsch and climbable cases of the regular P6-free theorem."""
from fractions import Fraction as F
from itertools import combinations
from math import lcm

VERTICES = [v for v in range(32) if v.bit_count() % 2 == 0]
DIRECTIONS = [31 ^ (1 << i) for i in range(5)]
INDEX = {v: i for i, v in enumerate(VERTICES)}
CLEBSCH = [sum(1 << INDEX[v ^ d] for d in DIRECTIONS) for v in VERTICES]


def induced(rows, mask):
    keep = [i for i in range(len(rows)) if mask >> i & 1]
    return [sum(1 << j for j, v in enumerate(keep) if rows[u] >> v & 1) for u in keep]


def orbits():
    # Every generator preserves Hamming distance four, hence adjacency.
    perms = [[INDEX[v ^ t] for v in VERTICES] for t in VERTICES[1:]]
    for i in range(4):
        perms.append([INDEX[v ^ ((((v >> i) ^ (v >> (i+1))) & 1) * (3 << i))] for v in VERTICES])
    tables = []
    for perm in perms:
        assert sorted(perm) == list(range(16))
        assert all((CLEBSCH[i] >> j & 1) == (CLEBSCH[perm[i]] >> perm[j] & 1)
                   for i in range(16) for j in range(16))
        low = [sum(1 << perm[j] for j in range(8) if s >> j & 1) for s in range(256)]
        high = [sum(1 << perm[j+8] for j in range(8) if s >> j & 1) for s in range(256)]
        tables.append((low, high))
    seen = {0}
    for mask in range(1, 1 << 16):
        if mask in seen:
            continue
        group = [mask]
        seen.add(mask)
        for s in group:
            for low, high in tables:
                t = low[s & 255] | high[s >> 8]
                if t not in seen:
                    group.append(t)
                    seen.add(t)
        yield mask, len(group)
    assert len(seen) == 65536


def solve(equations):
    mat = [list(map(F, row)) for row in equations]
    n = len(mat[0])-1
    pivot = []
    for j in range(n):
        i = len(pivot)
        q = next((k for k in range(i, len(mat)) if mat[k][j]), None)
        if q is None:
            continue
        mat[i], mat[q] = mat[q], mat[i]
        row = [x / mat[i][j] for x in mat[i]]
        mat[i] = row
        for k, other in enumerate(mat):
            if k != i and other[j]:
                mat[k] = [x-other[j]*v for x, v in zip(other, row)]
        pivot.append(j)
    if any(row[-1] and not any(row[:-1]) for row in mat):
        return None
    free = [j for j in range(n) if j not in pivot]
    def evaluate(t):
        x = [t if j in free else F(0) for j in range(n)]
        for j, row in zip(pivot, mat):
            x[j] = row[-1] - sum(row[k]*x[k] for k in free)
        return x
    return free, evaluate


def optimum(rows, weights):
    # For any full set, store its mass and its unordered internal edge cost.
    n = len(rows)
    mass = [0]*(1 << n)
    cost = [0]*(1 << n)
    for mask in range(1, 1 << n):
        bit = mask & -mask
        i = bit.bit_length()-1
        rest = mask ^ bit
        mass[mask] = mass[rest] + weights[i]
        cost[mask] = cost[rest] + weights[i]*mass[rest & rows[i]]
    total = sum(weights)
    best = total*total
    for mask in range(1 << n):
        gap = total-2*mass[mask]
        if gap < 0:
            continue
        for i in range(n):
            if mask >> i & 1 or gap > 2*weights[i]:
                continue
            best = min(best, 2*cost[mask] + gap*mass[mask & rows[i]])
    return F(best, 2*total*total)


def v8_map(rows, labels):
    return all((labels[i]-labels[j]) % 8 in (1, 4, 7)
               for i, row in enumerate(rows) for j in range(i) if row >> j & 1)


def check_climbable():
    # Vertex order a1,b1,c1,a2,b2,c2,A*,B*.
    edges = [(0,4),(3,1),(0,2),(1,2),(3,5),(4,5),(0,7),(3,7),(6,1),(6,4),(6,7)]
    rows = [sum(1 << (v if i == u else u) for u, v in edges if i in (u,v)) for i in range(8)]
    assert v8_map(rows, [0,2,1,6,4,5,3,7])


def check_line(mask, rows, free, evaluate):
    assert len(free) == 1
    left, right = evaluate(0), evaluate(F(1, 2))
    if mask == 0x17bc:
        assert any(a == b == 0 for a, b in zip(left, right))
        return
    if mask == 0x776:
        assert v8_map(rows, [3,7,5,0,2,1,6,4])
        return
    assert mask == 0x3ffc and all({a,b} == {0, F(1,2)} for a,b in zip(left,right))
    assert sum(left) == sum(right) == 3
    def test(s, mask_full, pivot):
        w = [((1-s)*x+s*y)/3 for x, y in zip(left, right)]
        z = [v if mask_full >> i & 1 else 0 for i, v in enumerate(w)]
        if pivot is not None:
            assert not (mask_full >> pivot & 1)
            z[pivot] = F(1,2)-sum(z)
        feasible = all(0 <= a <= b for a, b in zip(z,w)) and sum(z) == F(1,2)
        value = sum(z[i]*z[j] for i,j in combinations(range(12),2) if rows[i] >> j & 1)
        return feasible, value
    intervals = [
        (F(0), F(1,3), 1365, None, lambda s:s*(1-s)/12),
        (F(1,3), F(1,2), 55, 3, lambda s:(1-s)/36),
        (F(1,2), F(2,3), 63, 8, lambda s:s/36),
        (F(2,3), F(1), 1365, None, lambda s:s*(1-s)/12),
    ]
    for lo, hi, full, pivot, polynomial in intervals:
        # Linear feasibility at endpoints suffices; three points identify each quadratic.
        for s in [lo,(lo+hi)/2,hi]:
            feasible, value = test(s, full, pivot)
            assert feasible and value == polynomial(s) and value <= F(1,54)


def three_colourable(rows):
    order = sorted(range(len(rows)), key=lambda i:-rows[i].bit_count())
    colours = [0,0,0]
    def visit(k):
        if k == len(order):
            return True
        v = order[k]
        for j, used in enumerate(colours):
            if not used & rows[v]:
                colours[j] = used | (1 << v)
                if visit(k+1):
                    return True
                colours[j] = used
                if not used:
                    break
        return False
    return visit(0)


if __name__ == '__main__':
    check_climbable()
    assert all(row.bit_count() == 5 for row in CLEBSCH)
    for i,j in combinations(range(16),2):
        assert (CLEBSCH[i] & CLEBSCH[j]).bit_count() == (0 if CLEBSCH[i] >> j & 1 else 2)
        if CLEBSCH[i] >> j & 1:
            exterior = 65535 ^ (CLEBSCH[i] | CLEBSCH[j])
            assert exterior.bit_count() == 6
            assert all((CLEBSCH[v] & exterior).bit_count() == 1 for v in range(16) if exterior >> v & 1)
    for i in range(5):
        sign = [1 if v >> i & 1 else -1 for v in VERTICES]
        assert all(sum(sign[j] for j in range(16) if row >> j & 1) == -3*sign[u]
                   for u,row in enumerate(CLEBSCH))
    rho_cap, minimum = F(49,150), F(3,10)
    assert 2*rho_cap-F(4,5)+(4*rho_cap-2*minimum-F(8,25))/3 == -F(4,225)
    total = fixed = orbit_count = 0
    lines, equality, four_chromatic = set(), set(), []
    for mask, size in orbits():
        total += size
        orbit_count += 1
        rows = induced(CLEBSCH, mask)
        if any(i != j and not (a & ~b) for i,a in enumerate(rows) for j,b in enumerate(rows)):
            continue
        solution = solve([[(row >> j) & 1 for j in range(len(rows))]+[1] for row in rows])
        if solution is None:
            continue
        free, evaluate = solution
        if free:
            lines.add(mask)
            assert three_colourable(rows)
            check_line(mask, rows, free, evaluate)
            continue
        x = evaluate(0)
        if min(x) <= 0:
            continue
        fixed += 1
        den = lcm(*(v.denominator for v in x))
        weights = [int(den*v) for v in x]
        beta = optimum(rows, weights)
        assert beta <= F(1,50)
        if F(den,sum(weights)) < F(5,16) and mask != 0x177e:
            assert beta == 0
        if beta == F(1,50):
            assert len(set(weights)) == 1
            if mask == 0x358:
                assert len(rows) == 5 and all(r.bit_count() == 2 for r in rows)
            if mask == 0x177e:
                assert len(rows) == 10 and all(r.bit_count() == 3 for r in rows)
                assert all((rows[i] & rows[j]).bit_count() == (0 if rows[i] >> j & 1 else 1)
                           for i,j in combinations(range(10),2))
            equality.add(mask)
        if not three_colourable(rows):
            four_chromatic.append((hex(mask),F(den,sum(weights)),beta))
    assert total == 65535 and fixed == 18
    assert lines == {0x776,0x17bc,0x3ffc} and equality == {0x358,0x177e}
    assert len(four_chromatic) == 6
    print(f'PASS: {total} nonempty supports, {orbit_count} orbits, {fixed} positive isolated solutions, 3 singular systems.')
    for mask,d,beta in four_chromatic:
        print(f'{mask}: d={d}, beta={beta}')
