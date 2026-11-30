"""Independent finite checks for the induced matching, cycle and balanced-cut bounds."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def triangle_free_graphs(n):
    if n == 0:
        yield ()
        return
    for rows in triangle_free_graphs(n - 1):
        for mask in range(1 << (n - 1)):
            if any(mask >> i & 1 and row & mask for i, row in enumerate(rows)):
                continue
            yield tuple(row | ((mask >> i & 1) << (n - 1)) for i, row in enumerate(rows)) + (mask,)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def half_and_cut(rows):
    n = len(rows)
    neighbours = [(i, j) for i, row in enumerate(rows) for j in bits(row) if i < j]
    best_half, best_signed = None, None
    for full in combinations(range(n), n // 2):
        occupied = set(full)
        for extra in (set(range(n)) - occupied if n % 2 else [None]):
            weights = [2 * (i in occupied) + (i == extra) for i in range(n)]
            half = sum(weights[i] * weights[j] for i, j in neighbours)
            signed = sum((weights[i] - 1) * (weights[j] - 1) for i, j in neighbours)
            best_half = half if best_half is None else min(best_half, half)
            best_signed = signed if best_signed is None else min(best_signed, signed)
    return F(best_half, 4*n*n), F(-best_signed, n*n)


def pentagons(rows):
    # Each unordered cycle once. A pentagon is induced in a triangle-free graph.
    for a in range(len(rows)):
        for b in bits(rows[a]):
            if b <= a:
                continue
            for c in bits(rows[b]):
                if c <= a:
                    continue
                for d in bits(rows[c]):
                    if d <= a or d == b:
                        continue
                    for e in bits(rows[d] & rows[a]):
                        if e > b and e != c:
                            yield (a, b, c, d, e)


def graph_check(rows):
    n = len(rows)
    all_vertices = (1 << n) - 1
    deg = [row.bit_count() for row in rows]
    rho = F(sum(deg), n*n)
    if not rho:
        return
    edges = [(i, j) for i, row in enumerate(rows) for j in bits(row) if i < j]
    maximum = max(deg)
    matching = residual = path = square = pentagon_mass = 0
    sum_residual_squares = 0
    for a, b in edges:
        outside = all_vertices ^ (rows[a] | rows[b])
        sum_residual_squares += 2 * outside.bit_count()**2
        matching += 4*sum(1 for u, v in edges if outside >> u & 1 and outside >> v & 1)
        residual += 2*sum((rows[u] & outside).bit_count() for u in bits(outside))
        for u in bits(outside):
            pentagon_mass += 2*(rows[u] & rows[a]).bit_count()*(rows[u] & rows[b]).bit_count()
        square += 2*sum((rows[u] & rows[b]).bit_count() for u in bits(rows[a]))
        path += 2*deg[a]*deg[b]
    assert matching == residual == sum(deg)**2 - 4*path + 2*square
    cycles = list(pentagons(rows))
    assert pentagon_mass == 10*len(cycles)
    singles = zero_edges = 0
    for cycle in cycles:
        root = sum(1 << i for i in cycle)
        types = [(row & root).bit_count() for row in rows]
        singles += types.count(1)
        zero_edges += sum(1 for i, j in edges if not types[i] or not types[j])
        labels = {v: next(i for i in range(5) if rows[v] >> cycle[(i-1) % 5] & 1
                           and rows[v] >> cycle[(i+1) % 5] & 1)
                  for v, t in enumerate(types) if t == 2}
        assert all((labels[i]-labels[j]) % 5 in (1, 4)
                   for i, j in edges if i in labels and j in labels)
    # Labelled expectations after clearing the vertex-normalization powers.
    assert 40*singles <= 5*maximum**2*matching
    assert 10*zero_edges <= 5*maximum**3*matching
    beta, gain = half_and_cut(rows)
    assert gain >= rho**3 / (2*(1-2*rho/3)**2)
    if rho < F(1, 2):
        m, c = F(matching, n**4), F(square, n**4)
        assert 8*beta <= rho - 2*c/rho - (m/rho)**3/(2*(1-2*rho)**2)
        s = F(sum_residual_squares, n**4)/rho
        assert s == 1 - 4*F(sum(x*x for x in deg), n**3)/rho + 2*F(sum(x**3 for x in deg) + path, n**4)/rho
        internal = m/rho
        if internal:
            assert 8*beta <= rho - 2*c/rho - internal**3/((s-2*internal/3)**2 + internal**2)
        if min(deg) == maximum:
            r, internal = 1-2*rho, m/rho
            assert 8*beta <= rho - 2*c/rho - internal**3/(r**4*(1-2*internal/(3*r*r))**2)


def cycle_check(masses):
    m, total = len(masses), sum(masses)
    k = m//2
    alternating = [set((i+2*j) % m for j in range(k)) for i in range(m)]
    sums = [sum(masses[j] for j in a) for a in alternating]
    for p in [F(1, 2), (F(k, m)+F(1, 2))/2]:
        gaps = [p*total-s for s in sums]
        if min(gaps) <= 0:
            continue
        fractions = []
        for i, a in enumerate(alternating):
            j = (i-1) % m
            assert masses[j] == gaps[i] + gaps[(i+1) % m] + (1-2*p)*total
            q = gaps[i]/masses[j]
            f = [int(v in a) for v in range(m)]
            f[j] = q
            assert 0 < q <= 1 and sum(x*y for x, y in zip(masses, f)) == p*total
            assert [v for v in range(m) if f[v]*f[(v+1) % m]] == [j]
            fractions.append(q)
        assert 1/sum(1/q for q in fractions) <= p-F(k, m)


if __name__ == '__main__':
    count = 0
    for graph in triangle_free_graphs(6):
        graph_check(graph)
        count += 1
    rng = Random(128)
    extra = 0
    for n in range(7, 13):
        for _ in range(20):
            rows = [0]*n
            pairs = list(combinations(range(n), 2))
            rng.shuffle(pairs)
            for i, j in pairs:
                if not rows[i] & rows[j] and rng.randrange(4):
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
            graph_check(rows)
            extra += 1
    weights = 0
    for m in (3, 5, 7, 9, 11):
        cases = [tuple([1]*m)] + [tuple(rng.randrange(1, 8) for _ in range(m)) for _ in range(200)]
        if m <= 7:
            cases.extend(product((1, 2, 3), repeat=m))
        for case in cases:
            cycle_check(case)
            weights += 1
    d, c = F(3, 10), F(23, 1250)
    r, internal = 1-2*d, d-4*d*d+2*c/d
    value = d - 2*c/d - internal**3/(r**4*(1-2*internal/(3*r*r))**2)
    assert value == F(8476141, 53067000) < F(4,25)
    lower, upper = F(14,225), F(4,25)
    irregular = d - 2*F(19,1000)/d - lower**3/((upper-2*lower/3)**2+lower**2)
    assert irregular == F(979,6123) < F(4,25)
    assert F(11000,10800)*(1-F(25,27500))**2 > 1
    print(f'PASS: {count} labelled six-vertex graphs, {extra} larger graphs, {weights} cycle weightings.')
