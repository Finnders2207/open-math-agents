"""Verify the finite reduction for dense sparse halves with exact arithmetic."""
import json
from fractions import Fraction as F
from itertools import combinations, permutations
from math import lcm
from pathlib import Path

from check_vega_minimum_degree import inverse, vega_two


BALANCED = (F(1, 9),) * 9 + (F(0),) * 2
CROWN = (F(0),) * 3 + (F(1, 6),) * 6 + (F(0),) * 2
STARS = [tuple(F(j < 9 and j % 3 == v, 3) for j in range(11)) for v in range(3)]


def blend(p, q, part):
    return tuple((1 - part) * a + part * b for a, b in zip(p, q))


def group(j):
    return j // 2 if j < 5 else j - 2


def special_neighbors(j, nu):
    if j == 0:
        return {1, 3, 6}
    if j == (1 if nu else 3):
        return {2, 3, 6} if nu else {0, 4, 7}
    if 5 <= j < 11:
        side, color = divmod(j - 5, 3)
        return {color, 9 + side} | {3 + 3 * (1 - side) + v for v in range(3) if v != color}
    return {3, 4, 5, 10} if j == 11 else {6, 7, 8, 9}


def signed_points(mu, nu, index):
    a = vega_two(mu, nu)
    keep = [j for j in range(13) if not ((mu and j == 12) or (nu and j == 3))]
    inv = inverse(a)
    k = 12 - mu - nu
    omega = [k * sum(row) for row in inv]
    assert omega == [[1 + nu, 3 - nu, 3, 1 - nu, 3, 4, 4 - nu, 3,
                      4 - mu, 4 - mu - nu, 3 - mu, 1 + mu, 1 - mu][j] for j in keep]
    coeff = {}
    points = {}
    for col, j in enumerate(keep):
        raw = [(w / k + row[col] / omega[col]) / 3 for w, row in zip(omega, inv)]
        q = tuple(sum((v for v, u in zip(raw, keep) if group(u) == g), F(0)) for g in range(11))
        if j < 5 and j not in {0, 1 if nu else 3}:
            assert q == BALANCED
            continue
        assert all(a[col][v] == (group(u) in special_neighbors(j, nu)) for v, u in enumerate(keep))
        c = tuple(3 * omega[col] * (v - b) for v, b in zip(q, BALANCED))
        coeff[j] = c
        wi = omega[col] + (3 * (index - 2) if 5 <= j < 11 else 0)
        points[j] = tuple(b + x / (3 * wi) for b, x in zip(BALANCED, c))
    # Both sides of the projection identity are affine on normalized populations.
    for u in keep:
        g = group(u)
        for h in range(11):
            val = BALANCED[h] + sum(c[h] * (int(g in special_neighbors(j, nu)) - F(1, 3))
                                      for j, c in coeff.items())
            assert val == int(g == h)
    return points


def cloud(index):
    out = {BALANCED}
    stars = set(STARS) | {blend(p, q, F(1, 2)) for p, q in combinations(STARS, 2)}
    signed_apices = []
    for side in range(2):
        p = [F(0)] * 11
        p[3 + 3 * side:6 + 3 * side] = [F(1, 3)] * 3
        p[9 + side], p[10 - side] = F(1, 3), F(-1, 3)
        signed_apices.append(tuple(p))
    assert blend(*signed_apices, F(1, 2)) == CROWN

    for mu in range(2):
        for nu in range(2):
            points = signed_points(mu, nu, index)
            assert all(q in stars for j, q in points.items() if j < 5)
            assert points[11] == (CROWN if mu else signed_apices[0])
            if not mu:
                assert points[12] == signed_apices[1]
            for j, q in points.items():
                if not 5 <= j < 11:
                    continue
                regular = [q]
                if not mu:
                    for side, p in enumerate(signed_apices):
                        mass = q[10 - side]
                        regular.append(blend(q, p, 3 * mass / (1 + 3 * mass)))
                for z in regular:
                    assert min(z) >= 0 and sum(z) == 1
                    for perm in permutations(range(3)):
                        for swap in (False, True):
                            sides = [0, 2, 1] if swap else [0, 1, 2]
                            indices = [3*s + v for s in sides for v in perm]
                            indices += [10, 9] if swap else [9, 10]
                            out.add(tuple(z[k] for k in indices))
    return sorted(out)


def edge_weights(pair):
    edges = {edge: 3 for edge in combinations(range(3), 2)}
    edges[pair] = 2
    for j in range(3):
        for edge in ((j, 3+j), (j, 6+j), (3+j, 9), (6+j, 10)):
            edges[edge] = 3
        for k in range(3):
            if k != j:
                edges[3+j, 6+k] = 3
    edges[9, 10] = 3
    return edges


def cell_points(cell, population_cloud):
    fixed = [STARS[0], blend(STARS[0], STARS[1], F(1, 2)), BALANCED, CROWN]
    all_points = set()
    for p in cell:
        offset = tuple(sum(p[i] * fixed[i][j] for i in (0, 1, 3)) for j in range(11))
        for b in population_cloud:
            all_points.add(tuple(a + p[2] * x for a, x in zip(offset, b)))
    return sorted(all_points)


def leaf_bound(orders, population, edges):
    denom = lcm(2, *(x.denominator for p in population for x in p))
    P = [tuple(int(x * denom) for x in p) for p in population]
    # Accumulate all mixed bilinear coefficients with a common denominator.
    totals = [[0] * (i + 1) for i in range(len(P))]
    total_weight = 0
    for weight, order in orders:
        assert type(weight) is int and weight > 0 and sorted(order) == list(range(11))
        total_weight += weight
        halves = []
        for p in P:
            f = [0] * 11
            rem = denom // 2
            for j in order:
                f[j] = min(p[j], rem)
                rem -= f[j]
            assert rem == 0
            halves.append(f)
        for i, f in enumerate(halves):
            adj = [0] * 11
            for (u, v), w in edges.items():
                adj[u] += w * f[v]
                adj[v] += w * f[u]
            nonzero = [(j, weight*x) for j, x in enumerate(adj) if x]
            for j in range(i + 1):
                totals[i][j] += sum(x * halves[j][v] for v, x in nonzero)
    assert total_weight
    maximum = F(max(map(max, totals)), 6 * denom**2 * total_weight)
    assert maximum <= F(1, 50), maximum
    return maximum


def verify(tree, cell, population_cloud, edges):
    if isinstance(tree, list):
        return 1, leaf_bound(tree, cell_points(cell, population_cloud), edges)
    j, k = tree['edge']
    assert 0 <= j < 4 and 0 <= k < 4 and j != k and len(tree['children']) == 2
    midpoint = blend(cell[j], cell[k], F(1, 2))
    parts = []
    for vertex, child in zip((j, k), tree['children']):
        subcell = cell.copy()
        subcell[vertex] = midpoint
        parts.append(verify(child, subcell, population_cloud, edges))
    return sum(t[0] for t in parts), max(t[1] for t in parts)


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('vega-tail.json').read_text())
    index = data['index']
    assert type(index) is int and index >= 2
    C = cloud(index)
    cell = [tuple(F(j == k) for k in range(4)) for j in range(4)]
    assert sorted(tuple(pair) for pair, tree in data['cases']) == list(combinations(range(3), 2))
    for pair, tree in data['cases']:
        count, maximum = verify(tree, cell, C, edge_weights(tuple(pair)))
        print(f'index >= {index}, pair {pair}, {count} cells, maximum {maximum}', flush=True)
