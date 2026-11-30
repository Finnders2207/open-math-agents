"""Exact certificates for the four Vega hosts at minimum degree 12/35."""
import json
from fractions import Fraction
from itertools import combinations_with_replacement
from math import lcm
from pathlib import Path


def vega_two(mu, nu):
    # Core 0,...,4 followed by a,b,c,u,v,w,x,y.
    edges = set()

    def add(u, v):
        edges.add(tuple(sorted((u, v))))

    for v in range(5):
        add(v, (v + 2) % 5)
        add(v, 5 + v // 2)
        add(v, 8 + v // 2)
    for j in range(3):
        for k in range(3):
            if j != k:
                add(5 + j, 8 + k)
        add(5 + j, 11)
        add(8 + j, 12)
    add(11, 12)
    keep = [v for v in range(13) if not ((mu and v == 12) or (nu and v == 3))]
    return [[int(tuple(sorted((u, v))) in edges) for v in keep] for u in keep]


def inverse(matrix):
    n = len(matrix)
    rows = [[Fraction(x) for x in row] + [Fraction(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = rows[j][j]
        rows[j] = [x / scale for x in rows[j]]
        for i in range(n):
            if i != j:
                factor = rows[i][j]
                rows[i] = [a - factor * b for a, b in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def check(mu, nu, orders):
    adjacency = vega_two(mu, nu)
    n = len(adjacency)
    k = 12 - mu - nu
    delta = Fraction(12, 35)
    inv = inverse(adjacency)
    omega = [k * sum(row) for row in inv]
    assert all(x > 0 and x.denominator == 1 for x in omega)
    assert sum(omega) == 3 * k - 1
    slack = k - delta * sum(omega)
    assert slack >= 0
    points = [[delta * omega[v] / k + slack * inv[v][j] / omega[j]
               for v in range(n)] for j in range(n)]
    assert all(min(p) >= 0 and sum(p) == 1 for p in points)
    denom = lcm(2, *(x.denominator for p in points for x in p))
    points = [[int(x * denom) for x in p] for p in points]
    pairs = list(combinations_with_replacement(range(n), 2))
    totals = [0] * len(pairs)
    edges = [(u, v) for u in range(n) for v in range(n) if adjacency[u][v]]
    total_weight = 0
    for weight, order in orders:
        assert type(weight) is int and weight > 0 and sorted(order) == list(range(n))
        total_weight += weight
        selections = []
        for point in points:
            half = [0] * n
            remaining = denom // 2
            for v in order:
                half[v] = min(point[v], remaining)
                remaining -= half[v]
            assert remaining == 0 and sum(half) * 2 == denom
            selections.append(half)
        for idx, (i, j) in enumerate(pairs):
            totals[idx] += weight * sum(selections[i][u] * selections[j][v] for u, v in edges)
    assert total_weight > 0
    maximum = Fraction(max(totals), 2 * denom**2 * total_weight)
    assert maximum <= Fraction(1, 50)
    print(f'Vega(2,{mu},{nu}) upper bound {maximum}')


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('vega-minimum-degree.json').read_text())
    assert sorted((row['mu'], row['nu']) for row in data) == [(0, 0), (0, 1), (1, 0), (1, 1)]
    for row in data:
        check(row['mu'], row['nu'], row['orders'])
