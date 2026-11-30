"""Verify the two unbounded four-colour sparse-half families with exact arithmetic."""
import gzip
import json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

from check_vega_finite import verify

# Numerators share a denominator within each row. The order is used by the
# certificate; the full vertex set is recomputed below from the inequalities.
TIPS = {
    4: [(1,0,0,0,0), (3,0,1,1,1), (6,0,1,0,1), (12,1,0,1,0), (15,1,1,1,0)],
    5: [(1,0,0,0,0,0), (6,0,1,0,1,0), (3,0,1,1,1,0), (18,0,1,1,1,1),
        (15,0,0,1,1,1), (18,1,1,1,1,0), (15,1,1,1,0,0)],
}


def populations(x):
    shift = (1-3*sum(x))/F(6)
    side = [sum(x[i::3]) + shift for i in range(3)]
    return (*x, *side, *side)


def upper_graph(h):
    groups = [(i % 3, 'W', i) for i in range(h)]
    groups += [(i, colour, 0) for colour in ('U', 'V') for i in range(3)]

    def adjacent(p, q):
        i, a, c = p
        j, b, d = q
        if a == b == 'W':
            return abs(c-d) % 3 == 1
        if 'W' in (a, b):
            return i == j
        return a != b and (i != j or i == 2)

    return [[int(adjacent(p,q)) for p in groups] for q in groups]


def halfspaces(h, graph):
    def gaps(x):
        w = populations(x)
        endpoints = x[0] + (x[4] if h == 5 else 0)
        degrees = [sum(u*b for u,b in zip(w,row))-F(1,3) for row in graph]
        return [*x, 1-sum(x), *w[h:h+3], *degrees, w[h+2]-2*endpoints]

    origin = gaps([0]*h)
    at_units = [gaps([int(i == j) for i in range(h)]) for j in range(h)]
    inequalities = set()
    for j, offset in enumerate(origin):
        normal = tuple(v[j]-offset for v in at_units)
        if any(normal):
            inequalities.add((normal, offset))
        else:
            assert offset >= 0
    return inequalities


def intersection(rows):
    # Solve normal dot x + offset = 0 for the chosen supporting planes.
    matrix = [[F(x) for x in (*normal, -offset)] for normal, offset in rows]
    n = len(matrix)
    for i in range(n):
        pivot = next((k for k in range(i,n) if matrix[k][i]), None)
        if pivot is None:
            return None
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        divisor = matrix[i][i]
        matrix[i] = [x/divisor for x in matrix[i]]
        for j in range(n):
            if j != i and matrix[j][i]:
                k = matrix[j][i]
                matrix[j] = [x-k*y for x,y in zip(matrix[j],matrix[i])]
    return tuple(row[-1] for row in matrix)


def check():
    cert = json.loads(gzip.decompress(Path(__file__).with_name('one-third-long-words.json.gz').read_bytes()))
    assert len(cert) == 2
    for h, tree in zip((4,5),cert):
        g = upper_graph(h)
        inequalities = halfspaces(h,g)
        vertices = set()
        for rows in combinations(inequalities,h):
            x = intersection(rows)
            if x is not None and all(sum(a*b for a,b in zip(x,n))+v >= 0
                                     for n,v in inequalities):
                vertices.add(x)
        ordered = [tuple(F(v,row[0]) for v in row[1:]) for row in TIPS[h]]
        assert set(ordered) == vertices and len(ordered) == len(vertices)
        points = [populations(x) for x in ordered]
        assert all(min(w) >= 0 and sum(w) == 1 for w in points)
        bounds = []
        # Verify the identical distribution of half selections on all three
        # endpoint matrices. Convexity then covers all admissible densities.
        for i,j in [(2,h+2), (2,h+5), (h+2,h+5)]:
            assert g[i][j] == g[j][i] == 1
            a = [row.copy() for row in g]
            a[i][j] = a[j][i] = 0
            bounds.append(verify(tree, points, a))
        expected = (7,F(287,14352)) if h == 4 else (14,F(19195,959808))
        assert all(bound == expected for bound in bounds)
        print(f'{h} central layers, {len(vertices)} vertices, {expected[0]} cells, bound {expected[1]}')


if __name__ == '__main__':
    check()
