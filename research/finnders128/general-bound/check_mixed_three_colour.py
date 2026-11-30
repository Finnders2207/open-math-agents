"""Check the three-colour case of Erdős #128 at minimum degree one third."""
import gzip
import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

from check_long_boundary_words import intersection
from check_vega_finite import verify


def populations(x):
    """Exterior blocks first, then the two sign classes of each anchor colour."""
    a = tuple(sum(x[i::3]) for i in range(3))
    y = tuple(u + (1-3*sum(x))/F(6) for u in a)
    return (*x, *y, *y)


def domain(x):
    n = len(x)
    w = populations(x)
    y = w[n:n+3]
    gaps = [*x, *y, y[1]-y[0], y[2]-y[1]]
    if n == 3:
        return gaps + [F(13,20)-sum(x)]
    assert n == 6
    return gaps + [sum(x)-F(13,20), F(1,2)-sum(x[:3]), F(1,2)-sum(x[3:])]


def polytope(n):
    origin = domain([F(0)]*n)
    units = [domain([F(i == j) for i in range(n)]) for j in range(n)]
    inequalities = [(tuple(v[k]-b for v in units), b) for k,b in enumerate(origin)]
    def slack(row, point):
        a, b = row
        return b + sum(u*v for u,v in zip(a,point))
    vertices = set()
    for rows in combinations(inequalities, n):
        p = intersection(rows)
        if p is not None and all(slack(row,p) >= 0 for row in inequalities):
            vertices.add(p)
    vertices = sorted(vertices)
    faces = [frozenset(j for j,p in enumerate(vertices) if slack(row,p) == 0)
             for row in inequalities]
    return vertices, faces


def simplices(faces, order):
    assert sorted(order) == list(range(len(order)))
    rank = {j:i for i,j in enumerate(order)}

    @lru_cache(None)
    def split(face):
        if len(face) == 1:
            return [tuple(face)]
        pivot = min(face, key=rank.get)
        candidates = {face & f for f in faces if pivot not in f} - {frozenset()}
        facets = [f for f in candidates if not any(f < g for g in candidates)]
        assert facets
        return [tuple(sorted((pivot, *s))) for f in facets for s in split(f)]

    return sorted(split(frozenset(order)))


def comparison_graphs(n):
    blocks = [list(combinations(range(k, k+3), 2)) for k in range(0,n,3)]
    permitted = [e for group in blocks for e in group]
    if n == 6:
        permitted += [(i, 3+(i+1)%3) for i in range(3)]
    permitted += [(j, n+s*3+j%3) for j in range(n) for s in range(2)]
    permitted += [(n+i, n+3+j) for i in range(3) for j in range(3) if i != j]
    for omitted in product(*blocks):
        g = [[0]*(n+6) for _ in range(n+6)]
        for i,j in permitted:
            if (i,j) not in omitted:
                g[i][j] = g[j][i] = 1
        yield g


def check():
    path = Path(__file__).with_name('mixed-three-colour.json.gz')
    data = json.loads(gzip.decompress(path.read_bytes()))
    for n in (3,6):
        vertices, faces = polytope(n)
        if n == 3:
            assert len(vertices) == 6
            cells = [tuple(range(6))]
            trees = [data['large']]
        else:
            assert len(vertices) == len(data['order']) == 60
            cells = simplices(faces, data['order'])
            assert len(cells) == 342 and all(len(s) == 7 for s in cells)
            trees = data['small']
        assert len(trees) == len(cells)
        gs = list(comparison_graphs(n))
        maximum = F(0)
        leaves = 0
        for cell, tree in zip(cells,trees):
            points = [populations(vertices[j]) for j in cell]
            assert all(min(w) >= 0 and sum(w) == 1 for w in points)
            bounds = [verify(tree, points, g) for g in gs]
            assert len({count for count,_ in bounds}) == 1
            leaves += bounds[0][0]
            maximum = max(maximum, *(v for _,v in bounds))
        assert maximum < F(1,50)
        print(f'{n//3} exterior blocks: {len(vertices)} vertices, {len(cells)} starting cells, '
              f'{leaves} certificate leaves, maximum {maximum}', flush=True)


if __name__ == '__main__':
    check()
