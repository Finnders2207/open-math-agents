"""Replay the three-parameter Clebsch proof using explicit half profiles and integers."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import gcd
from pathlib import Path
import json

pairs = list(combinations(range(5), 2))
labels = [(1 << i) | (1 << j) for i, j in pairs] + [31 ^ (1 << i) for i in range(5)] + [0]
edges = [(i, j) for i, j in combinations(range(16), 2)
         if (labels[i] ^ labels[j]).bit_count() == 4]
assert len(set(labels)) == 16 and len(edges) == 40
totals = (10, 5, 1)
counts = Counter()
profiles = set()
pure_petersen = (1, 0, 0)
sharp_point = (19, 29, 57)
slope_num, slope_den = 3533, 494900


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def primitive(v):
    d = gcd(*v)
    return tuple(x//d for x in v)


def clip(poly, normal):
    out = []
    for i, u in enumerate(poly):
        v = poly[i-1]
        a, b = dot(u, normal), dot(v, normal)
        if a*b < 0:
            out.append(primitive(tuple(abs(b)*x + abs(a)*y for x, y in zip(u, v))))
        if a >= 0:
            out.append(u)
    return out


def check_leaf(poly, mask, pivot):
    assert 0 <= mask < 65536 and 0 <= pivot < 16 and not mask >> pivot & 1
    # Each z stores twice the selected (unnormalized) mass per label.
    halves = []
    for p, s, r in poly:
        capacity = [p]*10 + [s]*5 + [r]
        z = [2*w if mask >> i & 1 else 0 for i, w in enumerate(capacity)]
        z[pivot] = sum(capacity)-sum(z)
        assert 0 <= z[pivot] <= 2*capacity[pivot] and sum(z) == sum(capacity)
        halves.append(z)
    for i, j in combinations_with_replacement(range(len(poly)), 2):
        u, v = halves[i], halves[j]
        # At the diagonal edge_form is eight times the selected edge cost.
        edge_form = sum(u[a]*v[b] + u[b]*v[a] for a,b in edges)
        n, m = dot(poly[i], totals), dot(poly[j], totals)
        q, t = dot(poly[i], (0,5,1)), dot(poly[j], (0,5,1))
        slack = 4*slope_den*n*m - 100*slope_num*(q*m+t*n) - 25*slope_den*edge_form
        assert slack >= 0
        if i == j and slack == 0:
            assert poly[i] in (pure_petersen, sharp_point)
        if {poly[i],poly[j]} == {pure_petersen,sharp_point}:
            assert slack > 0
    profiles.add((mask, pivot))


def visit(poly, tree):
    tag, *data = tree
    counts[tag] += 1
    if tag == 'C':
        return check_leaf(poly, *data)
    if tag == 'T':
        center, *children = data
        assert poly == [(1,0,0), (0,1,0), (0,0,1)]
        assert len(children) == 3 and min(center) > 0
        for i, child in enumerate(children):
            visit([poly[i-1],poly[i],tuple(center)], child)
    elif tag == 'H':
        normal, a, b = data
        sides = [dot(v,normal) for v in poly]
        assert min(sides) < 0 < max(sides)
        visit(clip(poly,normal), a)
        visit(clip(poly,tuple(-x for x in normal)), b)
    elif tag == 'F':
        assert len(data) == len(poly)-2
        for i, child in enumerate(data,1):
            visit([poly[0], poly[i], poly[i+1]], child)
    else:
        assert tag == 'S' and len(poly) == 3
        i, j, a, b = data
        assert 0 <= i < j < 3
        u, v = poly[i], poly[j]
        middle = primitive(tuple(x*dot(v,totals)+y*dot(u,totals) for x,y in zip(u,v)))
        left, right = poly.copy(), poly.copy()
        left[i] = right[j] = middle
        visit(left, a)
        visit(right, b)


if __name__ == '__main__':
    assert __debug__
    tree = json.loads(Path(__file__).with_name('petersen_shell_certificate.json').read_text())
    visit([(1,0,0), (0,1,0), (0,0,1)], tree)
    assert min(sum(i in subset and j in subset for i,j in edges)
               for subset in combinations(range(10),5)) == 2
    from check_regular_p6 import optimum
    from fractions import Fraction
    rows = [sum(1 << (b if i == a else a) for a,b in edges if i == a or i == b)
            for i in range(16)]
    value = optimum(rows,[19]*10 + [29]*5 + [57])
    assert value*392**2 == 2508
    assert (Fraction(1,50)-value)*392/202 == Fraction(slope_num,slope_den)
    print(f'PASS: {counts["C"]} regions, {len(profiles)} distinct half profiles, both sharp endpoints and equality faces.')
