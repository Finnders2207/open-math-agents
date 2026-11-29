"""Verify the seven-color half theorem over exact rational mass polytopes."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path
import json

K = 7
PAIRS = list(combinations(range(K), 2))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def primitive(row):
    divisor = gcd(*row) or 1
    return tuple(x//divisor for x in row)


def half_plane(mask):
    return tuple(1 if mask >> i & 1 else -1 for i in range(K))


TRIPLES = [half_plane(m) for m in range(1 << K) if m.bit_count() == 3]


@lru_cache(None)
def rank(rows):
    pivots = {}
    for row in rows:
        for i, parent in sorted(pivots.items()):
            if row[i]:
                row = primitive(tuple(parent[i]*x-row[i]*y for x,y in zip(row,parent)))
        if any(row):
            pivots[next(i for i,x in enumerate(row) if x)] = row
    return len(pivots)


def split(vertices, facets, plane):
    values = {v:dot(v,plane) for v in vertices}
    pos = [v for v in vertices if values[v] > 0]
    neg = [v for v in vertices if values[v] < 0]
    common = {v for v in vertices if values[v] == 0}
    tight = {v:frozenset(row for row in facets if dot(v,row) == 0) for v in vertices}
    for a in pos:
        for b in neg:
            shared = tight[a] & tight[b]
            if len(shared) < K-2 or rank(tuple(sorted(shared))) < K-2:
                continue
            intersection = primitive(tuple(values[a]*y-values[b]*x for x,y in zip(a,b)))
            assert dot(intersection,plane) == 0 and min(intersection) >= 0
            common.add(intersection)
    return pos+sorted(common), neg+sorted(common)


def initial_domain():
    vertices = [(1,)*j+(0,)*(K-j) for j in range(1,K+1)]
    facets = [tuple(int(j==i)-int(j==i+1) for j in range(K)) for i in range(K)]
    for plane in [(7-25,)+(7,)*6,(11-25,)*2+(11,)*5,half_plane(7)]:
        vertices,_ = split(vertices,facets,plane)
        facets.append(plane)
    return vertices,facets


def check_leaf(trials, vertices):
    # Each pair has a linear numerator for its excess over the target.
    excess = {pair:[0]*K for pair in PAIRS}
    normalizer = [0]*K
    for mask,j,w in trials:
        assert type(w) is int and w > 0 and 0 <= j < K
        assert 0 <= mask < 1<<K and not (mask >> j & 1)
        plane = half_plane(mask)
        assert all(-2*v[j] <= dot(v,plane) <= 0 for v in vertices)
        normalizer[j] += w
        for (p,q),row in excess.items():
            row[j] -= 3*w
            if (mask >> p & 1) and (mask >> q & 1):
                row[j] += 14*w
            elif (p == j and mask >> q & 1) or (q == j and mask >> p & 1):
                for i,entry in enumerate(plane):
                    row[i] -= 7*w*entry
    worst = F(-1)
    for v in vertices:
        denom = 14*dot(v,normalizer)
        assert denom > 0
        numerator = max(dot(v,row) for row in excess.values())
        assert numerator < 0
        worst = max(worst,F(numerator,denom))
    return 1,worst


def audit(node, vertices, facets):
    if isinstance(node,list):
        return check_leaf(node,vertices)
    mode,index,*rest = node['rule']
    if mode == 'triple':
        assert not rest and 0 <= index < len(TRIPLES)
        plane = TRIPLES[index]
    else:
        assert mode == 'size' and len(rest) == 1 and 0 <= index < K
        c = F(rest[0])
        plane = tuple((c.denominator if i == index else 0)-c.numerator for i in range(K))
    vals = [dot(v,plane) for v in vertices]
    assert min(vals) < 0 < max(vals) and len(node['children']) == 2
    halves = split(vertices,facets,plane)
    children = [audit(child,side,facets+[plane]) for child,side in zip(node['children'],halves)]
    return sum(n for n,_ in children),max(worst for _,worst in children)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    kappa = F(3,14)
    a = F(7,25)
    assert (1-2*a)/(4*(1-a)**2) < kappa
    r = 1-F(11,25)
    assert 4*kappa*(1+r*r) > 2*r
    n,worst = audit(json.loads(Path(__file__).with_name('seven-color-cover.json').read_text()),
                    *initial_domain())
    print(n, 'mass regions. Certified saving below 3/14 on the covered domain:',-worst)
