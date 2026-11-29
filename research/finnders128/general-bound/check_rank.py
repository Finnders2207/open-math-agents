"""Check the projective sign cube, the rational moment endpoint, and Petersen equality."""
from fractions import Fraction
from itertools import combinations, product

triples = list(product((-1, 1), repeat=3))
# On the complete cube the coefficients of a linear sign function are its
# first-order Walsh coefficients. Enumerate the 16 odd sign functions.
pairs = [r for r in triples if r[0] == 1]
linear = set()
for values in product((-1, 1), repeat=len(pairs)):
    coeff = tuple(sum(r[i]*a for r, a in zip(pairs, values)) for i in range(3))
    if all(sum(c*t for c,t in zip(coeff,r)) == 4*a for r,a in zip(pairs,values)):
        linear.add(coeff)
assert len(linear) == 6
assert all(sorted(map(abs, row)) == [0, 0, 4] for row in linear)
vertices = list(combinations(range(5), 2))
adjacent = lambda v, w: set(v).isdisjoint(w)
rows = [v for v in vertices if 0 in v]
cols = [v for v in vertices if 0 not in v]
sign = [tuple(1 if adjacent(v,w) else -1 for v in rows) for w in cols]
assert all(sum(s) == 0 for s in sign)
assert all(sum(s) == 0 for s in zip(*sign))
assert len({min(s,tuple(-t for t in s)) for s in sign}) == 3
edges = {frozenset((v,w)) for v,w in combinations(vertices,2) if adjacent(v,w)}
five_sets = [{frozenset((v,w)) for v,w in combinations(half,2) if adjacent(v,w)}
             for half in combinations(vertices,5)]
assert min(map(len, five_sets)) == 2
assert set.union(*(e for e in five_sets if len(e) == 2)) == edges
q = Fraction(199,625)
target = Fraction(199,10000)
assert q/16 == target
assert q/(3-2*q) > (1-32*target)**2
print("Six linear signs on the cube; 252 Petersen halves; rational moment threshold verified.")
