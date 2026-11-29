"""Exact arithmetic and cycle-support checks for the relative-degree stability proof."""
from fractions import Fraction as R

eps = R(1, 20000)
p, q = R(2, 5) - eps, R(2, 5) + 4*eps
l, up = R(1, 5) - 8*eps, R(1, 5) + 7*eps
tau = R(19, 500)
assert 3*p > 1 and p > (1-p)**2 and q == 2-4*p
overlap_min = 3*p-1
overlap_max = q-overlap_min
assert l <= overlap_min <= overlap_max <= up
assert l <= p-overlap_max <= q-overlap_min <= up
assert l <= 1-2*q <= 1-2*p <= up
d = 2*up-p
holes = 8*up*d + up*(q-2*l)
assert holes == 140*up*eps and holes < tau**2
assert p > up+4*tau
retained = p-up-3*tau
off = holes/retained
eta = 2*up-p+off
g = p-off/l
assert p > 1-2*g and p > up+4*eta
assert p-up-off > up/2 and p-up-3*eta > up/2
assert 2*p > 1-g

labels = set(range(5))
neighbors = [{(i-1) % 5, (i+1) % 5} for i in labels]
supports = [{i for i in labels if mask >> i & 1} for mask in range(32)]
for a in supports:
    for b in supports:
        if min(len(a),len(b)) >= 2 and all(not(neighbors[i] & b) for i in a):
            assert a == b and a in neighbors
for i in labels:
    for j in labels - neighbors[i]:
        assert neighbors[i] & neighbors[j]
        assert any(not(s & (neighbors[i] | neighbors[j])) for s in neighbors)
print('p', p, 'missing area', holes, 'off-label bound', off, 'common-neighbor slack', 2*p-1+g)
