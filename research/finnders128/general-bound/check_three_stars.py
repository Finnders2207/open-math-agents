"""Audit the Petersen completion constraints using integer edge counts."""
from itertools import combinations

vertices = tuple(combinations(range(1, 6), 2))
core = vertices[:-1]
missing = vertices[-1]
neighbors = frozenset(v for v in core if set(v).isdisjoint(missing))


def edges(subset):
    return [(v, w) for v, w in combinations(subset, 2) if set(v).isdisjoint(w)]


profiles = []
for half in combinations(core, 5):
    induced = edges(half)
    if len(induced) == 2:
        maximum_degree = max(sum(v in edge for edge in induced) for v in half)
        profiles.append((frozenset(half), maximum_degree))
assert len(profiles) == 30

feasible = []
for size in range(10):
    for subset in combinations(core, size):
        support = frozenset(subset)
        if not edges(subset) and all(len(support & half) >= bound for half, bound in profiles):
            feasible.append(support)
assert feasible == [neighbors]
saturated = set()
for half, bound in profiles:
    if len(neighbors & half) == bound:
        saturated.update(neighbors & half)
assert saturated == neighbors
assert min(len(edges(half)) for half in combinations(vertices, 5)) == 2
print("Verified all 512 outside support masks, 30 exchanges, three forced full rectangles, and Petersen half minimum 2.")
