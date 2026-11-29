"""Exact neighborhood-game upper certificates for all tripartitions of blow-ups of A3."""
from functools import lru_cache
from itertools import product

n = 8
full = (1 << n)-1
graph = [sum(1 << ((i+d) % n) for d in (3, 4, 5)) for i in range(n)]


@lru_cache(None)
def has_certificate(exclusive, shared):
    allowed = exclusive | shared
    outside = full ^ exclusive
    sample = outside
    while sample:
        if all(8*(sample & row).bit_count() <= 3*sample.bit_count()
               for v, row in enumerate(graph) if allowed >> v & 1):
            return True
        sample = (sample-1) & outside
    return False


independent = [s for s in range(1 << n)
               if all(not (s & row) for v,row in enumerate(graph) if s >> v & 1)]
assert max(s.bit_count() for s in independent) == 3
count = 0
for assignment in product(range(4),repeat=n):
    masks = [sum(1 << v for v,t in enumerate(assignment) if t==j) for j in range(4)]
    exclusive, shared = masks[:3], masks[3]
    if exclusive != sorted(exclusive) or any(not(d | shared) for d in exclusive):
        continue
    assert any(has_certificate(d,shared) for d in exclusive)
    count += 1
assert count == 10923
print('verified assignments', count)
