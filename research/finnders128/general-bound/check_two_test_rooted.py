"""Exact audits of the two-neighborhood edge counts and scalar estimates."""
from fractions import Fraction as F
from itertools import combinations, product


def triangle_free_graphs(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        edges = [pair for bit, pair in enumerate(pairs) if mask & (1 << bit)]
        adjacent = [set() for _ in range(n)]
        for i, j in edges:
            adjacent[i].add(j)
            adjacent[j].add(i)
        if not any(adjacent[i] & adjacent[j] for i, j in edges):
            yield edges, adjacent


def root_counts():
    count = 0
    weights = [1, 2, 3, 4]  # S has 10 units. A and B each have 20.
    mass = sum(weights)
    u = 2 * mass
    for edges, adjacent in triangle_free_graphs(4):
        e = sum(weights[i] * weights[j] for i, j in edges)
        independent = [pattern for pattern in product((0, 1), repeat=4)
                       if all(not (pattern[i] and pattern[j]) for i, j in edges)]
        for first, second in combinations(independent, 2):
            a = [6 * f + 14 * s for f, s in zip(first, second)]
            for b in ([0] * 4, [17, 0, 11, 20], [20] * 4):
                m = sum(w * val for w, val in zip(weights, b))
                gain = sum(weights[i] * weights[j] * (u - a[j] - b[j])
                           for i in range(4) for j in adjacent[i])
                assert gain >= mass * (2 * e - m)
                count += 1
    return count


def concentration_counts():
    count = 0
    n = 4
    for edges, adjacent in triangle_free_graphs(n):
        for labels in product(range(5), repeat=n):
            # The labels are twice the deficits t. An edge has total label >=4.
            if any(labels[i] + labels[j] < 4 for i, j in edges):
                continue
            d = F(sum(labels), 2 * n)
            for a in (F(1, 3), F(1, 2), F(2, 3)):
                q = 2 * d / (1 + a)
                if q > 1:
                    continue
                L = max([F(0)] + [F(len(adjacent[i]) * (2 - labels[i]), 2 * n)
                                 for i in range(n) if F(labels[i], 2) < a])
                bound = max(L * (1 + d / (1 - a)), L * (1 - q) + q*q / 4)
                assert F(len(edges), n*n) <= bound
                count += 1
    return count


assert F(1, 5) * (F(1, 2) - F(1, 5)) / 3 == F(1, 50)
cycle = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)}
costs = [sum(v[i] * v[j] for i, j in cycle)
         for v in product((0, 1, 2), repeat=5) if sum(v) == 5]
assert min(costs) == 2
u = F(5, 26)
k = (F(1, 2) - 2 * u) / u
theta = 1 / (50 * u*u)
L = (k - theta) / F(3, 4)
assert (k, theta, L) == (F(3, 5), F(338, 625), F(148, 1875))
a = F(1, 3)
assert a < theta / k
for d in (F(0), F(7, 20)):
    q = 2 * d / (1 + a)
    assert max(L * (1 + d / (1-a)), L * (1-q) + q*q/4) < F(1, 8)
print(f"Verified {root_counts()} weighted root counts and "
      f"{concentration_counts()} deficit bounds; five-cycle minimum 1/50.")

# At the endpoint the two first-order tests forbid any edge inside D.
# Use a 1/20 grid with slack on both tests. A D1 vertex must either see
# more than half of A or almost all of B if it can lie on an internal edge.
rows = [(a, b) for a, b in product(range(21), repeat=2)
        if (b <= 1 and a >= 19) or (2*a + b >= 39)]
for a, b in rows:
    for c, d in rows:
        assert a + c > 20 or b + d > 20
for edge in cycle:
    i, j = edge
    assert any(v not in edge and (min(i,v), max(i,v)) not in cycle
               and (min(j,v), max(j,v)) not in cycle for v in range(5))
print("Endpoint adjacency tests and all five exposed cycle edges verified.")

# In either outside class the same-side first-order inequality alone
# forbids internal edges, even before the larger class is identified.
same_side = [(a, b) for a, b in product(range(21), repeat=2) if 2*a+b >= 39]
assert all(a+c > 20 or b+d > 20 for a,b in same_side for c,d in same_side)
for j in range(301, 400):
    overlap = F(j, 1000)
    union = F(4, 5) - overlap
    upper = (F(2, 5) - overlap)**2 + union * (F(1, 2) - union) / 2
    assert upper - F(1, 50) == (overlap-F(1,10))*(overlap-F(2,5))/2 < 0
print("Both same-side tests and the larger-overlap cost identity verified.")
