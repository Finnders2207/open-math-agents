"""Replay the scalar bounds and finite signature reductions for three tests."""
from fractions import Fraction as F
from itertools import combinations, product

T = F(1, 50)
G = F(13, 21)
X0 = F(1341, 2000)
assert G**2 + G > 1
assert F(1, 2) - 2 * (2 - G) / 6 > 0
assert F(4, 9) * (F(1, 12) - (2 - G) / 36) == F(34, 1701) < T
t = F(3, 4) - 1 / (2 * X0)
assert t == F(23, 5364)
assert X0**2 * t / 4 < T
quadratic_max = (F(1, 2) + (1 - G) * t)**2 / (4 * (2 - G)) - t / 4
assert X0**2 * quadratic_max == F(389724311, 19488000000) < T
assert F(1, 144) + F(3, 4) * F(7, 54)**2 == F(19, 972) < T
z = 3 * X0 / 4 - F(1, 2)
assert z == F(23, 8000) < F(1, 9)
assert T - F(25, 1296) - z * F(13, 54) == F(23, 1296000)
assert F(4, 9) > F(3, 11)
assert F(29, 50)/8 - 5 * F(29, 50)**2/32 < T


def largest_genuine_mass(x):
    return (1 - x) / 2 - F(2, 25) / x


bounds = []
for i in range(32):
    left = F(1, 2) + F(i, 400)
    right = left + F(1, 400)
    u = largest_genuine_mass(left)
    extra = max(0, 3 * right / 4 - F(1, 2) + u)
    bounds.append(u * (right - F(1, 2) + 2 * u) + (1 - left) * extra)
assert right == F(29, 50)
assert max(bounds) == F(167828231, 8537760000) < T


def signature_host(m):
    rows = list(product((0, 1), repeat=m))
    signs = [(0, 0)] + [(i, 1) for i in range(m)]
    neighbors = [set() for _ in range(len(rows) + len(signs))]

    def join(i, j):
        neighbors[i].add(j)
        neighbors[j].add(i)

    for i, j in combinations(range(len(rows)), 2):
        a, b = rows[i], rows[j]
        if a[0] != b[0] and not any(a[k] and b[k] for k in range(1, m)):
            join(i, j)
    for i, row in enumerate(rows):
        for j, (k, sign) in enumerate(signs, len(rows)):
            if row[k] == sign:
                join(i, j)
    join(len(rows), len(rows) + 1)
    for i, adjacent in enumerate(neighbors):
        assert all(not (adjacent & neighbors[j]) for j in adjacent)
    for s in (0, 1):
        i = rows.index((s,) + (0,) * (m - 1))
        j = len(rows) + signs.index((0, 1 - s))
        assert neighbors[i] == neighbors[j]
    assert len(neighbors) - 2 <= 10


for m in (2, 3):
    signature_host(m)

# For each integer value of the common parity parameter, audit the eight
# atom masses in units of 1/32 and the two-genuine-direction template.
rows = list(product((0, 1), repeat=3))
for e in range(9):
    d = 8 - e
    masses = {s: e if sum(s) % 2 else d for s in rows}
    assert sum(masses.values()) == 32
    possible = [(s, v) for s, v in combinations(rows, 2)
                if s[0] != v[0] and s[1] != v[1] and not (s[2] and v[2])]
    assert sum(masses[s] * masses[v] for s, v in possible) == 128 - e**2 - d**2
    for s in rows:
        if not s[0] and not s[2]:
            assert sum(masses[v] for v in rows if v[:2] == (1, 1 - s[1])) == 8
print("Three-test bounds verified, including 32 interval certificates and the twin reductions.")

end = F(73, 100)
u = end / 4
z = 3 * u - F(1, 2)
v = F(1, 2) - u - T / (1 - end)
assert v >= F(6, 25)
assert -F(1, 4) - T / (1 - end)**2 >= -F(3, 5)
assert z <= F(1, 20)
assert u**2 / 4 + z * v == F(343687, 17280000) < T
print("Two one-sided neighborhoods verified through x = 73/100.")
