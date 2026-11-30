"""Enumerate maximal three-colourable Clebsch supports and check their reductions."""
from itertools import combinations

from check_regular_p6 import CLEBSCH, induced, orbits, three_colourable, v8_map


def main():
    maximal = {}
    for mask, count in orbits():
        if not three_colourable(induced(CLEBSCH, mask)):
            continue
        if all(not three_colourable(induced(CLEBSCH, mask | (1 << i)))
               for i in range(16) if not mask & (1 << i)):
            maximal[mask] = count
    assert maximal == {0x1fff: 160, 0x3cff: 60, 0x3ffc: 40}
    rows = induced(CLEBSCH, 0x1fff)
    assert not rows[0] & ~rows[12] and not (rows[0] >> 12) & 1
    assert 0x1fff ^ 1 == 0x1ffe
    # Multiplication by three modulo eight sends steps 3, 4, 5 to 1, 4, 7.
    labels = [0, 4, 2, 2, 6, 6, 0, 4, 1, 3, 7, 5]
    assert v8_map(induced(CLEBSCH, 0x3cff), [(3*x) % 8 for x in labels])
    # Two six-cycles and all three rectangles between matched antipodal pairs.
    x = [(0, 1), (2, 3), (6, 7)]
    y = [(10, 11), (8, 9), (4, 5)]
    rows = induced(CLEBSCH, 0x3ffc)
    assert sorted(v for pair in x + y for v in pair) == list(range(12))
    for layer in (x, y):
        flat = [v for pair in layer for v in pair]
        for u in flat:
            assert sum(rows[u] >> v & 1 for v in flat) == 2
        for u, v in layer:
            assert not (rows[u] >> v & 1) and not any((rows[u] & rows[v]) >> j & 1 for j in flat)
        visited = {flat[0]}
        for _ in flat:
            visited |= {v for v in flat if any(rows[u] >> v & 1 for u in visited)}
        assert visited == set(flat)
    for i, left in enumerate(x):
        for j, right in enumerate(y):
            assert all(bool(rows[u] >> v & 1) == (i == j) for u in left for v in right)
    triples = [(a, b, 10-a-b) for a in range(11) for b in range(11-a)]
    best = max(min(p[i]*q[j] + p[j]*q[i] for i, j in combinations(range(3), 2))
               for p in triples for q in triples)
    assert best == 25
    print("PASS: 260 maximal three-colourable supports in three orbits; two 12-label targets.")


if __name__ == "__main__":
    main()
