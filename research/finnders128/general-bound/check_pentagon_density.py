"""Exact scalar bounds and finite checks of the rooted five-cycle identity."""
from fractions import Fraction as Q
from itertools import combinations


def check_numbers():
    d, h, target = Q(11, 50), Q(5, 32), Q(49, 2500)
    assert (Q(1, 2) - d) ** 2 / 4 == target
    assert h / 8 < target
    quadratic = d * (1 - d) - h / 2
    assert quadratic > 0
    assert (d / 2 - h * h) ** 2 / (4 * quadratic) < target
    left, right = 4 * h, Q(1, 2) / (1 - d)
    assert left == Q(5, 8) and right == Q(25, 39)
    assert 3 * right ** 2 / 16 + d / 2 - 2 * d * (1 - d) * left < 0
    assert left ** 3 / 16 + d * left / 2 - d * (1 - d) * left ** 2 < target
    for s, bound in [(Q(1, 4), Q(49, 4000000)), (Q(1, 6), Q(2209, 9000000))]:
        threshold = (Q(1, 50) - s*s/4) / s
        assert threshold**2 / 25 == bound
    s = Q(1, 2) - Q(3, 10)
    improved = (1 + 2*s) * (Q(1, 50)/s - s/4)
    assert improved == Q(7, 100)
    assert 2 * Q(1, 50) * improved**2 / 10 == Q(49, 2500000)
    gamma = Q(1, 5000)
    assert 1 + 1 / (2 * (1 - gamma) ** 4) + Q(1, 4) < 2
    assert target + 2 * gamma == Q(1, 50)


def triangle_free_graphs(n):
    if n == 0:
        yield []
        return
    for rows in triangle_free_graphs(n - 1):
        for neighbours in range(1 << (n - 1)):
            chosen = [i for i in range(n - 1) if neighbours >> i & 1]
            if any(rows[i] & neighbours for i in chosen):
                continue
            yield [row | ((neighbours >> i & 1) << (n - 1))
                   for i, row in enumerate(rows)] + [neighbours]


def check_graph(rows):
    n = len(rows)
    edges = [(i, j) for i, j in combinations(range(n), 2) if rows[i] >> j & 1]
    rooted = [0] * n
    for vertices in combinations(range(n), 5):
        mask = sum(1 << i for i in vertices)
        if all((rows[i] & mask).bit_count() == 2 for i in vertices):
            for i in vertices:
                rooted[i] += 2
    for v, row in enumerate(rows):
        codegrees = [(row & nx).bit_count() for nx in rows]
        assert rooted[v] == 2 * sum(codegrees[i] * codegrees[j] for i, j in edges)
        for threshold in range(1, n + 1):
            selected = sum(1 << i for i, d in enumerate(codegrees) if d >= threshold)
            assert not selected & row
            internal = sum(1 for i, j in edges if selected >> i & selected >> j & 1)
            assert 2 * internal * threshold ** 2 <= rooted[v]
            outside = [i for i in range(n) if not ((row | selected) >> i & 1)]
            assert sum(codegrees[i] for i in outside) <= (threshold - 1) * len(outside)
    return sum(rooted) // 10


if __name__ == '__main__':
    check_numbers()
    count = pentagons = 0
    for graph in triangle_free_graphs(6):
        count += 1
        pentagons += check_graph(graph)
    assert count == 5789 and pentagons > 0
    print(f'Exact constants passed; {count} labelled six-vertex graphs, {pentagons} pentagons.')
