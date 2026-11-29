"""Verify the independent-set and extension calculations directly on the template."""
from fractions import Fraction
from itertools import combinations
from math import comb


def check(m, alpha):
    k = m // 2
    full = (1 << m) - 1
    satellites = [sum(1 << j for j in members) for members in combinations(range(m), k)]
    satellite_set = set(satellites)
    core_weight = alpha / m
    satellite_weight = (1 - alpha) / len(satellites)
    assert all((full ^ s) in satellite_set and s & (full ^ s) == 0 for s in satellites)
    assert all(s.bit_count() * core_weight == alpha / 2 for s in satellites)
    matching_side = [s for s in satellites if s & 1]
    assert len(matching_side) * satellite_weight == (1 - alpha) / 2
    assert all((full ^ s) not in matching_side for s in matching_side)
    maximum = (1 - alpha) / 2
    for core in range(1, full + 1):
        allowed = {s for s in satellites if not s & core}
        assert all((full ^ s) not in allowed for s in allowed)
        t = core.bit_count()
        assert len(allowed) == comb(m - t, k)
        maximum = max(maximum, t * core_weight + len(allowed) * satellite_weight)
    assert maximum == max(alpha, core_weight + (1 - alpha) / 2)
    assert (maximum == alpha) == (alpha >= Fraction(m, 3*m - 2))
    print(m, alpha, maximum)


if __name__ == '__main__':
    assert __debug__
    for m in (2, 4, 6, 8, 10, 12):
        threshold = Fraction(m, 3*m - 2)
        for alpha in (threshold - Fraction(1,1000), threshold, Fraction(1,2)):
            check(m, alpha)
