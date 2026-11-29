"""Exact slopes for a convex potential bounding internal cost in equal parts."""
from fractions import Fraction as F
from functools import lru_cache


@lru_cache(None)
def slopes():
    cells = 1024
    result = []
    for i in range(cells, 2 * cells):
        lo, hi = F(i, 2 * cells), F(i + 1, 2 * cells)
        intervals = [(F(0), F(0)),
                     ((1-hi)**2 / (2-lo**2), (1-lo)**2 / (2-hi**2)),
                     (1-hi, 1-lo)]
        bounds = []
        for wl, wh in intervals:
            first = lo**2 + (2*lo**2-lo)*wl
            second = lo**2 - 2*(1-lo)**2 + (4-hi)*wl
            denominator = 1 + (1-lo)**2/3 + (2+hi/3)*wh
            bounds.append(max(first, second)/denominator)
        result.append(min(F(1), *bounds))
    for i in range(len(result)-2, -1, -1):
        result[i] = min(result[i], result[i+1])
    assert min(result) >= 0
    return result


@lru_cache(None)
def universal_bound():
    values = slopes()
    return 1 - sum(values)/(2*len(values))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    bound = universal_bound()
    assert bound < F(73,100)
    print('1024 rational slope intervals; twice-cost upper bound < 0.730000')
