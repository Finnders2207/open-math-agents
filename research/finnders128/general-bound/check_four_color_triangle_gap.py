"""Equality data and the four vertices of the small-class degree polytope."""
from fractions import Fraction as F
from check_sharp_four_color import multiply

ZERO = (0, 0)
ONE = (1, 0)


def scale(q, x):
    return q*x[0], q*x[1]


def add(*terms):
    return tuple(sum(column) for column in zip(*terms))


def minus(x, y):
    return add(x, scale(-1, y))


def nonnegative(x):
    a, b = x
    if a >= 0:
        return b >= 0 or a*a >= 3*b*b
    return b >= 0 and 3*b*b >= a*a


def check():
    a = (0, F(1, 6))
    b = minus(ONE, scale(3, a))
    r = (-1, 1)
    t = minus(ONE, r)
    k = scale(F(1, 2), r)
    mu = (F(1, 2), F(1, 6))
    lo = (0, F(1, 3))
    hi = add(lo, (F(1, 2), 0))
    cap = add(ONE, k)
    assert multiply(mu, b) == multiply(k, a)
    assert scale(6, multiply(a, cap)) == add((2, 0), k)
    assert multiply(lo, add(ONE, r)) == ONE
    assert multiply(hi, add(ONE, t)) == cap
    assert minus(ONE, multiply(r, hi)) == minus(ONE, mu)
    assert minus(cap, multiply(t, lo)) == minus((2, 0), mu)

    gaps = []
    for point in [(lo, lo, lo), (lo, lo, minus((2, 0), mu)),
                  (minus(ONE, mu), hi, hi), (hi, hi, hi)]:
        average = scale(F(1, 3), add(*point))
        squares = scale(F(1, 3), add(*(multiply(x, x) for x in point)))
        bound = minus(scale(F(3, 2), average), scale(F(1, 2), mu))
        gap = minus(bound, squares)
        assert nonnegative(gap)
        gaps.append(gap)
    assert gaps[2] == ZERO
    fills = minus((F(1, 2), 0), a)
    endpoint = (F(3, 25), F(3, 50))
    assert nonnegative(minus(endpoint, fills)) and fills != endpoint
    return gaps


if __name__ == "__main__":
    print("Vertex slacks as rational coefficients of 1 and sqrt(3):", check())
