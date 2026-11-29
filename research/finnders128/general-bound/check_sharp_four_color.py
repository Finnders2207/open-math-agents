"""Exact checks for the optimal four-color coefficient, using only the standard library."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations

PAIRS = tuple(combinations(range(4), 2))


def half_products(sizes):
    result = set()
    for order in permutations(range(4)):
        available = F(sum(sizes), 2)
        selected = [F(0)] * 4
        for i in order:
            take = min(sizes[i], available)
            selected[i] = take / F(sizes[i])
            available -= take
        result.add(tuple(selected[i]*selected[j] for i, j in PAIRS))
    return result


def check_templates():
    count = 0
    for sizes in combinations_with_replacement(range(1, 7), 4):
        if 2*max(sizes) >= sum(sizes):
            continue
        products = half_products(sizes)
        for mask in range(1, 64):
            weights = [sizes[i]*sizes[j]*((mask >> bit) & 1)
                       for bit, (i, j) in enumerate(PAIRS)]
            total = sum(weights)
            if not total:
                continue
            beta = min(sum(x*w for x, w in zip(row, weights)) for row in products)
            assert 4*total - 3*beta >= 0
            assert (4*total - 3*beta)**2 >= 12*total**2
            count += 1
    return count


def multiply(x, y):
    # Real numbers represented by their rational coefficients of 1 and sqrt(3).
    a, b = x
    c, d = y
    return a*c + 3*b*d, a*d + b*c


def check_equalities():
    a, b = (0, F(1, 6)), (1, F(-1, 2))
    density = (F(1, 2), F(1, 6))
    x = multiply(a, a)
    y = multiply(multiply(a, b), density)
    assert multiply(y, (1, 1)) == x
    pair_sum = tuple(i+j for i, j in zip(x, y))
    r = (-1, 1)
    full_small = tuple(i+j for i, j in zip(y, multiply((2, -1), pair_sum)))
    assert multiply(r, x) == full_small == multiply((4, -2), pair_sum)
    assert multiply((F(4, 3), F(-2, 3)), (F(3, 25), F(3, 50))) == (F(1, 25), 0)
    for i in range(50, 100):
        m = F(i, 100)
        c = 1/(2*m)
        assert (1-c)*(2*c-1)-c*(1-c) == -(1-c)**2
        assert (1+(2*m-1)**2)*m/(1-m) + 4*m*m == 2*m/(1-m)
        assert (m-F(1, 3))*(1-m)/m == F(4, 3)-m-1/(3*m)


if __name__ == "__main__":
    check_equalities()
    print("Exact extremal and density identities verified.")
    print("Weighted four-color templates checked:", check_templates())
