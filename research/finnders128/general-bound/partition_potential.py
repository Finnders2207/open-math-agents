"""Check two polynomial potentials for balanced partitions, using integer identities."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb


def slope(q, elementary):
    if elementary:
        return q**3 + F(3, 4) * (q - F(1, 2)) * (1 - q)
    return q**2 - (F(5, 3) * q**3 + (1 - q) / 6) * (1 - q)**2


# Each row gives a positive denominator and the Bernstein numerator coefficients
# on q in [1/2,1], for w=0, the crossover, and w=1-q, respectively.
PUBLISHED_BASE = (
    (290304, [16884, 16128, 15407, 14274, 12404, 9680, 6264, 2688, 0, 0]),
    (580608, [3402, 1008, 1393, 2118, 2056, 1280, 432, 0, 0, 0]),
    (145152, [162036, 139468, 116753, 94011, 71660, 50476, 31548, 16128, 5376, 0]),
)
ELEMENTARY = (
    (6720, [630, 495, 445, 441, 447, 420, 300, 0]),
    (8960, [770, 285, 165, 238, 380, 480, 400, 0]),
    (1120, [1330, 1055, 800, 564, 352, 175, 50, 0]),
)


def verify_polynomials(table, elementary):
    base = 1 if elementary else 3
    for row, (denominator, coefficients) in enumerate(table):
        degree = len(coefficients) - 1
        assert denominator > 0 and min(coefficients) >= 0
        for i in range(degree + 1):
            x = F(i, degree)
            q = (1 + x) / 2
            w = (0, (1 - q)**2 / (2 - q**2), 1 - q)[row]
            numerator = (q**2 + (2*q**2 - q)*w if row < 2
                         else q**2 - 2*(1-q)**2 + (4-q)*w)
            bound = 1 + (1-q)**2/base + (2+q/base)*w
            difference = numerator - slope(q, elementary)*bound
            if row == 1:
                difference *= 2-q**2
            bernstein = sum(c * comb(degree, j) * x**j * (1-x)**(degree-j)
                            for j, c in enumerate(coefficients))
            assert bernstein / denominator == difference


@lru_cache(None)
def universal_bound():
    verify_polynomials(PUBLISHED_BASE, False)
    # Integral from 1/2 to 1 of q^power (1-q)^complement.
    def integral(power, complement):
        return sum((-1)**j * comb(complement, j) *
                   (1-F(1, 2)**(power+j+1)) / (power+j+1)
                   for j in range(complement+1))
    saving = integral(2, 0) - F(5,3)*integral(3, 2) - F(1,6)*integral(0, 3)
    assert saving == F(13,48)
    return 1-saving


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    verify_polynomials(ELEMENTARY, True)
    assert universal_bound() == F(35,48)
    print('Exact polynomial identities passed for constants 3/4 and 35/48.')
