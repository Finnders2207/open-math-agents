"""Rational interval bounds for fractional four-color sparse halves."""

from fractions import Fraction as F

T = F(1, 50) - F(1, 500000)
U = F(51, 250)
E = U / 2
S = F(7, 16)
B = F(11, 100)
PART_COST = F(7, 10)


def check_partition():
    worst = F(0)
    for count in (2, 3):
        for i in range(1000):
            lo, hi = F(i, 1000), F(i + 1, 1000)
            w = lo**2 / (count * (2 - lo))
            correction = (1 - F(1, count)) * w * lo**2 / (1 - w)**2
            worst = max(worst, hi - correction)
    assert worst < PART_COST
    return worst


def variance_lower(k, a, b):
    # Distance to this fixed integer bounds distance to the nearest integer
    # throughout [ka,kb]. At a half integer the maximum rounding product is 1/4.
    nearest = (k * (a + b) / 2 + F(1, 2)) // 1
    distance = min(F(1, 2), max(abs(k * a - nearest), abs(k * b - nearest)))
    return max(0, b * (1 - b) - distance * (1 - distance) / k)


def small_sets():
    # The uniform part minus the support line is a convex quadratic.
    vertex = 1 + (B - 2 * E) / (8 * T)
    minimum = None
    for i in range(5000):
        lo, hi = F(i, 10000), F(i + 1, 10000)
        m = min(hi, max(lo, vertex))
        base = 4*T*(1-m)**2 - E*(1-2*m) - U/16 - B*(m-S)
        gain = F(0)
        if base < F(1, 100000):
            a, b = 1/(2*(1-lo)), 1/(2*(1-hi))
            for k in range(6, 17):
                g = (8*T - PART_COST/k)/(k-1)
                gain = max(gain, 2*(1-hi)**4*g*variance_lower(k, a, b))
        margin = base + gain
        assert margin > 0, (lo, hi, margin)
        minimum = margin if minimum is None else min(margin, minimum)
    return minimum


def large_sets():
    k = 8
    t = PART_COST/k
    endpoint = F(513, 1000)

    def cap(m):
        return E - 4*T - (8*T*m*m - 2*(2*m-1)*E - (1-m)**2*t)/(2*k)

    # (Tm/(1-m) - cap(m))' >= 4T - 2E/k for m >= 1/2.
    assert T > 1 / F(8*k*(k-1))
    assert 4*T > 2*E/k
    assert T*endpoint/(1-endpoint) > cap(endpoint)
    # On [1/2,endpoint] the difference from the support line decreases.
    assert T/(1-endpoint)**2 < B
    margin = T*endpoint/(1-endpoint) - U/16 - B*(endpoint-S)
    assert margin > 0
    return margin


if __name__ == "__main__":
    print("Residual partition upper bound", check_partition())
    print("Small-union lower margin", small_sets())
    print("Large-union lower margin", large_sets())
