"""Upper and lower rational bounds on the cut moments inside one closed rectangle."""
from fractions import Fraction as F
from math import isqrt


def sqrt_upper(value):
    assert value >= 0
    scale = 10**9
    numerator = value.numerator * scale**2
    floor = isqrt(numerator // value.denominator)
    return F(floor + (floor**2 * value.denominator < numerator), scale)


def excludes(left, right, j_lo, j_hi, target, budget, density):
    a_lo, a_hi = 1 - right, 1 - left
    if a_lo <= 0:
        return False
    b_lo, b_hi = 1 / (2 * right), 1 / (2 * left)
    m_lo, m_hi = 2 * left - 1, 2 * right - 1
    cross_lo, cross_hi = b_hi**2 * m_lo, b_lo**2 * m_hi
    baseline = left * budget - j_lo + a_hi * density / 2
    if baseline + a_hi**2 * j_hi <= target:
        return True
    p_lo, p_hi = 8 * left**2 * j_lo, 8 * right**2 * j_hi
    delta = 4 * right**2 * (m_hi * j_hi - target) / a_lo
    if delta <= 0:
        return True
    if p_lo <= a_hi:
        return False
    denom = 1 - (p_hi * a_hi / (4 * left) + delta / (4 * left**2)) / (p_lo - a_hi)
    if denom <= 0:
        return False
    variance = p_hi * delta / denom
    sigma = sqrt_upper(variance)
    psi_hi = min(m_hi, (density / 2 - j_lo) / b_lo**2)
    repair = (psi_hi + a_hi * p_hi / 2) / left * a_hi**2 / (4 * p_lo**2 * (p_lo - a_hi))
    psi_lo = max(0, (target - budget + j_lo - a_hi**2 * j_hi) / (a_hi * b_hi**2))
    if psi_lo >= m_hi:
        return True
    tilt = min(F(1), a_lo / (m_hi - psi_lo), left / m_hi)

    def moments(base):
        excess = base + a_hi**2 * j_hi - target
        if excess <= 0:
            return None
        gap = target - base - b_hi**2 * repair * variance
        cov_lo = (gap * p_lo / (a_hi * b_hi**2) if gap >= 0
                  else gap * p_hi / (a_lo * b_lo**2))
        field_var = (excess / b_lo**2 - tilt * min(a_lo * cov_lo, a_hi * cov_lo))
        field_var /= tilt * (1 - tilt / 4)
        if field_var < 0 or cov_lo > sqrt_upper(variance * field_var):
            return None
        slack = b_hi**2 * (repair * variance + a_hi / p_lo * sqrt_upper(variance * field_var))
        return cov_lo, field_var, slack

    first = moments(baseline)
    if first is None:
        return True
    slack = first[2]
    low = max(F(0), (target - slack - budget + j_lo) / (a_hi * cross_hi))
    high = min(F(1), (density / 2 - j_lo - target + slack) / (left * cross_lo))
    max_row = F(1, 2) + sigma / (2 * p_lo)
    high = min(high, max_row)
    if low > high:
        return True

    def cross_interval(u, v, depth):
        base = min(baseline, budget - j_lo + a_hi * cross_hi * v,
                   density / 2 - j_lo - left * cross_lo * u)
        estimate = moments(base)
        if estimate is None:
            return True
        cov_lo, field_var, slack = estimate
        scaled_cov = min(cov_lo / m_lo, cov_lo / m_hi)
        missing = max(p_lo * (1 - 2*u), p_hi * (1 - 2*u)) - 2 * scaled_cov
        if missing < 0:
            return True
        gram_square = 2 * p_lo - 12 * missing - sigma * (1 + delta / (2 * p_lo))
        col_rms = sqrt_upper(max((1 - 2*u)**2, (1 - 2*v)**2) + 4 * field_var / m_lo**2)
        correction = (1 - 2*u + 2 * sigma / p_lo) * col_rms
        kernel = max(0, (gram_square - correction) / 2)
        q_lo = target - slack - a_hi * cross_hi * v
        saved_x = max(0, q_lo - (1 - b_lo) * F(7, 40) * (max_row - u))
        saved_y = b_lo**2 * max(0, p_lo * u + scaled_cov)
        if saved_x + saved_y > cross_hi / 2 * max(0, v - kernel):
            return True
        if depth == 0:
            return False
        mid = (u + v) / 2
        return cross_interval(u, mid, depth - 1) and cross_interval(mid, v, depth - 1)

    return cross_interval(low, high, 4)
