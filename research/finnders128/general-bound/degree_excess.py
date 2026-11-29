"""Neighborhood variance using the positive and negative degree deviations."""
from fractions import Fraction as F


def coefficient(a, p_low, p_high, delta, degree_cap=None):
    """Upper bound for the repaired second-moment coefficient on a parameter box."""
    if p_low <= a:
        return None
    h = p_low - a
    c = 1 - a
    # The zero-delta coefficient decreases with p and increases with a.
    loss = p_low*a*a / (2*h*(2*a*c+(1-2*a)*h))
    loss += delta/(4*c*c*h)
    basic = loss/(1+loss*h)
    # For a deficient root of degree d, U times its excess is at most
    # (d+sqrt(d))/2 times the entire positive second moment.
    tangent = F(9,20)
    positive = 3*(a+(a/tangent+tangent)/2)/2
    if positive >= min(1,basic):
        return basic
    b = 2*a*c/h
    slope = b+1-2*a
    peak = b/(2*slope)
    negative = 0
    rate = 3
    if degree_cap is not None:
        rate += (1+h/(degree_cap-p_low))/degree_cap if degree_cap>p_low else 1/degree_cap
    pieces = 32 if degree_cap is not None else 16
    for i in range(pieces):
        left,right = F(i,pieces),F(i+1,pieces)
        t = max(left,min(right,peak))
        local = p_low/(2*c*c)*(b*t-slope*t*t)
        local += delta/(4*c*c*h)
        negative = max(negative,local*max(0,1-rate*h/(1-left)))
    return min(basic,max(negative,positive))


def cutoff(a, degree_cap=None):
    """An upper bound on where linear neighborhood removal becomes valid."""
    lo, hi = a, a+a*a/(4-5*a)
    if lo == hi:
        return hi
    for _ in range(22):
        mid = (hi+lo)/2
        if coefficient(a, mid, mid, 0, degree_cap) < 1:
            hi = mid
        else:
            lo = mid
    return hi


def maxcut_cutoff(a, degree_limit):
    # On the top hundredth of the size interval d <= degree_limit*(1-a_actual).
    lower = max(0,a-F(1,100))
    return max(cutoff(lower),cutoff(a,degree_limit*(1-lower)))
