"""Exact moment and edge-coefficient checks for balanced independent classes."""
from fractions import Fraction as F
from math import floor

HALF = F(1, 2)
QUARTER = F(1, 4)


def core_edges(k, classes):
    full = floor(classes)
    return (full * (full - 1) + 2 * full * (classes - full)) / (k * (k - 1))


def interpolate(distributions, ratio):
    result = {}
    for distribution, scale in zip(distributions, (1 - ratio, ratio)):
        for x, probability in distribution.items():
            result[x] = result.get(x, 0) + scale * probability
    return result


def endpoints(low, high, mean):
    assert low <= mean <= high
    if low == high:
        return {low: F(1)}
    return {low: (high - mean)/(high - low), high: (mean - low)/(high - low)}


def moment_law(low, high, mean, second, inner):
    extreme = endpoints(low, high, mean)
    minimum = sum(x*x*p for x, p in inner.items())
    maximum = sum(x*x*p for x, p in extreme.items())
    assert minimum <= second <= maximum
    law = interpolate((inner, extreme), (second-minimum)/(maximum-minimum)
                      if minimum < maximum else F(0))
    assert sum(law.values()) == 1 and min(law.values()) >= 0
    assert sum(x*p for x,p in law.items()) == mean
    assert sum(x*x*p for x,p in law.items()) == second
    return law


def check(k, mass):
    a = mass/k
    rest = 1 - mass
    D = 1 - 2*a + k*a*a
    first = (1-2*a)/(4*D)
    denominator = k*(2-mass) if k % 2 else 2*k-(k+1)*mass
    second = QUARTER - mass/(4*denominator)
    optimum = max(first, second)
    if mass == 0:
        assert optimum == QUARTER
        return
    if mass == 1:
        assert optimum == core_edges(k, F(k, 2))
        return
    g = rest/mass
    limit = k*g/2
    mean = mass*rest/(2*D)
    moment = k*rest**2/(4*D)
    if (rest**2 >= F(1,k+1) if k % 2 else mass <= F(k,k+2)):
        assert optimum == first
        d = min(F(k, 2), floor(limit + HALF) - HALF if k % 2 else F(floor(limit)))
        inner = endpoints(-HALF, HALF, mean) if k % 2 else endpoints(F(0), F(1), mean)
        law = moment_law(-d, d, mean, moment, inner)
        trials = [(F(k,2)+u,(HALF-a*(F(k,2)+u))/rest,p)
                  for u,p in law.items() if p]
    else:
        assert optimum == second
        q = 1 - 4*optimum
        if k % 2:
            d = min(F(1), 1/(k*g))
            law = moment_law(-d,d,-q,q,{-q:F(1)})
        else:
            law = {-1:q, 0:1-q}
        trials = [(F(k,2)-limit*v,(1+F(v))/2,p) for v,p in law.items() if p]
    for s,z,p in trials:
        assert 0 <= s <= k and 0 <= z <= 1 and a*s + rest*z == HALF
    coefficients = [sum(p * f(s,z) for s,z,p in trials) for f in
                    (lambda s,z:core_edges(k,s),lambda s,z:s*z/k,lambda s,z:z*z)]
    assert coefficients == [optimum]*3, (k,mass,coefficients,optimum)
    # Independently test the supporting line of the high-coverage example.
    slope = F(1,k if k % 2 else k-1)
    X = 1/(1+2*k*slope*g)
    Y = (1-X)/(1+g)
    W = g*Y
    assert X + Y + W == 1
    for z in (F(j,8) for j in range(9)):
        s = (HALF-rest*z)/a
        if 0 <= s <= k:
            assert X*core_edges(k,s) + Y*s*z/k + W*z*z >= second


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    count = 0
    for k in range(2, 26):
        for m in range(101):
            check(k, F(m,100))
            count += 1
        check(k, F(k,k+2))
        count += 1
    print(count, "exact moment and edge-coefficient checks passed")
