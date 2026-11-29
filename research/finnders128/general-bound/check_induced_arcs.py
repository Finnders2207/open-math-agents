"""Exact positive autocorrelation error, using a disjoint-pair matching."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial

SCALE = 10**7


@lru_cache(None)
def upper_weight(x):
    x = min(x, 1-x)
    if x <= F(1, 4):
        return 0
    # cos(pi*(1-2*x)) decreases on this interval; use pi > 333/106.
    angle = F(333, 106)*(1-2*x)
    cosine = sum((-1)**h * angle**(2*h)/factorial(2*h) for h in range(5))
    weight = max(0, 1-4*x+cosine)
    return -((-weight.numerator*SCALE)//weight.denominator)


def matching(weights, low, high, shift):
    return (sum(weights[low:high+1]) -
            sum(min(weights[i], weights[i+shift]) for i in range(low, high-shift+1)))


def finite(m):
    weights = [upper_weight(F(j, m)) for j in range(m)]
    return F(max((matching(weights, l, m-l, l) for l in range(m//4+1, (m+1)//2)),
                 default=0), m*SCALE)


def continuous():
    # l is the least occupied positive-error angle. Replace it by the lower
    # grid endpoint L/N, expand the integration domain for the first sum,
    # then contract it for the subtraction. Use the 4-Lipschitz property.
    n = 2048
    # Lower weights use an upper approximation with a uniform proved error.
    # pi-333/106 < 1/5000, and (11/7)^10/10! < 1/30000.
    assert F(355, 113)-F(333, 106) < F(1, 5000)
    assert F(11, 7)**10/factorial(10) < F(1, 30000)
    upper = [upper_weight(F(j,n)) for j in range(n+1)]
    lower = [max(0,v-(SCALE//4000+1)) for v in upper]
    err = (4*SCALE+n-1)//n
    total = 0
    for L in range(n//4,n//2):
        # Bound weights at left endpoints of the bins.
        pos = sum(v+err for v in upper[L:n-L])
        neg = sum(max(0,min(lower[j]-err,lower[j+L]-2*err))
                  for j in range(L+1,n-2*(L+1)))
        total = max(total,pos-neg)
    return F(total,n*SCALE)


if __name__ == '__main__':
    assert __debug__
    supremum = continuous()
    # The two closed sums differ from the corresponding integrals by at
    # most 2/m in total, using the left rectangles plus one endpoint.
    # For f bound both directions; for the subtracted g only a lower bound
    # is needed and the additional nonnegative endpoint may be omitted.
    assert supremum + F(2, 512) < F(3, 50)
    values = [(finite(m),m) for m in range(2,512)]
    ordinary = max(pair for pair in values if pair[1] not in (5,11))
    assert ordinary[0] < F(3, 50)
    upper5, upper11 = dict((m,u) for u,m in values)[5], dict((m,u) for u,m in values)[11]
    assert upper5 < F(21,250) and upper11 < F(6212,100000)
    print('Continuous upper bound',supremum,'plus sampling error at most 2/m')
    print('Largest ordinary finite bound and order', *ordinary)
    print('Exceptional orders 5 and 11',upper5,upper11)
    w11 = [upper_weight(F(j,11)) for j in range(11)]
    assert all(F(matching(w11,l,11-l,l),11*SCALE)<F(3,50) for l in (3,5))
    assert F(sum(w11[4:8]),11*SCALE) < F(6212,100000)
    assert (F(1,2)+2*(1-F(3,50)/F(6212,100000)))/3 < F(191,1000)
    assert (F(1,2)+3*(1-F(2,25)/F(21,250)))/4 < F(191,1000)
    assert F(3,50)/F(21,250) > F(7,10)
