"""Certify the five-cycle count while retaining the current maximum degree."""
from fractions import Fraction as F

T = F(1, 50)

def strip_bound(mass, degree_steps):
    drop = mass*(1-mass)/(1-2*mass)**2
    bounds = []
    for index in range(degree_steps):
        lo, hi = F(index, 2*degree_steps), F(index+1, 2*degree_steps)
        target = T - max(F(0), hi/2-4*T)*drop
        if hi/8 <= target:
            continue
        nearest = min(hi, max(lo, F(1,4)))
        k = nearest*(F(1,2)-nearest)
        gap = 4*target-k
        if gap <= 0:
            return F(0)
        # Choose the scale so the linear upper estimate is K=(8 target + k)/3.
        scale = 8*gap/(3*(1-lo))
        upper = k+scale*(1-lo)/4
        assert 2*target <= upper < 4*target
        bounds.append(scale**2 * upper*(1-upper/(4*target)))
    return min(bounds)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable Python assertions')
    steps=50
    width=F(1,20*steps)
    total=sum(width*(1-i*width)**4 * strip_bound(i*width,120)
              for i in range(1,steps+1))
    assert total > F(1,3_000_000)
    print('Certified lower count times 10^12 exceeds', (10**12*total).__floor__())
    m=F(1,31)
    a=(1-2*m)**2/(4*(1-m)**2)
    b=a*(1+m)/2+m/2
    assert b*b/(4*a) < T
    assert F(1,64)/(1-2*F(1,18))**2 < T
    print('Root-avoiding deletion bound at 1/31:', b*b/(4*a))
