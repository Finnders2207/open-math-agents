"""Exact two-variable certificate for sparse halves in half-biregular cuts."""
from fractions import Fraction as F
from collections import Counter

T = F(1, 50)
x0 = F(2, 5)
xmin = F(81, 200)
tmax = F(1, 25)
def k(x): return x*(1-x)
def height(x): return F(1,5)/x-F(1,4)
def cap(x): return 1-8*T/k(x)
def density(x): return 4*T/k(x)

# If t >= 1/25, the sorted masses are majorized by this vector.
assert sum(v*v for v in (F(36,100),F(36,100),F(24,100),F(4,100))) < F(8,25)
# The same majorization applies when v_2 + v_3 <= 3/5.
# The low-height endpoint follows using v_1 >= (1-t)/3.
assert F(1,4)*((1-tmax)*(F(1,16)+F(1,8)/12)+tmax/4) == T
# Near the Petersen endpoint use d=cap(x)-1/3 and t<=3(x-2/5)/5.
dmax=cap(xmin)-F(1,3)
assert (F(1,2)+6*dmax)/(F(2,3)-4*dmax-2*tmax)*F(5,9) < F(3,5)
assert height(xmin)>F(6,25)
assert F(3,5)*F(1,4)*(1/(32*F(6,25))-F(1,16)-F(6,25)/12)<F(1,120)

outcomes=Counter()
def cover(lo,hi,l,r,depth):
    # All functions are bounded in the direction shown throughout the closed box.
    m=cap(hi)
    low_density=density(hi)
    if 2*m*m + (1-l-2*m)**2 + r*r < low_density:
        outcomes['mass']+=1
        return
    lower_v=max((1-r)/3, (low_density-r*r)/(1-l))
    coeff=(1-l)/4-lower_v/2
    assert coeff>=0
    upper=k(hi)*((1-l)/16 + height(lo)*coeff + r/(32*height(hi)))
    if upper<T:
        outcomes['cost']+=1
        return
    assert depth<60, (lo,hi,l,r,upper)
    if hi-lo>=r-l:
        mid=(lo+hi)/2
        cover(lo,mid,l,r,depth+1)
        cover(mid,hi,l,r,depth+1)
    else:
        mid=(l+r)/2
        cover(lo,hi,l,mid,depth+1)
        cover(lo,hi,mid,r,depth+1)
cover(xmin,F(1,2),F(0),tmax,0)
print("Rational boxes", dict(outcomes), "endpoint bounds verified")
