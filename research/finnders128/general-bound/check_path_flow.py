"""Rational replay of the one-percent-below-half example with mean degree errors."""
from fractions import Fraction as F
p=F(207,1000)
sd=F(3,1000)
eta=F(1,1000)
P=p-2*sd
edge_error=sd*F(23,1000)
path_error=(p*eta/2+sd*F(16,1000))/P
assert F(23,1000)**2 >= F(509,1000)*eta
assert F(16,1000)**2 >= F(492,1000)*eta/2
x=F(396,1000); bmax=F(607,1000); I=F(2,47)
def bound(l,r):
    lm=1/(2*(1-l))
    hi=1/(2*(1-r))
    d=l*l-2*r*edge_error/p
    e=3*l-1-l*l-(3-2*l)*path_error
    assert min(d,e)>0
    corr=2*(p*d*d+P*e*e)-(F(1,2)+1-2*l)*eta**2
    crossing=r/4-lm*lm*corr
    assert crossing>0
    return (x*(1-x)*crossing+I*(F(1,4)-lm*lm*l*l)
            +hi*hi*r*(x*x*eta/2+bmax*bmax*edge_error)+hi*eta/4)
values=[bound(F(4910+i,10000),F(4911+i,10000)) for i in range(10)]
assert max(values)<F(1,50)
print("Ten intervals; exact upper bound", max(values), float(max(values)))
