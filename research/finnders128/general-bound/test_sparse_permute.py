"""Exact checks of the permutation gain and the three-profile polynomial combination."""
from fractions import Fraction as F
from itertools import permutations
from math import floor

for k in range(2,7):
    for z in (F(1,7), F(2,5), F(1,2), F(5,7), F(1)):
        j=floor(k*z)
        f=k*z-j
        entries=[F(1)]*j
        if j<k:
            entries+=[f]+[F(0)]*(k-j-1)
        weights=list(permutations(entries))
        v=z*(1-z)-f*(1-f)/k
        assert sum(w[0] for w in weights)/len(weights)==z
        assert sum(w[0]**2 for w in weights)/len(weights)==z*z+v
        assert sum(w[0]*w[1] for w in weights)/len(weights)==z*z-v/(k-1)
for ia in range(1,13):
    for ib in range(1,ia+1):
        a,b=F(ia,48),F(ib,48)
        r=1-a-b
        w0,w1,w2=(1-2*a)**2*(1-2*b),(1-2*a)*(1-2*b),2*(1-2*a)*b
        norm=w0+w1+w2
        # Unit masses on each of the four possible edge classes, in turn.
        for idx in range(4):
            c,s,t,h=(int(i==idx) for i in range(4))
            def cost(i,j):
                z=(F(1,2)-i*a-j*b)/r
                return i*j*c+i*z*s+j*z*t+z*z*h
            actual=(w0*cost(1,1)+w1*cost(1,0)+w2*cost(0,1))/norm
            rho=2*(c+s+t+h)
            expression=(1-2*b)*(rho*((1-2*a)**2+4*a*b)+2*(c+s)*(1-2*a-2*b))/(8*(1-a-b+2*a*b)*r)
            assert actual==expression
print('permutation marginals and all four edge coefficients verified')
