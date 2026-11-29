"""Rational cover of the two endpoint degrees for the sparse edge-density theorem."""
from fractions import Fraction as F
from collections import Counter
import sys

T = F(1,50)
HALF = F(1,2)
P = 8*T


def rejects(al, ah, bl, bh, rho):
    # The first root maximizes degree. Its second root has maximum degree in its neighborhood.
    density = min(rho,ah)
    rl,rh = 1-ah-bh, 1-al-bl
    # Lower and upper bounds for the three nonnegative mixing weights.
    w0lo,w0hi = (1-2*ah)**2*(1-2*bh),(1-2*al)**2*(1-2*bl)
    w1lo,w1hi = (1-2*ah)*(1-2*bh),(1-2*al)*(1-2*bl)
    w2lo,w2hi = 2*(1-2*ah)*bl,2*(1-2*al)*bh
    def gain_for(zl,zh,dens):
        t=max(0,min(zl,1-zh))
        best=0
        for k in (10,11,12,13,14):
            v=max(0,t*(1-t)-F(1,4*k))
            best=max(best, v*(dens-F(1,k))/(2*(k-1)))
        return best
    lower = P + 8*rl**2*gain_for(HALF/rh,HALF/rl,P)
    gain0 = gain_for((HALF-ah-bh)/rh,(HALF-al-bl)/rl,lower)
    gain1 = gain_for((HALF-ah)/rh,(HALF-al)/rl,lower)
    gain2 = gain_for((HALF-bh)/rh,(HALF-bl)/rl,lower)
    improvement = rl**2*(w0lo*gain0+w1lo*gain1+w2lo*gain2)/(w0hi+w1hi+w2hi)
    # f(rho,a,b) in Razborov 4.3, using 1-4a+4a²=(1-2a)².
    numer = (1-2*bl)*(density*((1-2*al)**2+4*ah*bh) + 2*ah*bh*(1-2*al-2*bl))
    denom = 8*(1-ah-bh+2*al*bl)*rl
    return numer/denom - improvement <= T


def check(rho, maxdepth=40):
    counts=Counter()
    def rec(al,ah,bl,bh,depth):
        if bl>ah or rejects(al,ah,bl,bh,rho):
            counts[depth]+=1
            return
        if depth>=maxdepth:
            raise ValueError(tuple(map(float,(al,ah,bl,bh))))
        if ah-al > bh-bl:
            mid=(al+ah)/2
            rec(al,mid,bl,bh,depth+1)
            rec(mid,ah,bl,bh,depth+1)
        else:
            mid=(bl+bh)/2
            rec(al,ah,bl,mid,depth+1)
            rec(al,ah,mid,bh,depth+1)
    rec(F(7,40),F(1,4),F(0),F(1,4),0)
    print(rho, sum(counts.values()), max(counts), flush=True)

if __name__=='__main__':
    assert __debug__
    check(F(sys.argv[1]) if len(sys.argv)>1 else F(357,2000))
