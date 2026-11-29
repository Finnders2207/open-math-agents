"""Certify all unequal cut sizes for unions of balanced bicliques."""
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from math import lcm
from check_component_balance import frontier

T = F(199, 10000)
A = F(67, 250)
C = F(29, 125)
ONE = F(1)
counts = Counter()


@lru_cache(None)
def x_frontier(qbin, n):
    return frontier(n, F(qbin,500))


def test(x0,x1,v0,v1,s0,s1,depth):
    if s1 < v0 or s0 > 3*v1:
        return True
    v0 = max(v0,s0/3)
    s0 = max(s0,v0)
    b0,b1=1-x1,1-x0
    m=x1*(1-x1)
    if m*(F(1,2)-C*s0)/4 <= T:
        return True
    # D is the sum of squares of all Y masses other than the largest.
    t0=max(0,s0-v1)
    t1=min(2*v1,s1-v0)
    y0=min(t0,v0)
    y1=min(t1,v1)
    z1=max(0,t1-v0)
    dmax=min(v1*(1-v0),max(y1*y1+z1*(1-v0-y0), t1*(1-v0)/2))
    omit=1-x1/b0
    if b1*b1*(v1*v1+dmax-v0*min(v0,omit))/4 <= T:
        return True
    h1=max(0,F(1,2)-b0*(1-v1/2))
    h0=F(1,2)-b1*(1-v0/2)
    tail=b1*b1*dmax/4
    if tail+h1*b1*(1-(1-A)*v0)/2 <= T:
        return True
    # K=U-average |T_ij| on the largest Y component.
    # Taking all of X and filling from this Y component bounds U if the component is large enough.
    upper_u=F(1,2)
    if h0>=0 and v0>0:
        # Both inequalities hold for a putative counterexample. When converting a
        # signed quotient to a lower bound, use the correct endpoint of v.
        def divide_v(num):
            return num/(v1 if num>=0 else v0)
        lower_k=divide_v(4*T/m-(1-v0)/2)
        if tail<T and h1>0:
            lower_k=max(lower_k,divide_v(2*(T-tail)/(b1*h1)-(1-v0)))
        if lower_k>=A:
            return True
        upper_u=min(upper_u,(A-2*C*lower_k)/(1-2*C))
        if upper_u<=0:
            return True
    # x*(1/2-x) decreases on [1/4,1/2].
    qlo=max(0,(4*T-4*x0*(F(1,2)-x0)*upper_u)/(x1*x1))
    qbin=int(500*qlo)
    if qbin>500:
        return True
    n=400 if depth<20 else 1000
    # Evaluate the six monotone rules in integers. p and s may have
    # non-dyadic denominators after v0=max(v0,s0/3).
    scale=lcm(n,v0.denominator,s0.denominator)
    p,s=int(v0*scale),int(s0*scale)
    rhs=(4*T/m-A)*1000*scale**2
    limit=rhs.numerator//rhs.denominator
    stride=scale//n
    for i,j in x_frontier(qbin,n):
        a,c=i*stride,j*stride
        if min((scale-c)*(232*scale-36*p),(scale-s)*(232*scale-36*a),
               (scale-p)*(232*scale-196*a-36*c),(scale-a)*(232*scale-196*p-36*s),
               196*(c-a)*(scale-s)+232*(scale-c)*(scale-p),
               196*(s-p)*(scale-c)+232*(scale-s)*(scale-a))>limit:
            return False
    return True


def prove(bounds,depth=0):
    if test(*bounds,depth):
        counts['leaves']+=1
        counts['max_depth']=max(counts['max_depth'],depth)
        return
    if depth>=39:
        raise ArithmeticError(tuple(float(t) for t in bounds))
    # Subdivision only; the endpoint tests prove the closed boxes.
    dim=max((0,2,4),key=lambda i:(bounds[i+1]-bounds[i])*(5 if i==0 else 1))
    middle=(bounds[dim]+bounds[dim+1])/2
    a,b=list(bounds),list(bounds)
    a[dim+1]=b[dim]=middle
    prove(a,depth+1)
    prove(b,depth+1)


if __name__=='__main__':
    assert __debug__
    # On x<=1/4 either Q_Y<=2/5 or its largest mass exceeds 2/5.
    assert F(3,16)*F(2,5)/4 < T
    assert F(3,16)*(F(1,2)-C*F(2,5))/4 < T
    prove([F(1,4),F(1,2),F(0),ONE,F(0),ONE])
    print('Closed cover',dict(counts), 'frontiers',x_frontier.cache_info(),flush=True)
