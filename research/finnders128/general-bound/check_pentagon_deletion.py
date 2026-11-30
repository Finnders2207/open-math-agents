"""Certify the multi-affine five-cycle neighbourhood inequalities on exact boxes."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import lcm

def verify(q,level=5,strict=False,refined=False):
    p=F(1,5)-q
    upper=F(1,5)+q
    lo=(F(1,10)-q)/upper
    hi=(F(1,10)+2*q)/upper if refined else (F(1,2)-2*p)/p
    assert 0<lo<=hi<=1
    A=lo/5
    I=(1+hi)/5
    S=(2+hi**2)/5
    K=(2+hi)/5
    if strict:
        A*=F(999,1000)
    B=A-q*I/p
    assert B>0 and S/2<=I and K>=F(1,2)
    # Each entry of v records the core neighbour mass in a five-cycle class.
    unit=lcm(p.denominator,upper.denominator)*2**level
    lower=int(p*unit)
    top=int(upper*unit)
    saving=F(7,50)-3*q/25-K*q-(F(1,10000) if strict else 0)
    coeff=(B,A/q,S,I,K,saving)
    scale=lcm(*(v.denominator for v in coeff))
    b,e,s,i,k0,free=(int(v*scale) for v in coeff)
    @cache
    def labels(v):
        energy=e*sum(v[j]*v[(j+1)%5] for j in range(5))
        def allowed(j):
            miss=max(0,lower-v[j-1])+max(0,lower-v[(j+1)%5])
            wrong=s*v[j]+i*(v[(j-2)%5]+v[(j+2)%5])
            return b*unit*miss+energy>=unit*wrong
        options=sum(1<<j for j in range(5) if allowed(j))
        if energy+free*unit**2>=unit*k0*sum(v):
            options|=32
        return options
    boxes=0
    ranges=[(0,lower),(lower,top)]
    todo=[tuple(zip(*parts)) for parts in product(ranges,repeat=5)]
    while todo:
        low,high=todo.pop()
        boxes+=1
        valid=63
        for vertex in product(*zip(low,high)):
            valid &= labels(vertex)
            if not valid:break
        if valid:continue
        j=max(range(5),key=lambda ix:high[ix]-low[ix])
        mid=(low[j]+high[j])//2
        if mid==low[j]:
            return False,boxes,low,high
        a=list(high);a[j]=mid
        btm=list(low);btm[j]=mid
        todo.extend([(low,tuple(a)),(tuple(btm),high)])
    return True,boxes

if __name__=='__main__':
    assert __debug__
    result=verify(F(1,61))
    assert result==(True,3342), result
    assert verify(F(1,61),strict=True)==(True,3350)
    # A homomorphism of an outer pentagon to itself can be normalized to the identity.
    # The inner vertices of Petersen form a five-cycle with step two.
    assert all(any((s[j]-2-s[(j+2)%5])%5 not in (1,4) for j in range(5))
               for s in product((-1,1),repeat=5))
    b=F(1,5800)
    delta=20*b/3
    p=F(1,5)-2*delta
    upper=F(1,5)+3*delta
    lo=(F(1,10)-delta)/upper
    hi=(F(1,2)-2*p)/p
    assert 0<lo<=hi<1
    assert 4*(2+hi**2)*b/(p*lo)<F(1,61)
    q=F(1,61)
    gap=F(17,11895)
    def improvement(u):
        return u*(F(1,25)-2*u/5+gap)-2*gap/5
    assert q<50*gap<F(1,5)
    assert F(2,5)-10*gap>F(23,70)==F(2,7)*F(4,5)+F(1,10)
    assert improvement(q)==0 and improvement(50*gap)>0
    assert F(1,5)-gap==F(2362,11895)
    refined_q=F(1,57)
    assert verify(refined_q,strict=True,refined=True)==(True,5446)
    refined_b=F(1,5450)
    delta=20*refined_b/3
    p=F(1,5)-2*delta
    upper=F(1,5)+3*delta
    lo=(F(1,10)-delta)/upper
    hi=(F(1,2)-2*p)/p
    assert 0<lo<=hi<1 and 4*(2+hi**2)*refined_b/(p*lo)<refined_q
    print('Refined deletion theorem: 5446 boxes, vertex tolerance',refined_q,'edge tolerance',refined_b)
    print('PASS:',result[1],'boxes; edge tolerance',b,'and density threshold',F(1,5)-gap)
