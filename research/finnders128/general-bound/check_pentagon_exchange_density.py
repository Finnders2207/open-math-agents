"""Verify the degree-deficit charges for sparse halves above edge density 99/500."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import lcm

def verify_interval(a,q,gap,theta):
    p,P=F(1,5)-q,F(1,5)+q
    lower_fraction=(F(1,10)-q)/P
    upper_fraction=(F(1,10)+2*q)/P
    A=lower_fraction/5-F(1,100000)
    I=(1+upper_fraction)/5
    S=(2+upper_fraction**2)/5
    K=(2+upper_fraction)/5
    B=A-q*I/p
    outer_deficit=2*gap-a*(F(1,5)-a)
    assert 0<=a<q<F(1,10) and 0<lower_fraction<=upper_fraction<1
    assert outer_deficit>0 and B>0 and K>=F(1,2) and S/2<=I
    unit=lcm(p.denominator,P.denominator,5)*64
    low,top=int(p*unit),int(P*unit)
    coeff=(B,S,I,K,F(7,50)-3*q/25-K*q-F(1,100000),A*(1-theta)/q,A*theta/outer_deficit)
    scale=lcm(*(x.denominator for x in coeff))
    b,s,i,k,free,base,boost=(int(x*scale) for x in coeff)
    degree_cut=(F(2,5)-q)*unit
    assert degree_cut.denominator==1
    degree_cut=int(degree_cut)
    @cache
    def terms(v):
        energy=sum(v[j]*v[(j+1)%5] for j in range(5))
        scores=[]
        for j in range(5):
            miss=max(0,low-v[j-1])+max(0,low-v[(j+1)%5])
            wrong=s*v[j]+i*(v[j-2]+v[(j+2)%5])
            scores.append(unit**2*(b*miss-wrong))
        scores.append(unit**2*(free*unit-k*sum(v)))
        return energy,scores
    intervals=[(0,low),(low,top)]
    todo=[tuple(zip(*parts)) for parts in product(intervals,repeat=5)]
    boxes=0
    cap=q*q+gap
    while todo:
        lo,hi=todo.pop()
        boxes+=1
        if terms(lo)[0]*cap.denominator>cap.numerator*unit**2 or 5*sum(lo)>2*unit:
            continue
        factor=base*unit+boost*max(0,degree_cut-sum(hi))
        good=63
        for v in product(*zip(lo,hi)):
            energy,scores=terms(v)
            good &= sum(1<<j for j,value in enumerate(scores) if value+energy*factor>=0)
            if not good:break
        if good:continue
        j=max(range(5),key=lambda j:hi[j]-lo[j])
        mid=(lo[j]+hi[j])//2
        assert mid>lo[j],(a,q,theta,lo,hi)
        left=list(hi);left[j]=mid
        right=list(lo);right[j]=mid
        todo.extend([(lo,tuple(left)),(tuple(right),hi)])
    return boxes

def main():
    gap=F(1,500)
    stop=F(23,1000)
    assert 50*gap==F(1,10) and stop*(F(1,5)-stop)>2*gap
    assert F(2,5)-10*gap>F(23,70)
    start=F(0)
    checked=[]
    for j,theta in zip(range(16,23),[F(0),F(1,4),F(1,4),F(49,100),F(1,4),F(1,4),F(1,4)]):
        end=F(j+1,1000)
        checked.append(verify_interval(start,end,gap,theta))
        start=end
    assert start==stop
    print('PASS: edge density',F(1,5)-gap,'on seven intervals; boxes',checked,'total',sum(checked))

if __name__=='__main__':
    assert __debug__
    main()
