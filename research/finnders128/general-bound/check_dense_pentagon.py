"""Verify the rational margins and edge coefficients of the dense five-cycle proof."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product

def edge(a,b):
    return (a-b)%5 in (1,4)

def check_parameters(tau,q):
    p=F(1,5)-q
    t=tau+q
    assert tau+5*q/8<F(1,40)
    lo=(F(1,10)-q)/(F(1,5)+q)
    hi=(F(1,2)-2*p)/p
    assert 0<lo<=hi<1 and t<p
    inter=(1+hi)/5
    same=(2+hi**2)/5
    assert same/2<=inter
    trials=[(a,b,j) for a,b in combinations(range(5),2) if not edge(a,b)
            for j in range(5) if j not in (a,b) and edge(a,j)!=edge(b,j)]
    assert len(trials)==10
    for a,b in combinations_with_replacement(range(5),2):
        def coefficient(fill):
            value=0
            for u,v,w in trials:
                def f(i):
                    return 1 if i in (u,v) else fill if i==w else 0
                value+=f(a)*f(b)
            return value/10
        if edge(a,b):
            assert coefficient(lo)==lo/5
        else:
            assert coefficient(hi)==(same if a==b else inter)
            assert sum(edge(a,c) and edge(b,c) for c in range(5))==(2 if a==b else 1)
    for strong in product((False,True),repeat=5):
        indices=[i for i in range(5) if strong[i]]
        if not indices or any(edge(a,b) for a,b in combinations(indices,2)):
            continue
        possible=[k for k in range(5) if not any(edge(k,i) for i in indices)]
        label=(indices[0]+1)%5 if len(indices)==1 else next(k for k in range(5) if all(edge(k,i) for i in indices))
        wrong=[k for k in possible if not edge(label,k)]
        assert len(wrong)==2-len(indices) and label not in wrong
    # Coefficients of (1-Z)(1/50-3Z/25) from the expected template cost.
    assert F(1,50)+F(3,25)==F(7,50)
    endpoint=(2+hi)/5
    assert endpoint>=F(1,2)
    assert endpoint*(5*t+q)<F(7,50)-3*q/25
    margin=lo/5-q*inter/p-t*inter/(p-t)
    assert margin>0
    return margin

def main():
    thresholds=[(F(j,2000),F(min((1830-19*j)//10,399-8*j),10000)) for j in range(1,50)]
    integral=sum(q/2000 for tau,q in thresholds)
    assert integral==F(6019,20000000)>F(3,10000)
    margins=[check_parameters(tau,q) for tau,q in thresholds]
    print('PASS: 49 degree thresholds, ten trials, all fifteen label pairs; minimum repair margin',min(margins))

if __name__=='__main__':
    assert __debug__
    main()
