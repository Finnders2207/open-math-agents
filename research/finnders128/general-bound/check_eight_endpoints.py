"""Exhaust the index-sixteen kernels and verify the strict scalar estimates."""
from fractions import Fraction as F
from itertools import combinations,product


def subset_check(orders):
    pts=list(product(*(range(n) for n in orders)))
    def total(i,j,sign):
        return pts.index(tuple((a+sign*b)%n for a,b,n in zip(pts[i],pts[j],orders)))
    add=[[total(i,j,1) for j in range(16)] for i in range(16)]
    sub=[[total(i,j,-1) for j in range(16)] for i in range(16)]
    tested=0
    for extra in combinations(range(1,16),6):
        r=(0,*extra)
        d={sub[i][j] for i in r for j in r}
        if len(d)==13:
            assert len({add[i][j] for i in r for j in r})!=13
        tested+=1
    return tested


def scalar_check():
    # For z+2w <= 39/32 the target reduces to a*sqrt(2)<b.
    h=2*F(39,32)
    a=h-F(32,25)
    b=F(64,25)-F(84,25)+h
    assert a>0 and b>0 and 2*a*a<b*b
    # The subgroup improvement for w<=13/32.
    a=F(13,32)
    b=F(32,25)-F(6,5)+F(19,64)+a/2
    assert b>0 and 2*a*a<b*b


if __name__=='__main__':
    scalar_check()
    counts=[subset_check(typ) for typ in ((8,2),(4,4),(4,2,2),(2,2,2,2))]
    assert counts==[5005]*4
    print(sum(counts),'seven-sets checked; no index-sixteen obstruction; both scalar bounds verified')
