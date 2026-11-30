"""Exact half minimum on the Petersen graph with two additional star centres."""
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import gcd

P, A, B = (1,0,0), (0,1,0), (0,0,1)
CAP = [P]*10+[A,B]
TOTAL = (10,1,1)
LABELS = [(1<<i)|(1<<j) for i,j in combinations(range(5),2)]+[30,29]
EDGES = [(i,j) for i,j in combinations(range(12),2) if (LABELS[i]^LABELS[j]).bit_count()==4]
MONOMIALS = list(combinations_with_replacement(range(3),2))


def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(n,a): return tuple(n*x for x in a)


def product(a,b):
    return tuple(a[i]*b[j]+(a[j]*b[i] if i!=j else 0) for i,j in MONOMIALS)


@cache
def vertex_tests(planes):
    rays=set()
    for a,b in combinations(planes,2):
        v=tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
        g=gcd(*v)
        if not g:
            continue
        for sign in (1,-1):
            w=tuple(sign*x//g for x in v)
            if all(dot(k,w)>=0 for k in planes):
                rays.add(w)
    return tuple(tuple(x[i]*y[j]+x[j]*y[i] for i,j in MONOMIALS)
                 for x,y in combinations_with_replacement(sorted(rays),2))


def verify():
    from check_regular_p6 import CLEBSCH, induced
    target = induced(CLEBSCH,0x1ffe)
    image = [11,7,8,9,3,4,5,0,1,2,6,10]
    assert sorted(image) == list(range(12))
    assert all(bool(target[image[i]] >> image[j] & 1) == ((i,j) in EDGES)
               for i,j in combinations(range(12),2))
    # The polynomial to be bounded below is twice the edge cost.
    regimes = [
        ([(2,-1,-1)], product(P,(4,-1,1))),
        ([(-2,1,1),(4,-1,-1)], product((1,0,1),(4,-1,-1))),
    ]
    count=0
    for mask in range(1<<12):
        full=[i for i in range(12) if mask>>i&1]
        gap=tuple(TOTAL[k]-2*sum(CAP[i][k] for i in full) for k in range(3))
        internal=[product(CAP[i],CAP[j]) for i,j in EDGES if (mask>>i&1) and (mask>>j&1)]
        base=tuple(2*sum(row[k] for row in internal) for k in range(6))
        for pivot,cap in enumerate(CAP):
            if mask>>pivot&1:
                continue
            neighbours=[i+j-pivot for i,j in EDGES if (pivot==i or pivot==j) and mask>>(i+j-pivot)&1]
            marginal=tuple(sum(CAP[i][k] for i in neighbours) for k in range(3))
            extra=product(gap,marginal)
            for region,answer in regimes:
                tests=vertex_tests(tuple([P,B,(0,1,-1),gap,sub(scale(2,cap),gap)]+region))
                if tests:
                    delta=tuple(x+y-z for x,y,z in zip(base,extra,answer))
                    assert all(dot(delta,v)>=0 for v in tests), (mask,pivot,region)
                    count+=1
    print(f'PASS: exact two-spoke minimum on {count:,} feasible profile regions.')


if __name__=='__main__':
    assert __debug__
    verify()
