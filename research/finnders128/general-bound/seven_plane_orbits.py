"""Enumerate maximal symmetric sum-free sets up to GL(2,7) and count witness edges."""
from check_seven_plane import connection_sets
from itertools import product
def mask(S):
    return sum(1<<(7*x+y) for x,y in S)
def classes():
    family={mask(s) for s in connection_sets()};maximal=set(family)
    for m in family:
        for k in range(1,49):
            if not m>>k&1:continue
            a,b=divmod(k,7);h=7*(-a%7)+(-b%7)
            maximal.discard(m & ~(1<<k | 1<<h))
    maps=[]
    for a,b,c,d in product(range(7),repeat=4):
        if (a*d-b*c)%7:
            maps.append([1<<(7*((a*i+b*j)%7)+((c*i+d*j)%7)) for i,j in product(range(7),repeat=2)])
    while maximal:
        m=min(maximal);supp=[i for i in range(49) if m>>i&1]
        orbit={sum(g[i] for i in supp) for g in maps}
        assert orbit<=maximal
        maximal-=orbit;yield m,len(orbit)
WITNESSES = {
    34357641216: (24,268435342,49),
    68446863360: (168,268435354,63),
    111385001984: (252,253755390,70),
    379099299840: (84,178751594657236,54),
}


if __name__=='__main__':
    assert __debug__
    assert dict(classes()) == {s:v[0] for s,v in WITNESSES.items()}
    for steps, (orbit, full, expected) in WITNESSES.items():
        assert full.bit_count()==24 and not (full&1) and full < 1<<49
        doubled = [1]+[2*((full>>i)&1) for i in range(1,49)]
        total = 0
        for i in range(49):
            for j in range(i):
                delta = 7*((i//7-j//7)%7)+(i%7-j%7)%7
                if steps>>delta&1:
                    total += doubled[i]*doubled[j]
        assert total==2*expected
        print('orbit',orbit,'degree',steps.bit_count(),'doubled half cost',expected)
