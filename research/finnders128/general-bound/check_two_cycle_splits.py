"""Exact least half on the two-cycle graph with six heavy labels and three freely split pairs."""
from functools import cache
from itertools import combinations
from math import gcd

# Homogeneous coordinates (1,h1,h2,h3). Heavy capacities are two, light pairs 1±hi.
UNIT = (1,0,0,0)
HEAVY = (2,0,0,0)
CAP = [HEAVY]*6 + [tuple(int(k==0)+sign*int(k==j+1) for k in range(4))
                    for j in range(3) for sign in (1,-1)]
DOMAIN = ((1,-1,0,0), (0,1,-1,0), (0,0,1,-1), (1,0,0,1), (0,0,1,0))
EDGES = [(u,v) for u,v in combinations(range(12),2)
         if (u%6//2!=v%6//2 and u%2!=v%2 if u//6==v//6 else u%6//2==v%6//2)]
PAIRS = [(i,j) for i in range(4) for j in range(i,4)]


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def det3(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])


def intersection(rows):
    out = []
    for j in range(4):
        out.append((-1)**j*det3(*(a[:j]+a[j+1:] for a in rows)))
    if not out[0]:
        return None
    g = gcd(*out)*(1 if out[0]>0 else -1)
    return tuple(x//g for x in out)


@cache
def vertices(planes):
    found=set()
    for rows in combinations(planes,3):
        p=intersection(rows)
        if p and all(dot(a,p)>=0 for a in planes):
            found.add(p)
    return tuple(sorted(found))


def products(a,b):
    return tuple(a[i]*b[j] if i==j else a[i]*b[j]+a[j]*b[i] for i,j in PAIRS)


def twice_mixed(a,b):
    return tuple(a[i]*b[j]+a[j]*b[i] for i,j in PAIRS)


@cache
def mixed_points(points):
    return tuple(twice_mixed(a,b) for i,a in enumerate(points) for b in points[i:])


def main():
    # The explicit nine-unit half works on every point of the ordered domain.
    profile = [(0,0,0,0)]*12
    for i in (4,5,6,7,8,9):
        profile[i] = CAP[i]
    profile[0] = UNIT
    assert tuple(map(sum,zip(*profile))) == (9,0,0,0)
    cost = tuple(map(sum,zip(*(products(profile[u],profile[v]) for u,v in EDGES))))
    assert cost == tuple(6 if ij==(0,0) else -2 if ij==(1,2) else 0 for ij in PAIRS)
    checked=0
    for mask in range(4096):
        full=[i for i in range(12) if mask>>i&1]
        gap=tuple(9*UNIT[k]-sum(CAP[i][k] for i in full) for k in range(4))
        base=[0]*len(PAIRS)
        base[0]=-6
        base[PAIRS.index((1,2))]=2
        for u,v in EDGES:
            if mask>>u&1 and mask>>v&1:
                base=[x+y for x,y in zip(base,products(CAP[u],CAP[v]))]
        for pivot,cap in enumerate(CAP):
            if mask>>pivot&1:
                continue
            upper=tuple(x-y for x,y in zip(cap,gap))
            planes=DOMAIN+(gap,upper)
            points=vertices(planes)
            if not points:
                continue
            neighbours=[u if v==pivot else v for u,v in EDGES
                        if (v==pivot and mask>>u&1) or (u==pivot and mask>>v&1)]
            marg=tuple(sum(CAP[v][k] for v in neighbours) for k in range(4))
            q=tuple(x+y for x,y in zip(base,products(marg,gap)))
            assert all(dot(q,z)>=0 for z in mixed_points(points)), (mask,pivot,q)
            checked+=1
    assert checked == 12310
    print(f'PASS: exact lower bound on all {checked:,} feasible mask-and-pivot domains.')


if __name__=='__main__':
    assert __debug__
    main()
