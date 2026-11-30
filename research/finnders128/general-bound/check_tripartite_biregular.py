"""Outward-rounded interval proof for arbitrary tripartite pair densities."""
from fractions import Fraction as F
from collections import Counter
import sys

S = 10**9
HALF = S//2


def ceil_ratio(a,b):
    return -((-a)//b)


def low(x,y):
    return x*y//S


def high(x,y):
    return ceil_ratio(x*y,S)


def pair_cost(a):
    """a(.5-a) is decreasing on the class-size interval (1/4,1/2)."""
    return high(a,HALF-a)


def inspect(box,target):
    a,b,x,y,z = box
    # Intersect with a>=b>=c and a+b+c=1.
    a=(max(a[0],b[0],S-2*b[1]),a[1])
    b=(max(b[0],(S-a[1])//2),min(b[1],a[1]))
    c=(max(0,S-a[1]-b[1]),min(b[1],S-a[0]-b[0]))
    if any(l>h for l,h in (a,b,c)):
        return 'order',None
    # Under failure, all three pair trials cost greater than the target.
    x=(max(x[0],target*S//pair_cost(a[0])),x[1])
    y=(max(y[0],target*S//pair_cost(a[0])),y[1])
    z=(max(z[0],target*S//pair_cost(b[0])),z[1])
    x=(x[0],min(x[1],S-y[0],S-z[0]))
    y=(y[0],min(y[1],S-x[0],S-z[0]))
    z=(z[0],min(z[1],S-x[0],S-y[0]))
    if any(l>h for l,h in (x,y,z)):
        return 'pair',None
    for u,v,w,f,g,h in ((a,b,c,x,y,z),(b,a,c,x,z,y),(c,a,b,y,z,x)):
        ml=low(v[0],f[0])+low(w[0],g[0])
        mh=high(v[1],f[1])+high(w[1],g[1])
        if ml>=HALF:
            return 'neighborhood',None
        mh=min(mh,HALF)
        if u[0]+ml<HALF:
            continue
        mu=high(v[1],high(f[1],f[1]))+high(w[1],high(g[1],g[1]))
        excess=high(HALF-ml,mu)-target
        if excess<=0:
            return 'uniform',None
        # Outward upper bound on m-mu via t(1-t)=1/4-(t-1/2)^2.
        def variance_max(q):
            dist=max(0,q[0]-HALF,HALF-q[1])
            return S//4-low(dist,dist)
        diff=high(v[1],variance_max(f))+high(w[1],variance_max(g))
        V=low(low(4*v[0],w[0]),low(low(f[0],f[0]),low(g[0],g[0])))
        V=V*h[0]//(S-h[0])
        if excess*diff<=V*(HALF-mh) and excess*mu<=V*(u[0]+ml-HALF):
            return 'root',None
    return None,(a,b,x,y,z)


def check(goal=F(39,2000)):
    target=goal*S
    assert target.denominator==1
    # At and above this largest class, independent completion suffices.
    cut=F(81,200)
    assert cut*(F(1,2)-cut)/2 <= goal
    top=int(S*cut)
    box=((S//3,top),((S-top)//2,top),*((0,S),)*3)
    queue=[(box,0)]
    counts=Counter()
    depth_max=0
    while queue:
        box,depth=queue.pop()
        reason,tight=inspect(box,int(target))
        if reason:
            counts[reason]+=1
            depth_max=max(depth,depth_max)
            continue
        axis=max(range(5),key=lambda i:(tight[i][1]-tight[i][0])*(4 if i<2 else 1))
        l,h=tight[axis]
        mid=(l+h)//2
        assert l<mid<h,(tight,depth)
        for interval in ((l,mid),(mid,h)):
            child=list(tight)
            child[axis]=interval
            queue.append((tuple(child),depth+1))
    print('target',goal,'boxes',sum(counts.values()),'depth',depth_max,dict(counts))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    check(F(sys.argv[1]) if len(sys.argv)>1 else F(39,2000))
