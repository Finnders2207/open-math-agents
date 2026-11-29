"""Exact plane constraints for the 343-element kernel."""
from fractions import Fraction as F
from itertools import product
from math import gcd,isqrt,lcm
from functools import reduce
from pathlib import Path
import json
from check_order_seven import COS,C,phase,verify

P=list(product(range(7),repeat=2))
def rep(p):return min(p,tuple(-i%7 for i in p))
R=sorted({rep(p) for p in P})
IX={p:R.index(rep(p)) for p in P}
DIM=2*len(R)
SCALE=10**6

def dense(terms,cap):
    a=[0]*(DIM+1)
    for j,v in terms:a[j]+=v
    a[-1]=cap
    d=lcm(*(F(v).denominator for v in a))
    a=[int(v*d) for v in a]
    g=gcd(*a) or 1
    return tuple(v//g for v in a)

def common(plane_kernel=49):
    out=set()
    def add(terms,cap):out.add(dense(terms,cap))
    for j in range(25):
        add([(j,1),(25+j,-1)],0)
        if plane_kernel:
            add([(25+j,1),(j,-plane_kernel)],0)
        add([(j,7),(25,4)],7)
    for p in R:
        i=IX[p]
        for q in P:
            j=IX[q];k=IX[tuple((v+w)%7 for v,w in zip(p,q))]
            add([(i,1),(j,1),(25+k,1)],2)
            add([(i,7),(j,7),(k,7),(25+i,7),(25+j,7),(25+k,7)],29)
            if i:
                line=[IX[tuple((v*t+w)%7 for v,w in zip(p,q))] for t in range(7)]
                add([(u,1) for u in line]+[(25+i,4)],7)
        add([(IX[(x,y)],COS[phase(x)]-COS[phase(p[0]*x+p[1]*y)]-
              int(phase(p[0]*x+p[1]*y)!=0)) for x,y in P],0)
    return sorted(out)

def frequency(c,d):
    # c,d are counts in fibers of size 343. Return an attainable lower bound
    # on Re(z) in units 1/SCALE, after a rotation by a seventh root.
    h=343
    sq=SCALE*SCALE*c**3*d//(h*h*(h-c)*(h-d))
    root=isqrt(sq)
    assert 14*root>SCALE
    return 9*root//10

def groups(points):
    ans={}
    for a,b,c,d in points:
        f2=frequency(c,d)
        # Only the selected representation must be linear.
        h=343
        q=isqrt(SCALE*SCALE*d**3*b//(h*h*(h-d)*(h-b)))
        f3=9*q//10
        k,f=(2,f2) if f2>=f3 else (3,f3)
        assert k==2 or 14*q>SCALE
        key=(k, (c if k==2 else d)//17)
        ans.setdefault(key,[]).append((a,b,c,d,f))
    return ans

def hull(group,k,directions):
    out=[]
    for t in directions:
        assert len(t)==5 and all(type(i)==int for i in t) and t[-1]<=0
        cap=max(sum(w*v for w,v in zip(t[:4],p[:4]))*SCALE+t[4]*p[4]*343 for p in group)
        terms=[]
        for x,y in P:
            v=t[x]*2*C if x<4 else 0
            if x==k:v+=t[4]*(COS[phase(y)]+int(y!=0))
            terms.append((IX[x,y],F(v,2*C*7)))
        out.append(dense(terms,F(cap,343*SCALE)))
    return out

def check_leaf(rows,leaf):
    a=[0]*(DIM+1)
    for i,w in leaf:
        assert type(w)==int and w>0 and 0<=i<len(rows)
        for j,v in enumerate(rows[i]):a[j]+=w*v
    assert sum(min(0,v) for v in a[:-1])>a[-1]

def walk(rows,tree,fixed):
    if tree[0]=='f':
        check_leaf(rows,tree[1]);return 1
    j,zero,one=tree
    assert type(j)==int and 0<=j<25 and j not in fixed
    return (walk(rows+[dense([(25+j,1)],0)],zero,fixed|{j})+
            walk(rows+[dense([(25+j,-1)],-1)],one,fixed|{j}))

if __name__=='__main__':
    assert __debug__
    pts=set()
    verify(222,245,True,343,pts)
    sets=groups(pts);base=common()
    cert=json.loads(Path(__file__).with_name('seven-rank-four.json').read_text())
    assert sorted(tuple(x['group']) for x in cert)==sorted(sets)
    for part in cert:
        key=tuple(part['group']);rows=base+hull(sets[key],key[0],part['directions'])
        print(key,len(sets[key]),walk(rows,part['tree'],set()),flush=True)
