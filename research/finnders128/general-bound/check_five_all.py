"""Exact verification of the five-phase density cover and the two plane LP trees."""
import json
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, lcm
from pathlib import Path

N = 1000
PREC = 10**6
POINTS = list(product(range(5), repeat=2))
def negative(p):
    return tuple(-x % 5 for x in p)
REPS = sorted({min(p,negative(p)) for p in POINTS})
IDS = [REPS.index(min(p,negative(p))) for p in POINTS]
DIM = len(REPS)
def label(x,y):
    return IDS[5*(x%5)+y%5]

def box_ledger(all_densities=False):
    boxes=[]
    def visit(box):
        a,b,w,A,B,W=box
        if b>W: return
        if not all_densities and (5*(a+2*b+2*w)>6*N or 20*(A+2*B+2*W)<23*N):return
        if 200000*a+261803*b+38196*w>70000*N: return
        if 2*A+3*B+W<=N and 2*(w+max(a,b))>=N: return
        if (9*(N-w)**2-w*w)*A+(12*B+4*W)*(N-w)**2<=4*N*(N-w)**2: return
        ell=min(0,100000*a+61803*b-161804*W)
        for v,z,c,e in ((5,5,28,10),(47,53,291,101)):
            if (ell*(v*B*(N-B)+z*W*(N-W))+
                    100000*(a*(v*b*b+z*w*w)+c*b*w*w+e*b*b*w))>0:return
        widths=(A-a,B-b,W-w); axis=max(range(3),key=widths.__getitem__)
        if widths[axis]<=1:
            # L^2 = b*w^3/[(1-b)(1-w)]. Apply the frequency lemma and
            # rotate to make its real part >= cos(pi/5)*L.
            assert b*w**3*64 > 441*(N-b)*(N-w)*(2*N//5-w)**2
            q=isqrt(PREC**2*b*w**3//(N**2*(N-b)*(N-w)))
            if all_densities: assert q>PREC//10
            boxes.append((*box,q*809//1000))
            return
        left,right=list(box),list(box)
        left[axis+3]=right[axis]=(box[axis]+box[axis+3])//2
        visit(left);visit(right)
    visit((0,0,0,N,N//2,2*N//5))
    assert boxes
    return boxes


def primitive(vec,cap):
    vals=[F(x) for x in (*vec,cap)]
    den=lcm(*(x.denominator for x in vals))
    nums=[x.numerator*(den//x.denominator) for x in vals]
    div=gcd(*nums) or 1
    return tuple(v//div for v in nums)

def counts(items):
    out=[0]*DIM
    for j in items:out[j]+=1
    return tuple(out)
def linear(terms):
    terms=tuple(terms)
    return tuple(sum(c*r[i] for c,r in terms) for i in range(DIM))
UNIT=[counts([i]) for i in range(DIM)]
LAYERS=[counts(IDS[5*i:5*i+5]) for i in range(3)]
a,b,w=[linear([(F(1,5),v)]) for v in LAYERS]
TRI=sorted({tuple(sorted((label(i,j),label(k,l),label(i+k,j+l)))) for i,j in POINTS for k,l in POINTS})
COS_UP=(1000000,309017,-809016,-809016,309017)
COS_LO=(1000000,309016,-809017,-809017,309016)
def cosrow(x,y,upper):
    table=COS_UP if upper else COS_LO
    return linear([(F(table[(x*i+y*j)%5],5*PREC),UNIT[label(i,j)]) for i,j in POINTS])
FREQ=linear([(F(COS_UP[j],5*PREC),UNIT[label(2,j)]) for j in range(5)])


def hull_rows(directions,boxes):
    rows=[]
    for t in directions:
        assert len(t)==4 and all(type(v)==int for v in t) and t[3]<=0
        bound=max((PREC//N)*sum(c*box[i+(3 if c>0 else 0)] for i,c in enumerate(t[:3]))+
                  t[3]*box[6] for box in boxes)
        rows.append(primitive(linear(zip(t,(a,b,w,FREQ))),F(bound,PREC)))
    return rows

def base_rows(kind,hulls):
    assert kind in (1,2)
    out=list(hulls)
    def le(terms,cap):out.append(primitive(linear(terms),cap))
    for i in range(DIM):le([(-1,UNIT[i])],0);le([(1,UNIT[i])],1)
    for j in range(5):
        if j not in (kind,5-kind):le([(1,UNIT[label(0,j)])],0)
    le([(1,a),(2,b),(2,w)],F(6,5));le([(-1,a),(-2,b),(-2,w)],F(-23,20))
    le([(2,a),(F(261803,100000),b),(F(38196,100000),w)],F(7,10))
    le([(F(-9,8),a),(F(-3,2),b),(F(-1,2),w)],F(-1,2))
    for i,j in POINTS:
        le([(1,cosrow(1,0,False)),(-1,cosrow(i,j,True))],0)
    for tri in TRI:out.append(primitive(counts(tri),2))
    for i,j in POINTS[1:]:
        profile=[(2,2,1,0,0)[(i*x+j*y)%5] for x,y in POINTS]
        rr=[0]*DIM
        for h,(x,y) in enumerate(POINTS):
            for g,(z,v) in enumerate(POINTS):
                rr[label(x-z,y-v)]-=profile[h]*profile[g]
        out.append(primitive(rr,-100))  # cost /h^2 = sum(products with doubled weights)/200
    return list(dict.fromkeys(out))

def flags(j):
    if j==0:return [primitive(v,F(2,5)) for v in UNIT]
    u,v=REPS[j];out=[]
    for x,y in POINTS:
        line=[label(x+k*u,y+k*v) for k in range(5)]
        out.extend((primitive(counts(line),2),primitive(counts(line[:2]),1)))
    return list(dict.fromkeys(out))
FLAGS=[flags(j) for j in range(DIM)]

def local_rows(yes,no,lo,hi):
    out=[]
    for j,t in sorted(lo.items()):out.append(primitive(linear([(-1,UNIT[j])]),F(-t,5)))
    for j,t in sorted(hi.items()):out.append(primitive(UNIT[j],F(t,5)))
    for j in sorted(no):out.append(primitive(UNIT[j],0))
    for j in sorted(yes):out.extend(FLAGS[j])
    for tri in TRI:
        if set(tri)<=yes:
            cap=F(26,25) if sum(lo.get(j,0)+1 for j in tri)>6 else F(6,5)
            out.append(primitive(counts(tri),cap))
    return out

def check_leaf(rows,leaf):
    total=[0]*(DIM+1)
    for i,coeff in leaf:
        assert type(i)==int and 0<=i<len(rows) and type(coeff)==int and coeff>0
        for j,value in enumerate(rows[i]):total[j]+=coeff*value
    assert sum(min(0,t) for t in total[:-1])>total[-1],total

def verify(tree,base,yes=frozenset(),no=frozenset(),lo=None,hi=None):
    lo={} if lo is None else lo;hi={} if hi is None else hi
    if tree[0]=='f':
        check_leaf(base+local_rows(yes,no,lo,hi),tree[1])
        return 1
    j,t,left,right=tree
    assert j in range(DIM)
    if t==0:
        assert j not in yes|no
        return verify(left,base,yes|{j},no,lo,hi)+verify(right,base,yes,no|{j},lo,hi)
    assert lo.get(j,0)<t<hi.get(j,5) and 1<=t<=4
    return (verify(left,base,yes,no,lo|{j:t},hi)+verify(right,base,yes,no,lo,hi|{j:t}))

if __name__=='__main__':
    assert __debug__ and N*1000==PREC
    assert 2236067**2<5*PREC**2<2236068**2
    cert=json.loads(Path(__file__).with_name('five-all-certificate.json').read_text())
    boxes=box_ledger();hulls=hull_rows(cert['directions'],boxes)
    print('Surviving coarse cells:',len(boxes),'hull directions:',len(hulls))
    for kind,tree in enumerate(cert['trees'],1):
        print('Direction',kind,'infeasible leaves:',verify(tree,base_rows(kind,hulls)))
    assert len(cert['trees'])==2
