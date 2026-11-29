"""Rational replay of the two-root-family proof; Python standard library only."""
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
import json
assert __debug__
root=Path(__file__).resolve().parent

def split(node,l,r,leaf):
    if type(node) is list:
        assert len(node)==2
        m=(l+r)/2
        split(node[0],l,m,leaf);split(node[1],m,r,leaf)
    else:leaf(node,l,r)

def upper_j(c):
    if c<F(3,4):return I
    x=1-1/(2*c)
    return min(I,I-T+x*(1-2*x)/4+max(F(0),3-8*x)**2/32)
def slopes(node,l,r,cap,cutoff=None):
    hi=4*r*r*upper_j(l)
    if cap:hi=min(hi,cutoff(1-l)/2 if cutoff else 2*l*(1-l)/(5*l-1))
    counts['size neighborhoods']+=1
    if node==0:assert hi<=4*T;return
    assert set(node)=={'mu'} and r<1 and hi>4*T
    def sub(lam,u,v):
        assert type(lam) is str
        lam=F(lam);assert lam<=0
        for m in (u,v):
            assert m>=4*l*l*T
            assert (8*T-lam)**2<=4*(1+4*T)*(4*T-m-2*lam*m)
            assert (m-4*l*l*T-lam*(1-r))**2<=-8*lam*m*(1-r)**2
        counts['slopes']+=1
    split(node['mu'],4*T,hi,sub)

def rect(l,r,j,J):
    v,u=1-l,1-r
    Y,y=1/(2*l),1/(2*r)
    L=(2*l-1)*Y**2;H=(2*r-1)*y**2
    B0=l*I-j+v*R/2
    if B0+v*v*J<=T:return
    ds=4*r*r*((2*r-1)*J-T)/u
    if ds<=0:return
    P=8*r*r*J;p=8*l*l*j
    assert p>v
    factor=4*l*l*(p-v)-P*v*l-ds
    assert factor>0
    variance=P*ds*4*l*l*(p-v)/factor
    d0=((min(2*r-1,(R/2-j)/(y*y))+v*P/2)/l)*v*v/(4*p*p*(p-v))
    slack=T-B0-Y*Y*d0*variance
    lam=u/(2*r-1)
    assert 0<lam<=1 and lam*(2*r-1)<=u
    if slack>=0 and (slack*p)**2*y*y*lam*(1-lam/2)>=(v*Y*Y)**2*variance*(B0+v*v*J-T):return
    zm=(slack*p/(v*Y*Y*(2*r-1)) if slack>=0 else slack*P/(u*y*y*(2*l-1)))
    s0=(R/2-I)/H;s1=(R/2-I)/L
    assert 0<s0<=s1<1
    assert u*L*(1-s1)>=B0-T+2*v*v*J
    rhs=(p*s0/2+zm)/(1-s0)
    assert (B0+v*v*J-T)<=rhs*u*u*y*y
    margin=min(rhs,p/2)-P*v/(2*l)
    assert margin>=0 and l*margin**2>=variance*v

def large(node,l,r):
    j=T/(2*r-1);J=upper_j(l)
    counts['large size']+=1
    if node==0:assert j>=J;return
    assert 1<=node<=256 and j<J and r<1
    for i in range(node):
        rect(l,r,j+(J-j)*i/node,j+(J-j)*(i+1)/node)
    counts['rectangles']+=node

def verify(path,target,cut_budget,density_limit):
    global T,I,R,counts
    T,I,R=target,cut_budget,density_limit
    counts=Counter()
    data=json.loads(path.read_bytes())
    assert len(data)==4
    split(data[0],F(1,2),F(3,4),lambda n,l,r:slopes(n,l,r,False))
    split(data[1],F(3,4),F(4,5),lambda n,l,r:slopes(n,l,r,False))
    split(data[2],F(4,5),F(1),lambda n,l,r:slopes(n,l,r,True))
    split(data[3],F(4,5),F(1),large)
    print('all-graph bound',T,dict(counts))

if __name__=='__main__':
    verify(root/'maxcut-4973.json',F(4973,200000),F(2,47),F(3197,10000))
