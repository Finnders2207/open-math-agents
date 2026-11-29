"""Exact certificate for choosing the independent set from the opposite cut side."""
from fractions import Fraction as Q
from pathlib import Path
import json
from neighborhood import witness,completion
from variance import I,R

T=Q(2487,100000)
root=Path(__file__).resolve().parent
def cutoff(a):return a+a*a/(4-5*a)
def small(l,r,capped):
    j=I if l<Q(3,4) else min(I,I+completion(1-1/(2*l))-T)
    u,v=4*T,4*r*r*j
    if capped:v=min(v,cutoff(1-l)/2)
    if v<=u:return 0
    def sub(u,v,dep):
        lam=witness(l,r,u,v,T)
        if lam is not None:return lam
        if dep==0:return None
        m=(u+v)/2;a=sub(u,m,dep-1)
        if a is None:return None
        b=sub(m,v,dep-1)
        return None if b is None else [a,b]
    value=sub(u,v,4)
    if value is not None:return {'mu':value}
    assert r-l>Q(1,2**32),(float(l),float(v))
    m=(l+r)/2;return [small(l,m,capped),small(m,r,capped)]

def short_fit(bound,mu,a,c,V):
    margin=bound-mu*a/c
    return margin>=0 and margin*margin>=V*a/c

def good(l,r,j,J):
    a=1-l;aa=1-r
    if aa<=0:return False
    b=1/(2*l);bb=1/(2*r)
    M,m=2*r-1,2*l-1
    LL=bb**2*M;L=b*b*m
    lo=(R/2-I)/LL;hi=(R/2-I)/L
    C=l*I-j+a*R/2
    if C+a*a*J<=T:return True
    p=8*l*l*j;P=8*r*r*J
    delta=4*r*r*((2*r-1)*J-T)/aa
    if delta<=0:return True
    if p<=a or hi>=1:return False
    den=1-P*a/(4*l*(p-a))-delta/(4*l*l*(p-a))
    if den<=0:return False
    V=P*delta/den
    D=(min(M,(R/2-j)/(bb*bb*l))+a)*a*a/(4*p*p*(p-a))
    e=T-C-b*b*D*V
    ZM=min(e*u/(v*y*y*m0) for u in (p,P) for v in (aa,a) for y in (bb,b) for m0 in (m,M))
    h=(C+a*a*J-T)/(aa*aa*bb*bb)
    required=(p*lo/2+ZM)/(1-lo)
    if aa*L*(1-hi) < C-T+2*a*a*J:return False
    return h<=required and short_fit(min(required,p/2),P/2,a,l,V)

def cover(l,r):
    j=T/(2*r-1);J=min(I,I+completion(1-1/(2*l))-T)
    if j>=J:return 0
    for count in (1,2,4,8,16,32):
        if all(good(l,r,j+(J-j)*i/count,j+(J-j)*(i+1)/count) for i in range(count)):
            return count
    if r-l<Q(1,2**28):raise ValueError(float(l))
    m=(l+r)/2;return [cover(l,m),cover(m,r)]

if __name__=='__main__':
    family=[small(Q(1,2),Q(3,4),False),small(Q(3,4),Q(4,5),False),small(Q(4,5),Q(1),True),
            cover(Q(4,5),Q(1))]
    p=root/'root-2487.json';p.write_text(json.dumps(family,separators=(',',':'))+'\n')
    print('certified',T,'bytes',p.stat().st_size)
