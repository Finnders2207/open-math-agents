"""Independent check of the complementary-profile proof, using exact fractions."""
from pathlib import Path
from fractions import Fraction as F
import json
from check import replay
assert __debug__
I=F(2,47)
R=F(3197,10000)
T=F(4999,200000)
root=Path(__file__).resolve().parent
data=json.loads((root/'covariance-4999-200000.json').read_bytes())
print('small c',replay(I,T,data[0],prefix_only=True))
counts=[0,0]
assert 8*T >= 4*7*33/F(40*(160-35))

def rectangle(l,r,j,J):
    u,v=1-r,1-l
    blo,bhi=1/(2*r),1/(2*l)
    M=2*r-1
    base=I*l-j+v*R/2
    gap=base+v*v*J-T
    if gap<=0:return
    dmin=8*l*l*j
    dmax=8*r*r*J
    surplus=4*r*r*((2*r-1)*J-T)/u
    if surplus<=0:return
    assert dmin>v
    psi0=max(0,(T-I+j-v*v*J)/(bhi*bhi*v))
    k0=min(F(1),l/M)
    if M>psi0:k0=min(k0,u/(M-psi0))
    assert 0<k0<=1 and k0*(M-psi0)<=u and k0*M<=l
    # Upper bound on the degree variance, obtained by clearing the
    # positive denominator of the neighborhood-failure inequality.
    factor=4*l*l*(dmin-v)-dmax*v*l-surplus
    assert factor>0
    var=dmax*surplus*4*l*l*(dmin-v)/factor
    # The beta>T hypothesis bounds the extrinsic degree variance for positive covariance.
    ext=2*gap/(blo**2*k0*(2-k0))
    repair=max(F(0),min(M,(R/2-j)/(blo**2*l)))
    additive=(v+repair)*v*v*var/(4*dmin**2*(dmin-v))
    slack=(T-base)/bhi**2-additive
    assert slack>=0 and slack**2*dmin**2>=v*v*var*ext

def cover(node,l,r):
    if isinstance(node,list):
        assert len(node)==2
        m=(l+r)/2;cover(node[0],l,m);cover(node[1],m,r)
        return
    x=1-1/(2*l)
    assert x>=F(3,8)
    J=min(I,I+x*(1-2*x)/4-T)
    j=T/(2*r-1)
    counts[0]+=1
    if node==0:assert j>=J;return
    assert type(node) is int and node>0 and j<J
    for i in range(node):
        rectangle(l,r,j+(J-j)*i/node,j+(J-j)*(i+1)/node)
    counts[1]+=node
cover(data[1],F(33,40),F(1))
print('large c size intervals, verified rectangles',counts,'universal bound',T)
