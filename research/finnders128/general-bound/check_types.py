"""Check the finite sign-type identities in the one-regular-side proof."""
from itertools import product
from fractions import Fraction as Q
v=[r for r in product((-1,1),repeat=3) if r[0]*r[1]*r[2]==1]
for parity in (1,-1):
    t=[tuple(parity*s for s in r) for r in v]
    for i in range(3):
        assert sum(r[i] for r in t)==0
        for j in range(3):assert sum(r[i]*r[j] for r in t)==4*(i==j)
    index={}
    for i,r in enumerate(t):
        for j,s in enumerate(t):
            if i!=j:index[i,j]=[k for k in range(3) if -r[k]!=s[k]]
    assert all(len(a)==1 for a in index.values())
    for i in range(4):
        assert sorted(index[i,j][0] for j in range(4) if i!=j)==list(range(3))
        assert sorted(index[j,i][0] for j in range(4) if i!=j)==list(range(3))
x=Q(2,5)
assert (1-x)*(x/24+Q(1,60))==Q(1,50)
assert Q(1,40)-x/12<0
print('tetrahedron, all sign orientations and sharp endpoint checked')

for vector,expect in [([36,30,30,4],3112),([36,36,24,4],3184)]:
    assert sum(vector)==100 and sum(t*t for t in vector)==expect<3200
assert Q(8,25)+2*Q(3,10)*Q(6,25)*Q(7,25)==Q(1126,3125)>Q(9,25)
assert (1-Q(9,25))/32==Q(1,50)
print('balanced-cut correlation gap checked')
