from fractions import Fraction as F
from itertools import combinations, product

for r in (F(1,5),F(3,10),F(7,20)):
    q=r/(1-r)
    frequencies={}
    for z in product(range(3),repeat=3):
        x=sum((i==1)<<j for j,i in enumerate(z))
        y=sum((i==2)<<j for j,i in enumerate(z))
        frequencies[x,y]=r**(x.bit_count()+y.bit_count())*(1-2*r)**z.count(0)
    for mask in range(256):
        m=sum(w for (x,y),w in frequencies.items() if mask>>x&1)
        both=sum(w for (x,y),w in frequencies.items() if (mask>>x)&(mask>>y)&1)
        assert both >= (1+q)*m*m-q*m
pairs=[set(z) for z in combinations(range(1,6),2)]
assert all(sum(u.isdisjoint(v) for v in pairs)==3 for u in pairs)
half=[u for u in pairs if 1 in u or u=={2,3}]
assert len(half)==5 and sum(u.isdisjoint(v) for u,v in combinations(half,2))==2
r=F(3,10)
assert r*(1-2*r)/(8*(1-r))==F(3,140)>F(1,50)
print("verified 768 Boolean rule/density combinations and the Petersen half")
