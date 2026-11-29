"""Arithmetic checks for the three-color sparse-half estimate."""
from fractions import Fraction as F
from itertools import combinations
checked = 0
for total in range(4,65):
    for a in range(1,total//2+1):
        for b in range(1,a+1):
            c=total-a-b
            if not 0<c<=b or 2*a>=total:
                continue
            masses=[F(i,total) for i in (a,b,c)]
            terms=[]
            for x,y in combinations(masses,2):
                m,delta=x+y,x-y
                ratio=y/(F(1,2)-x)
                assert ratio==(m-delta)/(1-m-delta)>=m/(1-m)
                terms.append(ratio)
            assert sum(terms)>=sum(1/i for i in masses)-3>=6
            checked+=1
assert F(35,11)+F(26,11)+F(26,15)==F(1201,165)
assert F(1201,165)/25==F(1201,4125)
s=F(19,20)
assert F(6,25)*s/(3-2*s)==F(57,275)
print("verified color mass triples",checked)
