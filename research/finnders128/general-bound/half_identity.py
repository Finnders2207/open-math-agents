"""Check the printed rational-function identities by polynomial arithmetic over Q."""
from fractions import Fraction as Q
from itertools import zip_longest

def add(a,b):
    return tuple(x+y for x,y in zip_longest(a,b,fillvalue=0))

def mul(a,b):
    result=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            result[i+j]+=x*y
    return tuple(result)

class Ratio:
    def __init__(self,num,den=(1,)):
        self.num=num
        self.den=den

    @staticmethod
    def of(value):
        return value if isinstance(value,Ratio) else Ratio((Q(value),))

    def __add__(self,other):
        v=self.of(other)
        return Ratio(add(mul(self.num,v.den),mul(v.num,self.den)),mul(self.den,v.den))
    __radd__=__add__

    def __neg__(self):
        return Ratio(tuple(-x for x in self.num),self.den)

    def __sub__(self,other):
        return self + (-self.of(other))

    def __rsub__(self,other):
        return -self + other

    def __mul__(self,other):
        v=self.of(other)
        return Ratio(mul(self.num,v.num),mul(self.den,v.den))
    __rmul__=__mul__

    def __truediv__(self,other):
        v=self.of(other)
        assert any(v.num)
        return Ratio(mul(self.num,v.den),mul(self.den,v.num))

    def __rtruediv__(self,other):
        return self.of(other)/self

z=Ratio((0,1))
x=(Q(2,5)+z/2)/(1+z)
k=x*(1-x)
L=Q(2,25)/k
d=Q(2,3)-2*L
H=1/(5*x)-Q(1,4)
U=(d/2+6*d*d)/(Q(2,3)-4*d-Q(2,25))
c=(Q(1,3)-L)/(Q(1,3)+L-Q(1,25))
cases=[
    (c,(1-c)/3,
     [725,2450,3392,2384,704,0],
     [1380000,7360000,15613600,16472000,8643200,1804800]),
    (U,L+(L-Q(1,25))*U,
     [8975,50700,169812,391280,548288,424320,161792,22528,0],
     [45000000,366000000,1305000000,2664800000,3408288000,2795110400,1434624000,421068800,54067200])]
for t,v,p,b in cases:
    gap=Q(1,50)-k*((1-t)/16+H*((1-t)/4-v/2)+t/(32*H))
    assert len(p)==len(b) and p[-1]==0 and min(p[:-1])>0 and min(b)>0
    difference=gap-Ratio(tuple(reversed(p)),tuple(reversed(b)))
    assert not any(difference.num)
print("Both positive-polynomial identities checked over the rationals.")
