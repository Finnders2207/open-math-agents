"""Check the peeling density identity and the exact repair costs."""
from fractions import Fraction as F

def main():
    q=F(1,65)
    x=1-q
    p=F(1,5)-q
    t=F(2,5)-3*x/8
    lo=(F(1,10)-q)/(F(1,5)+q)
    hi=(F(1,2)-2*p)/p
    assert (p,t,lo,hi)==(F(12,65),F(2,65),F(11,28),F(17,24))
    density=x*x-4*x*F(2,5)+5*F(2,5)**2+F(3,8)*(q-q*q/2)
    assert density==F(1,5)-q/40+13*q*q/16==F(1039,5200)
    assert F(2,5)*x<F(2,5)<x/2
    A=lo/5
    I=(1+hi)/5
    K=(2+hi)/5
    assert K>=F(1,2) and 0<lo<=hi<1
    assert (2+hi*hi)/5<=2*I
    margin=(A-q*I/p)*(p-t)-I*I*q/(4*A)
    assert margin>0
    assert K*(5*t+q)<F(7,50)-3*q/25
    print('PASS: edge threshold',density,'and strict missing-edge margin',margin)

if __name__=='__main__':
    assert __debug__
    main()
