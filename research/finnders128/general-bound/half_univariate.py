"""Independent symbolic reduction of the two-dimensional sparse-half bound."""
import sympy as s
q=s.Rational
z=s.symbols('z')
x=(q(2,5)+z/2)/(1+z)
k=x*(1-x)
L=q(2,25)/k
d=q(2,3)-2*L
H=1/(5*x)-q(1,4)
U=(d/2+6*d*d)/(q(2,3)-4*d-q(2,25))
cross=(q(1,3)-L)/(q(1,3)+L-q(1,25))
def bound(t,v):
    return k*((1-t)/16+H*((1-t)/4-v/2)+t/(32*H))
for t,v in [(cross,(1-cross)/3),(U,L+(L-q(1,25))*U)]:
    gap=s.factor(q(1,50)-bound(t,v))
    p,b=map(s.Poly,s.fraction(gap))
    assert p.eval(0)==0 and all(c>0 for c in p.all_coeffs()[:-1])
    assert all(c>0 for c in b.all_coeffs()) and p.degree()==b.degree()
    print('numerator',p.all_coeffs())
    print('denominator',b.all_coeffs())
