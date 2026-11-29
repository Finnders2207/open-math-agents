"""Rational interval checks for mixing a hyperplane with a cut from three random roots."""
from fractions import Fraction as F
from itertools import product

A = F(7,10)
C = F(227,1000)
B = F(7,44)*F(27,8)*F(183,817)
T = F(1,50)
START = F(183,1000)
END = F(367,2000)

def f(x):
    return -3*x+9*x**2-7*x**3

def check():
    for i,j in product(range(6), repeat=2):
        x,y = F(i,10),F(j,10)
        weights = (1-x-y,x,y)
        actual = sum(weights[a]*weights[b]*weights[c] for a,b,c in product(range(3),repeat=3)
                     if (1 in (a,b,c)) == (2 in (a,b,c)))
        assert actual == 1-(1-x)**3-(1-y)**3+2*(1-x-y)**3
        assert actual <= 1+f(x)+f(y)
    # Exact Taylor remainder for d <= C increases in both d and r here.
    assert 9-14*C-14*END > 0 and 18-14*C-42*END > 0
    assert -3+9*(C+2*END)-7*(C*C+2*C*END+3*END**2) <= A
    # On the capped branch the residual is a convex quadratic in d.
    for i in range(2000):
        l = START+(END-START)*i/2000
        u = START+(END-START)*(i+1)/2000
        flo = -3*u+9*l*l-7*u**3
        gp_lo,gp_hi = -6*u+27*l*l-28*u**3,-6*l+27*u*u-28*l**3
        assert flo>=f(C)
        assert 4*A*l*(flo-f(C)) >= max(abs(gp_lo-f(C)),abs(gp_hi-f(C)))**2
        q = l/(1-l)
        hyp = u/4 - l*F(7,44)*(q+q**3/6+3*q**5/40)
        three = u/2-3*l*l+9*u**3-7*l**4
        target = 2*T-(u-8*T)**2/(32*T)
        assert A*hyp+B*three <= (A+B)*target
    # For the original three-root cut the global second derivative is < 3.
    assert -6+F(54**2,4*84)<3
    for i in range(3800):
        l = START+F(i,1000000)
        u = l+F(1,1000000)
        three = u/2-3*l*l+9*u**3-7*l**4
        target = 2*T-(u-8*T)**2/(32*T)
        assert three <= target
        if u<=F(185,1000):
            assert three+F(3,2)*F(1,4000) <= target
    print("rational checks passed for 0.1835, 0.185 at variance <= 1/4000, and 0.1868 at variance zero")

if __name__ == '__main__':
    assert __debug__
    check()
