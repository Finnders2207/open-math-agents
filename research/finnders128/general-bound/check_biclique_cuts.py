"""Check the exact roundings, the eight-vertex map, and small parity tables."""
from fractions import Fraction as F
from itertools import product

assert __debug__
root2_lo,root3_lo = F(1414,1000),F(1732,1000)
assert root2_lo**2 < 2 and root3_lo**2 < 3
assert ((1 + 2/root3_lo)/root2_lo - 1)*(F(1,2)-F(462,1000)) < F(1,50)
assert F(3,160) + F(1,800) == F(1,50)
s = 9 - 256*(F(1,50)-F(379,100000)/4)
assert s > 0 and s**2 < 17

a,b = (0,1,5,4),(3,6,2,7)
for i,j,k in product(range(2), repeat=3):
    for left,right in ((a[2*i+j],a[2*(1-i)+k]), (b[2*i+j],b[2*k+1-j]),
                       (a[2*i+j],b[2*i+j])):
        assert (left-right) % 8 in (3,4,5)

tables = 0
for m,n in product(range(1,8),repeat=2):
    for x0,x1 in product(range(m+1),repeat=2):
        for y0,y1 in product(range(n+1),repeat=2):
            even = x0*y0 + x1*y1
            odd = (m-x0)*(n-y1) + (m-x1)*(n-y0)
            deficit = 2*m*n - even - odd
            assert deficit >= 0 and 3*min(even,odd)**2 <= deficit**2
            tables += 1
print(tables, 'two-component tables checked, cyclic map and constants verified')
