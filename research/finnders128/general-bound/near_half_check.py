from fractions import Fraction as F
x=F(39,100);X=F(2,5);p=F(41,200)
values=[]
for i in range(490,500):
    u,v=F(i,1000),F(i+1,1000)
    energy=p*(u**4+(3*u-1-u*u)**2)
    assert 3*u-1-u*u>0
    cap=X*(1-X)*v/4+F(2,47)*(1-(u/(1-u))**2)/4
    values.append(cap-x*(1-x)*energy/(2*(1-u)**2))
assert max(values)<F(19919,1000000)<F(1,50)
assert x*(1-x)/12+F(5,4)*F(14,100000)==F(1,50)
print('ten intervals verified; upper bound',max(values),float(max(values)))
u,v=F(491,1000),F(492,1000)
x,X=F(393,1000),F(396,1000)
p,e=F(207,1000),F(8,10000)
lam=1/(2*(1-u+2*e))
D=u*u-(2*v+1)*e
E=3*u-1-u*u-(4+2*v)*e-e*e
assert D>0 and E>0
cost=X*(1-X)*v/4+F(2,47)*(F(1,4)-lam*lam*D)-2*x*(1-x)*lam*lam*p*(D*D+E*E)
assert cost<F(1,50)
print('nonconstant crossings verified',cost,float(cost))
