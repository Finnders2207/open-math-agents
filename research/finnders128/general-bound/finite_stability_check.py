from fractions import Fraction as F
eps=F(1,10**12);k=2**18;gamma=F(1,1024);err=F(1,10**6)
M=F(361,1000);collision=F(319998,10**6);product=F(8,100)
cap=F(360001,10**6)
assert 2*k*eps+F(1,2**127)<err and k==2048*128
assert F(9,25)+2*eps+20*eps**2+72*eps<cap
assert 2*(F(4,25)-err)==collision
assert (1-gamma)**2*(M-err/M)>cap
stack=[(F(0),M)];count=0
while stack:
    l,r=stack.pop()
    t=r if l==0 else min(r,product/l)
    rem=1-M-r
    n=rem//t
    bound=M*M+r*r+n*t*t+(rem-n*t)**2
    if bound<=collision:count+=1;continue
    assert r-l>F(1,2**30)
    m=(l+r)/2;stack.extend([(l,m),(m,r)])
assert product/M>F(1,5)
lower=(1-gamma)**2*(collision-err)+2*product*(8*(F(4,25)-30*eps)-1)
assert lower>cap
print('type intervals',count,'lower correlation',float(lower),'upper',float(cap))
