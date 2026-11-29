"""Exact lower bounds on the cut curve using the best partition size per interval."""
from functools import lru_cache
from fractions import Fraction as F

GRID=2048


@lru_cache(None)
def gain_grid():
    cells=[]
    for i in range(GRID):
        l,u=F(i,2*GRID),F(i+1,2*GRID)
        r=F(1,2)+u
        gain=F(0)
        for k in range(6,31):
            g=(F(4,25)-(1-F(k-1,k*k))/k)/(k-1)
            if g<=0:continue
            mid=(l+u)/2
            idx=round(k*mid/(F(1,2)+mid))
            error=max(abs((k-idx)*h-F(idx,2)) for h in (l,u))
            loss=min(r*r/(4*k), r*error/k)
            gain=max(gain,2*g*(1+2*l)**2*(l/2-loss))
        cells.append((l,u,gain))
    return cells


@lru_cache(None)
def cut_line(hi,anchor):
    slope=(F(8,25)-(hi-F(4,25))/anchor) if anchor else F(0)
    curvature=F(8,25)-slope
    assert curvature>=0 and hi>=F(4,25)
    value=min(F(2,25)-2*(hi-F(4,25))*u + curvature*l*l+gain
              for l,u,gain in gain_grid())
    return value,slope
