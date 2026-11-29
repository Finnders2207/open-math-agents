"""Replay the two density intervals using the edge-reweighting threshold."""
from fractions import Fraction as F
from pathlib import Path
from check_maxcut import verify

root=Path(__file__).resolve().parent
target=F(1243,50000)
lam=F(29,1000)
r=F(3197,10000)
split=(r-lam**2/2)/(1-lam**2)
budget=F(1,25)/(1-lam)**2
assert 0<split<r and F(1,25)<budget<F(2,47)
for i,(cut,limit) in enumerate(((F(2,47),split),(budget,r))):
    verify(root/f'density-1243-50000-{i}.json',target,cut,limit)
