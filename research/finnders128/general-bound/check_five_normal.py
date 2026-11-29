"""Verify the unrestricted scalar box cover needed for the nonabelian extension."""
from fractions import Fraction as F
from check_five_all import box_ledger, N

if __name__ == '__main__':
    assert __debug__
    boxes = box_ledger(all_densities=True)
    highest = max(F(A+2*B+2*W,5*N) for a,b,w,A,B,W,f in boxes)
    assert highest < F(6,25)
    print('All-density cells:', len(boxes), 'largest degree bound:', highest)
