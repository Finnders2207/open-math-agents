"""Rational walk-count checks; stdin is the ten-vertex triangle-free graph6 census."""
from fractions import Fraction as Q
import sys
from check_independence_endpoint import decode_graph6


def audit(rows):
    n = len(rows)
    ds = [x.bit_count() for x in rows]
    ordered = sum(ds)
    if not ordered:
        return
    rho = Q(ordered,n*n)
    mean_square = Q(sum(d*d for d in ds),n**3)
    cycle = Q(sum((a&b).bit_count()**2 for a in rows for b in rows),n**4)
    path = Q(sum(ds[i]*ds[j] for i,row in enumerate(rows)
                 for j in range(n) if row >> j & 1),n**4)
    tau = (path-cycle)/rho
    c = mean_square/(1-rho)
    variance = cycle-c*mean_square
    cap = min(1,Q(max(ds),n)**2/rho)
    assert 0 <= tau <= rho and variance >= 0
    # Check (1) exactly, squaring the remaining nonnegative radical if needed.
    first = rho*(1-rho) if min(ds) == max(ds) else rho
    gap = c*c*tau*tau-cap*variance*(tau+first)
    assert gap <= 0 or gap*gap <= 4*(cap*variance)**2*tau*first
    assert path >= rho**3
    assert cycle >= rho**4/(1-rho)+rho**7*(1-2*rho)**2/(16*(1-rho)**4)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    count = 0
    for line in sys.stdin:
        audit(decode_graph6(line.strip()))
        count += 1
    assert count
    print('Verified the walk identities and both inequalities on', count, 'graphs.')
