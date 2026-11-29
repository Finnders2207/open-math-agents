"""Exact cyclic arc bounds for rational least characters."""

from fractions import Fraction as F
from functools import lru_cache
from math import gcd


@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1, n + 1) if n % d == 0)


@lru_cache(None)
def phi(n):
    return sum(gcd(i, n) == 1 for i in range(n))


@lru_cache(None)
def mu(n):
    if n == 1:
        return 1
    return -sum(mu(d) for d in divisors(n) if d < n)


def verify(m, signless_limit=F(7, 50), target=F(89, 4500)):
    # Compute autocorrelations from the actual profile, including a half-weight
    # vertex when m is odd. Group the shifts by their additive orders.
    h = m // 2
    signs = [-1]*h + [0]*(m % 2) + [1]*h
    assert len(signs) == m and sum(signs) == 0
    orders = divisors(m)
    alpha = dict.fromkeys(orders, F(0))
    for k in range(m):
        corr = F(sum(a * signs[(i + k) % m] for i, a in enumerate(signs)), m)
        triangle = 1 - F(4 * min(k, m-k), m)
        if k == 0 and m % 2:
            triangle -= F(1, m)
        assert corr == triangle
        alpha[m // gcd(k, m)] += corr

    for t in orders:
        inversion = sum(F(mu(t//d), d) for d in divisors(t) if d % 2)
        if t == 1 and m % 2:
            inversion -= F(1, m)
        assert alpha[t] == inversion

    # Choose a nonnegative multiple of the signless bound. The remaining
    # linear expression is bounded using the individual density intervals.
    coeff = {t: phi(t) + alpha[t] for t in orders}
    signless = {t: phi(t) + mu(t) for t in orders}
    multipliers = {F(0), F(1)}
    multipliers.update(coeff[t]/signless[t] for t in orders if signless[t])
    best = None
    for v in multipliers:
        if v < 0:
            continue
        residual = sum(max(0, coeff[t] - v*signless[t]) *
                       (F(1, 2) if t == 3 else 1) for t in orders)
        bound = (v*signless_limit + residual/m)/8
        best = bound if best is None else min(bound, best)
    assert best <= target, (m, best)
    return best


if __name__ == '__main__':
    assert __debug__
    checked = []
    # At five or more distinct primes, m / 2^r >= 2310/32 > 64.
    # At at most four, the largest exceptional order is below 64*16.
    for m in range(2, 64*16):
        primes = [p for p in divisors(m) if p > 1 and phi(p) == p-1]
        if m not in (3, 6) and m < 64 * 2**len(primes):
            checked.append((verify(m), m))
    print('Finite character orders:', len(checked), 'largest tested:', max(m for _, m in checked))
    print('Largest bound and its order:', *max(checked))
    near = [(verify(m, F(17, 120), F(1, 50)), m) for _, m in checked]
    print('Largest near-rational bound and its order:', *max(near))
