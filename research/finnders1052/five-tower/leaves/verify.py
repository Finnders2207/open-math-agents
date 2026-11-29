"""Replay a divisor-sum cover from the root. Uses only the standard library."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, prod
from pathlib import Path
import json
import sys


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for d in range(2, isqrt(limit) + 1):
        if sieve[d]:
            for j in range(d*d, limit + 1, d):
                sieve[j] = 0
    return [i for i in range(2, limit+1) if sieve[i]]


def check(filename):
    cert = json.loads(Path(filename).read_text())
    slots, limit, depth = (cert[key] for key in ('slots', 'cut', 'depth'))
    binary_min = cert.get("binary_min", 125)
    five_present = cert.get("five_present", True)
    mode = cert.get("mode", "present" if five_present else "absent")
    assert mode in {"present", "absent", "unrestricted"}
    assert five_present == (mode == "present")
    assert binary_min >= 1
    assert slots >= 0 and depth >= 0 and limit >= 128
    leaves = {(i, tuple(core), count) for i, core, count in cert['leaves']}
    assert len(leaves) == len(cert['leaves'])
    max_index = max(i for i, _, _ in leaves)
    primes = primes_through(limit)
    ordered = [p for p in primes if p >= 7 and (not five_present or p != 41)]
    assert len(ordered) >= max_index+slots
    small_primes = set(primes)
    witnesses = [p for p in primes if 5 <= p <= 97]
    odd_support = [0] * (limit+2)
    for p in primes[1:]:
        for j in range(p, limit+2, p):
            odd_support[j] |= 1 << p
    # Every integer congruent to 1 mod 3 that has an even successor has form 6k+1.
    # Group the candidates by the odd prime support of their successor.
    by_support = {}
    for q in range(7, limit+1, 6):
        support = odd_support[q+1]
        if support:
            by_support.setdefault(support, []).append(q)

    def crude(p):
        return 1 + Q(2, p-1)

    @lru_cache(maxsize=200000)
    def path(p, core, steps):
        if steps == 0:
            return crude(p)
        parents = [crude(28*p-1)]
        for r in range(2*p-1, 26*p, 2*p):
            if r % 3 != 1 or (mode != "unrestricted" and (r+1) % 5 == 0) or (r+1) % (p*p) == 0 or r in core:
                continue
            if all(r == v or r % v for v in witnesses):
                parents.append(path(r, core, steps-1))
        return min(crude(p), (1 + Q(1, p)) * max(parents))

    @lru_cache(None)
    def endpoint_data(core):
        bits = sum(1 << p for p in core)
        plus = prod(1+Q(1,p-1) for p in core)
        signed = prod(Q(p,p-1) if p%3 == 1 else Q(p,p+1) for p in core)
        tail = Q(3*plus+signed-4)/3
        finite = prod(path(q, core, depth) for q in (7,31,127) if q not in core)
        for support, candidates in by_support.items():
            if support & ~bits:
                continue
            for q in candidates:
                tail -= Q(2, q+1)
                if q in small_primes and q not in core:
                    finite *= path(q, core, depth)
        assert tail >= 0
        return plus, signed, tail, finite

    maximum = Q(0)
    base = {"present": (41,), "absent": (), "unrestricted": (5,)}[mode]
    stack = [(0, base, slots)]
    while stack:
        i, core, count = stack.pop()
        if (i, core, count) not in leaves:
            assert count and i < max_index, ('missing branch', i, core, count)
            stack.append((i+1, core, count))
            stack.append((i+1, tuple(sorted(core+(ordered[i],))), count-1))
            continue
        leaves.remove((i, core, count))
        plus, signed, known_tail, finite = endpoint_data(core)
        abundance = (Q(26,25) if five_present else 1) * (1+Q(1,2**binary_min)) * Q(2048,2047)
        abundance *= prod(1+Q(1,p*p) for p in core)
        if cert.get('residues',False):
            minus = [p for p in ordered[i:] if p % 3 == 2][:count]
            positive = [p for p in ordered[i:] if p % 3 == 1][:count]
            assert len(minus) == len(positive) == count
            alternatives = [minus[:j]+positive[:count-j] for j in range(count+1)]
        else:
            alternatives = [ordered[i:i+count]]
        for possible in alternatives:
            reciprocal_sum = prod(1+Q(1,p-1) for p in possible)
            if cert.get('residues',False):
                character_sum = prod(1+Q(1,p-1) if p%3==1 else 1-Q(1,p+1) for p in possible)
                tail = known_tail + plus*(reciprocal_sum-1) + Q(signed*(character_sum-1),3)
            else:
                tail = known_tail + Q(4,3)*plus*(reciprocal_sum-1)
            assert 0 <= tail < 1
            bound = abundance * finite * prod(1+Q(1,p*p) for p in possible) / (1-tail)
            assert bound < 2, (i, core, count, float(bound))
            maximum = max(bound, maximum)
    assert not leaves, 'extraneous or overlapping branches'
    assert maximum == Q(cert['worst']), (float(maximum),float(Q(cert['worst'])),maximum-Q(cert['worst']))
    print(f'checked {len(cert["leaves"])} branches, |S| >= {slots+len(base)+int(five_present)+1}, max < {((maximum*10**9).__ceil__())/10**9:.9f}')


if __name__ == '__main__':
    check(sys.argv[1])
