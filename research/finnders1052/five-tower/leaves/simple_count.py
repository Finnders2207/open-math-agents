"""Exact, outward-rounded upper bounds for the abundance of simple odd primes."""
from math import isqrt

LIMIT = 1_000_000
SCALE = 10**17


def primes_through(limit):
    sieve = bytearray([1])*(limit+1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p in range(5, limit+1, 2) if sieve[p]]


def multiply_up(value, numerator, denominator):
    return (value*numerator + denominator-1)//denominator


def bound(primes, binary_min, simple_limit, no_odd_five, five_absent):
    value = multiply_up(SCALE, 2**binary_min+1, 2**binary_min)
    used = 0
    for p in primes:
        if five_absent and p == 5:
            continue
        eligible = p%3==1 and (not no_odd_five or p%5!=4)
        if eligible and used < simple_limit:
            used += 1
            denominator = p
        else:
            e = 2
            if no_odd_five and p%5 in (2,3):
                e = 3 if p%3==1 else 4
            denominator = p**e
        value = multiply_up(value, denominator+1, denominator)
    assert used == simple_limit
    # The remaining unrestricted product is <= product (1-1/m^2)^-1 = (N+1)/N.
    return multiply_up(value, LIMIT+1, LIMIT)


if __name__ == '__main__':
    primes = primes_through(LIMIT)
    cases = [('all, first bound',10,130,False,False), ('all',130,132,False,False),
             ('no odd source of five',130,1394,True,False), ('five absent',130,3951,True,True)]
    for label, binary, slots, no_odd, absent in cases:
        result = bound(primes,binary,slots,no_odd,absent)
        assert result < 2*SCALE, (label,result)
        print(f'{label}, v2 >= {binary}, simple primes <= {slots}: ratio <= {result // SCALE}.{result % SCALE:017d}')
