"""Independent block-product replay of the four simple-prime estimates."""
from fractions import Fraction
from math import prod

N = 1_000_000
D = 10**18
least = [0]*(N+1)
primes = []
for n in range(2, N+1):
    if not least[n]:
        least[n] = n
        primes.append(n)
    for p in primes:
        if p > least[n] or p*n > N:
            break
        least[p*n] = p


def verify(a, count, empty, omit_five):
    factors = {}
    scores = []
    for p in primes:
        if p < 5 or (omit_five and p == 5):
            continue
        power = 2
        # Least exponent for which the component avoids the forbidden residues.
        while (pow(p,power,3) == 2 or (empty and pow(p,power,5) == 4)):
            power += 1
        b = p**power
        factors[p] = (b+1, b)
        if p%3 != 2 and (not empty or p%5 != 4):
            scores.append((Fraction((p+1)*b, p*(b+1)),p))
    scores.sort(reverse=True)
    assert scores[count-1][0] > Fraction(N+1,N)
    for _,p in scores[:count]:
        factors[p] = (p+1,p)
    terms = list(factors.values()) + [(2**a+1,2**a),(N+1,N)]
    upper = D
    for i in range(0,len(terms),64):
        nums,dens = zip(*terms[i:i+64])
        den = prod(dens)
        upper = (upper*prod(nums)+den-1)//den
    assert upper < 2*D
    print(f'checked {count} simple primes, ratio <= {upper//D}.{upper%D:018d}')


for args in [(10,130,False,False),(130,132,False,False),(130,1394,True,False),(130,3951,True,True)]:
    verify(*args)
