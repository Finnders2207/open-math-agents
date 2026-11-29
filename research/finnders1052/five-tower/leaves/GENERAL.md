# Repeated primes in a unitary perfect number coprime to three

Let $S$ be the set of odd primes $p$ for which $p^2\mid n$. The estimates below apply to every unitary perfect number $n$ coprime to 3. No restriction on the size of $n$ is needed. This is a special case of the finiteness question for unitary perfect numbers, treated by Subbarao and Warren in [Unitary perfect numbers](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf).

## Lower bound on the exponent of two

Write $a=v_2(n)$. A unitary perfect number is even. Indeed, if $n$ were odd, the identity $2n=\prod_{p\mid n}(1+p^{v_p(n)})$ would allow at most one prime factor, each odd component contributing a factor of 2. A single prime power has unitary divisor sum $1+n<2n$ for $n>1$, and $n=1$ also fails the identity. If $a$ is odd then $3\mid 2^a+1$, impossible. Thus $a$ is positive and even. Every odd prime congruent to 2 modulo 3 has even exponent for the same reason. Taking the exponent of two in the identity gives at most $a+1$ odd prime divisors.

In fact $a\ge10$. Each odd prime's ratio $1+p^{-v_p(n)}$ is at most $8/7$, since 3 is absent, 5 has even exponent if present, and all larger primes are at least 7. For $a=2$ the total ratio is at most $(5/4)(8/7)^3=640/343<2$. If $4\le a\le8$, there are at most nine odd primes. Allow factors $8/7$ and $14/13$ for 7 and 13. Every other factor is at most $20/19$, since 5, 11, and 17 have even exponent and every remaining prime is at least 19. The total is at most $(17/16)(8/7)(14/13)(20/19)^7<1.873$. These bounds also hold when one of the exceptional primes is missing, since its allowance is larger than $20/19$. Both cases contradict the required ratio 2.

## Extending the path estimate

Use the paths, endpoint weights, and rational tail bounds from [the proof of the nineteen-prime bound](README.md). Three choices of the endpoint prime set suffice.

* **5 absent.** All odd prime components are coprime to 5 by the divisor-sum identity. The endpoint support is $T=S$, the initial known set is empty, and the list of possible repeated primes begins at 7 and includes 41. There is no factor $26/25$ for 5. Exclude incoming vertices $r$ for which $5\mid r+1$.
* **5 present, supplied only by the binary component.** Its exponent is even, so $25\mid n$. The argument modulo 25 forces 41 to repeat. Take $T=S\setminus\{5\}$, start at $U=\{41\}$, include the $26/25$ allowance, and exclude incoming vertices with $5\mid r+1$. The lower bound $a\ge10$ replaces the earlier $a\ge125$.
* **5 present, with any source allowed.** Here $T=S$, $U=\{5\}$ initially, and 41 is eligible for inclusion. Allow incoming vertices with $5\mid r+1$ and allow every power of 5 in the odd part of a terminal successor. Account for 5 once, inside the product over $U$. Testing possible incoming vertices for compositeness still discards proper multiples of 5.

The initial primes and the slots specify exactly how many repeated primes a certificate excludes. In each case the powers-of-two contribution is at most $1+2^{-10}$.

## A tighter bound for the unknown primes

Let $U$ be the known repeated primes used at a given node. Partition the unknown primes by their residues 1 and 2 modulo 3. If there are $k$ slots, consider every allocation of those slots between the two residues. For each allocation let $V$ contain the smallest eligible primes beyond the frontier in their respective residues. If there are fewer than $k$ actual unknowns, pad the actual set to $k$ with arbitrary larger distinct primes. Enlarging the set only increases the positive loss sum and repeated-prime product.

For a fixed allocation the loss of all pairs whose odd part uses at least one unknown prime is at most

$$
 G(U)[G(V)-1]+\tfrac13H(U)[H(V)-1].
$$

To see why minima of the two residue classes give an upper bound, return to the positive sum over exponent vectors. Each pairing of an actual unknown prime with a smaller prime of the same residue preserves the coefficient $1+\chi(u)/3$ and only increases the reciprocal of $u$. This argument also covers products involving the known primes. The displayed value follows by subtracting the geometric sum over $U$ from the sum over $U\cup V$. The same comparison bounds the product of the unknown repeated-prime factors. Check the rational abundance bound for **every** allocation at each terminal node. The separate verifier reads the certificate, replays its entire covering tree, and checks all of these inequalities.

## Certified conclusions

**Every unitary perfect number coprime to 3 has at least thirteen distinct repeated odd primes. If no odd component supplies 5, it has at least nineteen.** The latter includes every candidate coprime to 15. These are lower bounds on primes whose squares divide the number, allowing arbitrarily many additional primes of exponent one.

| Branch | Maximum number of repeated odd primes excluded | Terminal nodes | Largest rational bound, rounded upwards |
| --- | ---: | ---: | ---: |
| 5 absent | 18 | 975 | 1.999753262 |
| 5 present, no odd source of 5 | 18 | 774 | 1.999951762 |
| 5 present, arbitrary source | 12 | 3,331 | 1.999965540 |

The bounds in the last column must be compared to 2. They are exact rational inequalities in the checker. The proof concerns hypothetical unitary perfect numbers coprime to 3. It establishes neither existence nor finiteness.

Replay the three certificates from this directory with Python 3.11 or newer.

```sh
python3 verify.py cover-18-8192-d4-a10-no5-res.json
python3 verify.py cover-16-8192-d4-a10-res.json
python3 verify.py cover-11-8192-d4-a10-any-res.json
```

To regenerate them, use `search.py` with the arguments `18 8192 4 10 absent residues`, `16 8192 4 10 present residues`, and `11 8192 4 10 unrestricted residues`, respectively. The independent verifier also accepts the initial certificate produced under the stronger lower bound on the binary exponent. These bounds use the path argument and exact finite verification. The independent tower and source-count theorems in `../FiveTower.lean` have Lean kernel proofs.
