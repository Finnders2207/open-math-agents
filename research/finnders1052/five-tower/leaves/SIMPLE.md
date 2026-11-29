# How many odd primes must divide exactly once?

Suppose $n$ is a unitary perfect number with $3\nmid n$. An odd prime is simple if its exponent in $n$ is one. Let $s$ count these primes. Then the following bounds hold.

| Hypotheses on $n$ | Lower bound on $s$ |
| --- | ---: |
| Coprime to 3 | **133** |
| Coprime to 3, and $5\nmid1+p^{v_p(n)}$ for every odd $p\mid n$ | **1,395** |
| Coprime to 15 | **3,952** |

These bounds add to those for [repeated odd primes](GENERAL.md), since the two sets are disjoint. For example, a unitary perfect number coprime to 15 would have at least 3,952 simple and 19 repeated odd primes. Evenness gives at least 3,972 distinct prime divisors including 2. Neither argument imposes a search cutoff on the possible prime divisors of $n$.

## Proof

Write $a=v_2(n)$. The exponent budget gives $a+1\ge s$, and the elementary small-exponent argument gives $a\ge10$. Every simple odd prime is 1 modulo 3. When odd components are coprime to 5, a simple prime also differs from 4 modulo 5. When $5\nmid n$, every component is coprime to 5 by unitary perfection.

First allow every eligible odd prime $p\ge5$ its greatest possible repeated-prime factor $w_p=1+p^{-e_p}$. This includes primes absent from $n$ and therefore overestimates the product. Take $e_p=2$ throughout in the first row. In the other two rows, if $p$ is 2 or 3 modulo 5 then exponent 2 is forbidden because $p^2+1$ is divisible by 5. Set $e_p=3$ for such $p$ if it is 1 modulo 3, and $e_p=4$ if it is 2 modulo 3, since its exponent must also be even. For every other allowed prime take $e_p=2$. Omit 5 altogether in the final row.

For a simple prime replace $w_p$ by $1+1/p$. Its multiplier is $g_p=(1+1/p)/w_p$. Among all choices of at most $s$ simple primes, taking the smallest $s$ eligible primes maximizes the product. To verify the ordering, for $p\ge5$ we have

$$
 g_p-1\ge\frac{p-1}{p^2+1}>\frac1{p+2}.
$$

For any larger odd prime $r$, $g_r-1<1/r\le1/(p+2)$. Every multiplier is greater than 1. The comparison also bounds configurations whose simple primes exceed the numerical cutoff below.

It remains to evaluate a single product for each row. Use $N=10^6$ and take the first $s$ eligible primes at exponent one and all other allowed primes up to $N$ at $e_p$. The omitted infinite Euler product is bounded by

$$
 \prod_{p>N}(1+p^{-2})\le\prod_{m>N}(1-m^{-2})^{-1}=\frac{N+1}{N},
$$

by telescoping. Multiply by $1+2^{-a}$, using a lower bound for $a$. If the resulting upper bound is below 2, it contradicts the defining identity. The first test forces $s\ge131$, so $a\ge130$ in the remaining tests.

| Case | Lower bound for $a$ | Number of simple primes allowed | Upper bound for the abundance ratio, rounded upwards |
| --- | ---: | ---: | ---: |
| All, first test | 10 | 130 | 1.999631960 |
| All, second test | 130 | 132 | 1.999971366 |
| No odd supplier of 5 | 130 | 1,394 | 1.999962754 |
| 5 absent | 130 | 3,951 | 1.999994292 |

`python3 simple_count.py` checks all four inequalities with integer arithmetic and rounds each multiplication upwards. `python3 simple_check.py` independently generates primes, derives the allowed exponents by modular tests, ranks the eligible primes by their exact rational multipliers, and rounds upwards in blocks of 64 factors. Both use only the Python standard library. This written argument and its two numerical replays are separate from the Lean results in `FiveTower.lean`.
