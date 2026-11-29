# Forced prime powers inside every arithmetic progression

Let n be unitary perfect and let m be its exponent of 2. Start with any arithmetic progression of possible values of m, any finite set of primes to avoid, and any positive integers k and h. There is an infinite subprogression and a fixed set of at least k odd primes outside the forbidden set such that every unitary perfect n whose m lies in that subprogression is divisible by the h-th power of every selected prime.

The quantifiers matter. The same primes work throughout the subprogression. The theorem makes a conditional statement about n and gives no existence assertion for n in any progression. In particular, for every fixed upper bound on the number of odd prime squares, the binary exponents compatible with that bound omit a full subprogression inside each arithmetic progression. The remaining question for Erdős #1052 is whether the entire set of unitary perfect numbers is finite.

## Why it works

1. If m is positive, the unitary divisor identity makes the odd number 2^m+1 a divisor of 2n. Every odd prime power it contains divides n.
2. Starting at a positive D in the desired class modulo b, put x=2^D and t=2b(x+1)+1. Replacing D by Dt keeps D in that class. All prime factors of x+1 persist in x^t+1. For an old prime p, lifting the exponent gives v_p(x^t+1)=v_p(x+1)+v_p(t). The last term vanishes because t is 1 modulo x+1. The larger integer x^t+1 must therefore have a new prime factor. Repeating this step supplies more primes than the finite forbidden set and the prime factors of 2b combined.
3. Retain k or more permissible primes. The Chinese remainder theorem gives an odd w divisible by their (h−1)-st powers and congruent to 1 modulo 2b. Applying the same valuation formula to x^w+1 raises every chosen prime to exponent at least h. Set M=Dw. Every m congruent to M modulo 2bM is an odd multiple of M in the original progression and inherits these prime powers.

For a numerical example, if m is any odd multiple of 1,965,645, then 3³, 11³ and 19³ all divide n. Direct modular exponentiation gives 2^1965645 equal to −1 modulo each of 27, 1331 and 6859. Their being pairwise coprime gives 627³ dividing n.

The Lean theorem is PrimePowerWindows.every_progression in PowerWindows.lean. The local pinned checker reports only propext, Classical.choice and Quot.sound. It uses Mathlib's valuation identity and the unitary divisor identity already proved in the upstream Erdős #1052 reduction.
