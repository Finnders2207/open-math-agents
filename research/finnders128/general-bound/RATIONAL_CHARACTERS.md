# A sparse half for every abelian Cayley graph with rational least eigenvalue

Let G be any finite simple triangle-free Cayley graph on an abelian group. If its least adjacency eigenvalue is rational, it has a set of floor(n/2) vertices spanning at most n²/50 edges. This covers every integral triangle-free abelian Cayley graph, and only the least eigenvalue needs to be rational.

In fact, whenever a linear character of order m different from 3 and 6 attains a rational least eigenvalue, the stronger coefficient 89/4500 works. This part holds on arbitrary finite groups. For orders [three](EXPONENT_SIX.md) and [six](ORDER_SIX_CHARACTER.md), separate results for abelian groups complete the theorem. An empty graph is immediate. The trivial character cannot be least in a nonempty graph.

## Average the half over conjugate characters

Let n=mh, write the character fibers as F_j, and put x_j=|S∩F_j|/h for the inverse-closed step set S. Write d and λ for degree and least eigenvalue divided by n. For each t dividing m, let y_t be the mean of x_j over j of additive order t in Z_m. We have 0≤y_t≤1. If 3 divides m, then y₃≤1/2. In fact take B=S∩F_{m/3}; BB avoids B inverse by triangle-freeness and lies in the same fiber as B inverse. If B is nonempty a translate of B lies in BB, so 2|B|≤h. Inversion gives the same bound in the opposite fiber.

Every primitive power of the chosen character has the same eigenvalue, since Galois automorphisms fix its rational value. Averaging those eigenvalues and summing the degrees gives

    mλ = Σ_{t|m} μ(t)y_t,             md = Σ_{t|m} φ(t)y_t.

Here μ and φ denote the Möbius and Euler functions. The units modulo m act transitively on the residues of order t, and the sum of the primitive t-th roots is μ(t), by divisor inversion. Since G is regular, the signless Laplacian theorem gives d+λ≤7/50. [Cai, Chen and Zhang, Theorem 1](https://arxiv.org/abs/2610.14503)

On the m fibers arrange signs consisting, in order, of floor(m/2) minus ones, one zero if m is odd, then floor(m/2) plus ones. The weights (1+s)/2 have mean 1/2. Their normalized edge cost is (d+Q)/8, where Q is the adjacency quadratic form of s divided by n². Average over replacing the character by its primitive powers. If α_t is the sum of the sign autocorrelations at shifts of order t, some such half has

    8β ≤ (1/m) Σ_{t|m} (φ(t)+α_t)y_t.

The autocorrelation at shift k is 1−4 min(k,m−k)/m, except that its value at zero for odd m is 1−1/m. For example this follows by comparing successive correlations up to m/2. For even m the two sign jumps each have magnitude two; for odd m one jump splits into two unit jumps with a zero between them. The correlation drops by 4/m per step, except for the first drop of 3/m in the odd case. Symmetry supplies the remaining shifts. Summing the uncorrected triangular function at all d equally spaced points gives zero for even d and 1/d for odd d. Divisor inversion therefore gives

    α_t = Σ_{k|t, k odd} μ(t/k)/k − 1_{m odd and t=1}/m.

## All large orders at once

Let r be the number of distinct primes of m. The main term of α_t is multiplicative. At an odd prime power p^j with j≥1 it equals −(p−1)/p^j. At powers of two it equals −1 at two and zero thereafter. The sum of its absolute values over divisors of m is at most 2^r, by multiplying the geometric sums for the prime-power divisors. The correction at t=1 only decreases this sum. We also have Σ|μ(t)|=2^r. Both Σα_t and Σμ(t) vanish over divisors of m>1, the former because the signs sum to zero. Thus Σ max(0,α_t−μ(t))≤2^r, giving

    8β ≤ d+λ+2^r/m.

For m≥64·2^r this gives β≤7/400+1/512<89/4500. Every m with at least five prime factors counted without multiplicity satisfies this condition, since 2·3·5·7·11/2⁵>64 and each additional distinct prime contributes a factor greater than two to m.

## The remaining orders

There are at most four distinct primes, and m<1024. For each divisor t put A_t=φ(t)+α_t, B_t=φ(t)+μ(t), and let u₃=1/2 and all other u_t=1. For any v≥0 the signless bound gives

    8β ≤ (7/50)v + (1/m) Σ_{t|m} u_t max(0,A_t−v B_t).

The [standalone rational check](check_rational_character.py) tries v=0,1 and the nonnegative ratios A_t/B_t for B_t>0. It independently counts the autocorrelations from the actual profiles and verifies the divisor formula. For all 322 remaining orders other than 3 and 6, the displayed bound divided by eight is at most 89/4500. The largest tested order is 1020, and the largest bound occurs at m=15. This is a finite rational inequality for each order, independent of the sizes of the character fibers.

Finally, transfer weight between fractional vertices while preserving their total. The edge objective is concave along each transfer interval, so some endpoint has no greater cost. Repeating and dropping a possible last fraction gives the floor-sized set in the theorem.
