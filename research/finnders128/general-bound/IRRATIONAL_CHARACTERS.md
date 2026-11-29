# Two restrictions on irrational least characters

Suppose a character χ of order m attains a least adjacency eigenvalue in a triangle-free abelian Cayley graph. Normalize eigenvalues by the vertex count n and write λ for the least, d for the degree fraction, and L for the mean of the eigenvalues of χ raised to the units modulo m. The graph has a sparse half whenever

    L − λ ≤ 1/600.

Indeed at orders 3 and 6 the earlier proofs work unconditionally. At the remaining orders, every identity in the [arc average](RATIONAL_CHARACTERS.md) holds with L replacing λ. The hypothesis and the signless theorem give d+L≤7/50+1/600=17/120. At large orders the arc estimate gives 8β≤17/120+1/64<4/25. At the 322 finite orders repeat the same rational calculation with 17/120 in place of 7/50. The largest resulting bound is exactly 1/50, at m=15. [Exact check](check_rational_character.py)

There is also a restriction independent of the group. Any regular triangle-free graph with least adjacency eigenvalue of multiplicity at least 58 has a sparse half. To see this, suppose a counterexample exists and write its normalized spectrum as θᵢ with largest eigenvalue d and smallest −ν of multiplicity k. By the [general density certificate](ADAPTIVE_CUTS.md), d>191/1000. Also ν≥d−7/50 by the signless theorem. The square trace sums to d and the cube trace vanishes by triangle-freeness. As θᵢ²(d−θᵢ)≥0, summing yields

    kν²(d+ν) ≤ Σᵢ θᵢ²(d−θᵢ) = d².

Consequently k≤d²/((d−7/50)²(2d−7/50)). This expression decreases for d>7/50, since d/(d−7/50) decreases and 2d−7/50 increases. At 191/1000 its value is 18240500/314721<58. This gives the claimed contradiction. [Cai, Chen and Zhang](https://arxiv.org/abs/2610.14503)

If the character eigenvalue has algebraic degree s, each distinct Galois conjugate occurs equally often among the φ(m) primitive powers. At least φ(m)/s distinct characters therefore attain the least eigenvalue. In a counterexample necessarily φ(m)≤57s. The bound on the orbit mean above separately requires L−λ>1/600.
