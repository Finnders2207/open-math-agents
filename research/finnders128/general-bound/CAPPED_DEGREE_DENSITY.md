# Sparse halves for graphs of small maximum degree

Every finite triangle-free graph of ordered edge density ρ=2e(G)/n²≤383/2000=0.1915 and maximum degree at most 97n/500=0.194n has a half spanning at most n²/50 edges. In particular maximum degree at most 0.1915n suffices on its own, as does independence number at most 0.1915n. The maximum degree is bounded by the independence number since each neighborhood is independent. A second interval reaches ρ≤239/1250=0.1912 with maximum degree up to 0.21n.

These conditions tolerate larger individual degrees. Write d(v)=deg(v)/n and use the uniform probability measure on vertices. The conclusions hold under either row below.

| Ceiling for ρ | Reference cap C | Maximum allowed mean of (d−C)₊ |
|---|---|---|
| 0.1912 | 0.21 | 1/10,000,000 |
| 0.1915 | 0.194 | 3/1,000,000,000 |

The previous [all-graph certificate](ADAPTIVE_CUTS.md) covers the interval through ρ=0.191. The new [exact verifier](check_capped_flags.py) treats the intervals starting there. It uses the same two-root-extension and paired-extension squares, density bounds, and cut inequalities with imbalance, with one additional row type.

Draw k roots of a specified labeled type, and fix one root r. A new vertex has pattern p specifying which of the k roots it meets. Assign the integer value v(p) from the certificate. For independent new vertices with patterns p,q, take the product v(p)v(q)/150². Multiply it by C minus the indicator that a third independent new vertex is adjacent to r. Conditional on the roots this has expectation

    (C−d(r)) (mean v(p)/150)².

Also multiply by the indicator of the specified root type. If all degrees obey the cap this conditional expectation is nonnegative. Without a pointwise cap, its unconditional expectation is at least −(max|v|/150)² times the mean degree excess in the table.

Each certificate has 107 positive integer weights. The verifier evaluates all terms in exact rational arithmetic and checks every isomorphism class on seven positions. The sampling allows repeated original vertices. The resulting distribution is exchangeable on its positions, so the average on each isomorphism class bounds the expectation. Both certificates replay on all 107 classes and 133,501 labeled triangle-free graphs. The largest normalized coefficients are strictly below −2.72×10⁻⁸ and −2.24×10⁻⁹, respectively. The verifier also sums the exact weighted loss factors from the capped squares and checks that even after the stated excess allowance the upper bound stays strictly negative. In a counterexample all other terms have nonnegative expectation. The resulting contradiction proves both bounds; pairwise rounding gives a floor-sized half.

    python3 check_capped_flags.py cap-239_1250-21_100.json cap-383_2000-97_500.json

The exploratory optimization at density 0.20 did not provide a contradiction. The scalar weights and the exact verifier suffice to reproduce the stated results.
