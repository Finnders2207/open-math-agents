# A sparse half through ordered density 0.188

Let G be a finite triangle-free graph on n vertices and write ρ=2e(G)/n². If ρ≤47/250=0.188, some floor(n/2) vertices span at most n²/50 edges. The certificate below covers the entire interval [0,0.188] directly using 107 weighted inequalities. A smaller six-vertex certificate suffices through 3/16.

The proof uses local cuts and expected squares in the spirit of the flag-algebra proof of Balogh, Clemen and Lidický. All sampling is with replacement. The only input below from outside the certificate is the elementary conversion from cuts to halves, which we derive here. [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179)

## What failure forces

Use the uniform measure on vertices. A fractional half assigns values in [0,1] of mean 1/2. Its cost is the sum over edges of the products of the endpoint values, divided by n². A mass transfer between two fractional vertices has a concave cost along its feasible interval. Rounding successively to endpoints and dropping a possible remaining fraction gives the required vertex subset. Thus in any counterexample every fractional half costs more than T=1/50, and all independent sets have mass less than 1/2.

Let a cut have total internal edge mass J, larger side of mass 1/2+h, and internal mass j on that side. Write c=1/(1+2h). A uniform c fraction of the larger side and the complementary profile are both halves. Their costs are c²j and J−j+(1−c)²j+(1−c)(ρ/2−J). The lesser is at most their intersection value as affine functions of j, namely (J+ρh)/(2(1+2h)²). Consequently, for ρ∈[l,u] with u≥8T,

    2J > 4T−2s h+16Th² ≥ 4T−s²/(16T),       s=u−8T.

For a positive rational a we may alternatively bound 2h by a+h²/a, giving

    2J > 4T−s a+(16T−s/a) h².

For two fixed vertices i,j, remove their common neighbors from both neighborhoods to obtain disjoint independent sets A,B. Removing the overlap preserves all edges between the original neighborhoods because a common neighbor cannot be adjacent to any vertex in either neighborhood. Write b for the normalized edge count between A,B, and take halves A+pR and B+(1−p)R with R the remaining vertices and p=(1/2−|A|/n)/(|R|/n). Here |R|>0 since both independent sets are smaller than a half. Mix the halves with probabilities 1−p and p. Their mean cost is p(1−p)(ρ/2−b), at most (ρ/2−b)/4. Therefore 2b<u−8T under failure. Finally, the complement of any one neighborhood has mass m>1/2. Scaling it to a half shows that its ordered internal edge probability exceeds 8Tm².

## Finite inequalities

Sample k ordered roots from G. Restrict attention to an exact labeled root type t, encoded one bit per possible edge in increasing larger-endpoint order. Every subsequent vertex has a pattern p, the bit mask of which roots it meets. Values below include the indicator that the roots have type t, so zero-probability types cause no division. Let p,q denote patterns of two independent further vertices and e the indicator of their adjacency. Each term in the attached JSON lists one of these expressions followed by a strictly positive integer weight.

- **lo** and **hi** give e−l and u−e. The fresh pair is independent of the induced root type, and its expected adjacency is ρ.
- **cut** assigns one side to the listed patterns. Put D=1 if p,q lie on the same side and D=0 otherwise. The expression is eD−4T+s²/(16T). Conditional on the roots, E[eD]=2J.
- **imb** uses the same sides and the positive parameter a. Its expression is eD−4T+s a−(16T−s/a)(2D−1)/4. Conditional on the roots, E[2D−1]=4h².
- **bip** gives s−2e·1[p meets i]·1[q meets j]. Its conditional mean is s−2b.
- **omit** gives (e−8T) times the indicator that both patterns avoid the specified root.
- **psd** evaluates v(p)v(q)/150² from the listed integer vector. Conditional on the roots this has mean (E v(p))²/150².
- **pair** applies the same square argument to two independent pairs of fresh vertices. For a pair with sorted patterns x≤y and adjacency bit e, its label is 2(2ᵏy+x)+e. The JSON supplies an integer lookup table with default zero. The two label values are multiplied and divided by 150².

Thus every weighted term has nonnegative expectation under failure. This description only requires the row types appearing in the published certificates.

## Exact contradiction

For either certificate draw its full N=6 or N=7 vertices independently and form the labeled graph of their adjacencies, including when multiple draws name the same original vertex. It is still a simple triangle-free graph on the sample positions. Its distribution is invariant under every permutation. Conditional on its isomorphism class, all its distinct labelings have equal probability. The cut and square expressions above depend only on this sampled graph. Any fixed ordering of the necessary roots and fresh positions therefore gives the prescribed expectation.

The [standalone Python verifier](check_root_flags.py) enumerates every labeled triangle-free graph by extending each smaller graph by one vertex with an independent neighborhood. For each isomorphism class it averages the certificate sum over its distinct labelings. It uses integer coefficients after clearing all denominators, then divides by the sum of the positive weights. The largest resulting coefficient is strictly negative, so no probability distribution over the classes can have the nonnegative expectation required above.

| Density interval | Sample size | Classes | Labeled graphs | Weighted terms | Largest normalized coefficient |
|---|---:|---:|---:|---:|---:|
| [0,3/16] | 6 | 38 | 5,789 | 38 | −33106482756743/172800000000172800000 |
| [0,47/250] | 7 | 107 | 133,501 | 107 | −113416678069/3150000000009450000 |

Replay with standard Python, with assertions enabled.

    python3 check_root_flags.py roots-6-3-16.json roots-7-47-250.json

The [six-vertex weights](roots-6-3-16.json) and [seven-vertex weights](roots-7-47-250.json) are sufficient data for verification. The theorem is a density-restricted case of Erdős problem 128.
