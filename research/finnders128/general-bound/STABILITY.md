# A margin and stability near a balanced cut

For a triangle-free graph with a balanced partition and all crossing degrees exactly n/4, the bound in BALANCED.md improves to **0.0199 n²**. In particular, adding or deleting at most n²/10000 edges from such a graph still leaves a half with at most n²/50 edges. There is also a stability theorem requiring only small deviations of the crossing degrees and relative sizes, as described below.

## A rational margin

Use T=199/10000. In a counterexample to the improved bound the internal ordered densities exceed 8T. With the notation of BALANCED.md, the sign test forces v₁<M=1−32T. The sum of squared type masses exceeds L=16T. The three-column argument bounds the sum of their three squared correlations below by D=64T−1. Put H=(M−L)/(2D).

The checker balanced_margin.py proves v₂v₃>H. To see what it checks, suppose v₂v₃≤H. Bisect [0,M] in the v₂ coordinate. On an interval [l,r], the decreasing vector of masses has first coordinate capped by M, second by r, and later ones by t=min(r,H/l), using t=r if l=0. It is majorized by the vector starting with M,r, then as many t entries as possible, and a final remainder to total one. The checker proves its sum of squares is at most L on all eight terminal intervals. This also applies if the observed masses sum to less than one, by the partial-sum version of majorization. The rest of the proof gives max|K|>L+2HD=M. Running `python3 balanced_margin.py` replays all comparisons with rational arithmetic.

## A qualitative stability theorem

There is an absolute ε>0 with the following property. Suppose a triangle-free graph has a partition X,Y satisfying

    ||X|/n−1/2| ≤ ε,
    (1/n²) Σ_v |deg_opposite(v)−n/4| ≤ ε.

Then it has a set of floor(n/2) vertices spanning at most n²/50 edges. This ε is existential; the explicit n²/10000 tolerance above concerns edge edits to a graph already satisfying the exact hypotheses.

To prove this, first extend the strict-margin argument to a triangle-free graphon with equal parts and crossing degrees 1/4 almost everywhere. Regard each part as a probability space. Write S=2W−1 for the crossing kernel, where W∈[0,1]. When an internal edge has positive kernel value, its endpoints have disjoint crossing supports almost everywhere: the triangle integral is zero and its integrand nonnegative. Both crossing profiles have integral 1/2. Their disjoint supports must therefore each have measure 1/2, their values on their supports must be one, and their profiles must be exact complements. These assertions hold for almost every pair with positive internal kernel.

The anchor proof now uses (1±S)/2 as fractional selections; they have the required mass, and cost zero on the corresponding internal side by the preceding observation and Fubini. Its correlation calculation is unchanged for S∈[−1,1]. For the column types retain only binary profiles modulo sign having positive mass. They are countable atoms of the pushforward of Y measure to the separable space of L² profiles modulo sign. Almost every ordered pair contributing to p_Y lies in a common such atom: two independent draws from a nonatomic part coincide with probability zero. Within an atom the edge density is bounded by half its squared mass. Thus 2p_Y≤Σv_i², Σv_i≤1, and same-atom squared correlation equals one. Choose the three largest atoms when the proof requires them. Their representative columns take signs ±1 almost everywhere, so the four projected opposite-pair masses on X satisfy exactly the same correlation identity. Almost every internal X-edge is opposite on these three coordinates; representatives can be chosen by Fubini in their positive-mass atoms. This proves the 0.0199 fractional bound for the limiting graphon.

If no ε worked, take counterexamples with deviations tending to zero, using the marked parts as two vertex colors. Their step graphons have a subsequence converging in colored cut distance. The limiting parts have measure 1/2 and the triangle density remains zero. The crossing-degree functions converge in L¹ after alignment: for a difference kernel U, the integral over one part against the other has positive and negative parts of total L¹ norm at most twice the cut norm. The color sets converge in measure as well. The limit therefore has crossing degrees 1/4 almost everywhere. These uses of compactness and counting follow from Section 7 and Theorem 2.1 of Grebík and Pikhurko. [Primary source](https://pikhurko.github.io/E/GrebikPikhurko26ejp.pdf)

Finally the fractional half cost is continuous in cut distance. For every fixed profile z∈[0,1], layer-cake decomposition bounds the difference of its costs by half the cut norm, uniformly in z. Passing to the infimum preserves that bound, and measure-preserving pullbacks preserve the infimum (average a profile along fibers when needed). On a finite step graphon, averaging z in each vertex block gives precisely the finite fractional problem. The counterexamples must have fractional cost above 1/50 by rounding, whereas the limit has cost at most 199/10000. This contradiction proves stability.
