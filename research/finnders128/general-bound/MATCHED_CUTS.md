# Sparse halves from internally matched cuts

Let X,Y be nonempty parts of a triangle-free graph on n vertices. Suppose each induced part has a fractional perfect matching and there are at least |X||Y|/2 crossing edges. Then a floor-sized half spans at most

    [(9−sqrt(17))/256] n² < 0.019051 n²

edges. The cut may have any two part sizes. More generally there exists an absolute η>0 for which crossing density at least 1/2−η and fractional matchings leaving at most an η fraction of each part uncovered suffice for the conjectured n²/50. An ordinary matching is a special case of both hypotheses.

A fractional matching assigns a nonnegative weight to each internal edge so that the incident weight at each vertex is at most one. In a part P write δ_P for one minus the average incident weight. A perfect fractional matching has δ_P=0. If S is independent in P, each matching edge meets S at most once. Summing the incident weight on S and adding the total unmatched weight gives |S|≤(1+δ_P)|P|/2. A crossing neighborhood in P is independent. Therefore all crossing proportions into P are at most (1+δ_P)/2. If their common mean over roots in the other part is u, their mean absolute deviation from 1/2 is at most 1/2−u+δ_P, by writing |s−1/2|=1/2−s+2(s−1/2)_+. Taking η to be half the tolerance in the [approximate half-degree theorem](APPROX_HALF_BIREGULAR.md) proves the second assertion.

For exact perfect matchings and u≥1/2, every crossing proportion is exactly one half. Adjacent vertices in the same part then have complementary crossing neighborhoods by triangle-freeness. Group the vertices of either part by their entire crossing neighborhood. Each internal matching edge from a group terminates in its complementary group. Summing the unit incident weights on the two groups shows that their sizes agree. This derives the symmetry needed for independent orientations directly from the two internal matchings.

Both assertions also follow from independence-number hypotheses alone. In the exact case assume α(P)≤|P|/2 in each part and u≥1/2. The crossing neighborhoods again all have proportion one half. Choosing the heavier group in every complementary pair forms an independent set, since internal edges can only join opposite groups. Its total mass is at least half of the part, with a strict inequality if any pair is unbalanced. Hence every pair is balanced. For the near case it suffices that α(P)≤(1+η)|P|/2 in each part and u≥1/2−η, using the same mean-deviation estimate.

## A quantitative gain for symmetric orientations

Write x,b for the smaller and larger vertex fractions, respectively. In the larger part let v_i be the relative masses of the crossing-neighborhood groups *up to complement*, and put Q=Σ v_i². In the [independent orientation proof](ORIENTATIONS.md) one half supported on the larger part gives β≤xbQ/4. Another choice assigns independent fair signs ε_i to these groups and takes the cheaper orientation of each smaller-side group. It gives β≤xb(1−E|Σv_i ε_i|)/8. Here β is measured in units of n².

Szarek's sharp real Khinchin inequality gives E|Σv_i ε_i|≥sqrt(Q/2). The minimum of Q/4 and (1−sqrt(Q/2))/8 reaches its largest value where they coincide. Writing z=sqrt(Q/2), the intersection satisfies 4z²+z=1. Thus β≤xb(9−sqrt(17))/64, which gives the displayed global bound by xb≤1/4. [Szarek, Studia Mathematica 58 (1976)](https://www.impan.pl/en/publishing-house/journals-and-series/studia-mathematica/all/58/2/101277/on-the-best-constants-in-the-khinchin-inequality)

The same improvement applies whenever complementary neighborhoods occur with equal multiplicities in each part and crossing proportions equal one half. With unequal multiplicities let d be the sum of absolute pair imbalances over both parts, each measured as a fraction of n. Symmetrize the two capacities in each complementary pair, take a half using the preceding result, then truncate its selected capacities to the original ones and refill. This costs at most d/4 as in the [mass transfer proof](IMBALANCE.md). Hence the sharp conjecture follows whenever

    d ≤ 4[1/50−(9−sqrt(17))/256].

The threshold exceeds 0.00379. Both the high-density matched-cut assertion and this last perturbation estimate use finite arguments.
