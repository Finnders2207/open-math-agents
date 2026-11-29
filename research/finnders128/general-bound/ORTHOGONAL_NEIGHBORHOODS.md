# Sparse halves for pairwise independent crossing-neighborhood tests

Let X,Y partition a finite triangle-free graph into nonempty parts. Group the neighborhoods in X of vertices of Y into complementary pairs. Suppose both members of each pair occur, each neighborhood has size |X|/2, and two neighborhoods from distinct pairs intersect in exactly |X|/4 vertices. Then some floor(n/2) vertices span at most n²/50 edges. Every number of pairs, every set of Y class sizes and both orders of the part sizes are allowed. Uniform Petersen blow-ups are the only equality cases and attain equality.

It also suffices to allow empty Y classes provided that both sides of every indicated partition of X are independent. With both signs realized, triangle-freeness guarantees this automatically. Within Y, edges can only join opposite classes from one pair, since disjoint half-sets in X are complementary.

**For |X|≤|Y| the conclusion holds with no requirement that complements occur.** Equivalently, it suffices that each Y vertex sees half of X and that the number of common X-neighbors of any two Y vertices belongs to {0, |X|/4, |X|/2}. The proof for missing complements is given below. This statement includes the equality classification.

Use masses normalized by n and costs normalized by n². Put x=|X|/n, b=1−x, k=xb, T=1/50 and let β be the minimum fractional half cost. Fractional profiles yield the floor-sized conclusion by transferring selected mass between pairs of fractional vertices to a cheaper endpoint and dropping any last fractional vertex.

## Concentration on three pairs

Use probability measure within Y. In pair i let M_i≥l_i be the sign masses, v_i=M_i+l_i, M=max M_i, L=Σl_i, D=ΣM_i l_i and Q=Σv_i². The total heavier mass is at least 1/2. Take a relative half of Y from heavier signs, prioritizing the sign of mass M. In X take the independent half missing that sign. Every selected vertex from another pair meets this X half in exactly |X|/4 vertices. Hence

    β ≤ k(1/2−M)₊/4.                                            (1)

For x≤1/2 also put a=1−1/(2b). The larger signs in Y are independent and give a global half immediately if L≤a. Otherwise take all larger signs and a common fraction (L−a)/L of the smaller signs, obtaining a half entirely in Y. This gives

    β ≤ b² D (L−a)/L ≤ b² M(L−a) ≤ kM/2.                     (2)

Combining (1) and (2) gives β≤k/12, strict against T if x<2/5. For 2/5≤x≤1/2 suppose β≥T. Since L≤1/2, (2) implies D≥T/k. From (1) and v_i≤2M we get

    Q ≥ 4D ≥ 4T/k,              v_i ≤ C=1−8T/k ≤ 9/25.

At x=2/5 these bounds force exactly three nonzero pairs, each of mass 1/3. The [three-pair theorem](THREE_PAIRWISE_INDEPENDENT.md) gives the equality classification there. For x>2/5, order the pairs by decreasing v_i and let τ=1−v₁−v₂−v₃. There are at least three. If τ≥1/25, the vector (9/25,9/25,6/25,1/25) majorizes the masses, as seen from their first three partial sums. The sum of its squares is 199/625<8/25≤4T/k, a contradiction. Thus τ<1/25.

Write d=C−1/3. The first three masses have fixed sum 1−τ and cap C. Transferring mass to the larger coordinate of two until that cap is reached shows their sum of squares is at most 2C²+(1−τ−2C)². The residual coordinate lies in [0,C] since 2C<1−τ≤3C. The tail adds at most τ². Expand and compare to 4T/k=(1−C)/2. This gives

    (2/3−4d−2τ)τ ≤ d/2+6d²,
    τ ≤ U=(d/2+6d²)/(2/3−4d−2/25).                             (3)

The denominator is positive since d≤9/25−1/3.

## Bounding the contribution of every remaining pair

Apply the favorable-parity construction of the [three-pair proof](THREE_PAIRWISE_INDEPENDENT.md) to the leading pairs. For clarity, put q=1/4 and represent the eight X signatures by four pairs r,−r. The heavy class r has relative mass P=(q+h)/2 and its light opposite has mass l=(q−h)/2, where 0≤h≤q. This follows just from the three balanced, pairwise independent tests. One of the four Y orientations indexed by the heavy representatives can supply a half of the leading Y region, since their mean available mass is half that region. The construction selects an independent half of X and an independent half of that region with global cost at most k(1−τ)(1/16+h/12).

If the selected Y fraction in one coordinate is at least 1/2, the construction uses a single coordinate half of X. Every tail column has mean sign zero on it by pairwise independence. Otherwise the selected X classes are the light anchor and the other three heavy classes, with relative mass h removed uniformly from one of those three. Uniform thinning is allowed since it has exactly the same leading-column cost as any removal of the same mass there.

For an individual tail sign column S let ξ⁺_r and ξ⁻_r be its sign integrals over the heavy and light classes of projected pair r, using the X probability measure. Its integral against each leading sign vanishes, so ξ⁺_r−ξ⁻_r=s is independent of r by the same three-coordinate nullspace identity. Also ∫S=0, giving Σξ⁻_r=−2s and |s|≤2l. Before thinning, its integral over the selected classes is Σξ⁻_r+3s=s. After thinning in heavy class j, the integral is (1−h/P)s−(h/P)ξ⁻_j. Its absolute value is at most l(2−h/P)=q(q−h)/(q+h), including h=0 and h=q.

Select a relative half of the tail from its heavier signs. It is independent and sends no edges to the leading Y classes. A tail vertex sees a fraction of all X bounded by 1/4 plus half of the absolute sign integral just bounded. Including both possible X constructions gives

    β ≤ k[(1−τ)(1/16+h/12) + τ R(h)],
    R(h)=1/8+q(q−h)/(4(q+h))=1/16+1/[32(q+h)].               (4)

The four heavy X classes together are independent. If their global mass exceeds 2/5, an independent half or [independent-set completion](INDEPENDENT_COMPLETION.md) gives β<T. Otherwise h≤H=1/(5x)−1/4. The bracket in (4) is convex as a function of h, so its maximum on [0,H] occurs at an endpoint. At h=0, using k≤1/4 and τ<1/25 gives β≤(1/4)(1/16+1/200)<T. At h=H equation (4) gives

    β ≤ f(x)+τ[k(1/16+5x/32)−f(x)],       f(x)=(1−x)(x/24+1/60).

Here T−f(x)=(x−2/5)(x−1/5)/24. The following four rational comparisons show this endpoint is strictly below T throughout 2/5<x≤1/2.

Set J(x)=d/(x−2/5)=(2/3)(3/5−x)/k, extended continuously at 2/5. It decreases, d increases, k increases and f decreases on the stated interval. The square bracket is positive and increasing there. On each of the four equal closed subintervals [u,v] of [2/5,1/2], the upper bound (3) for the correction divided by x−2/5 is at most

    E(u,v)=J(u)(1/2+6d(v))/(2/3−4d(v)−2/25) · [k(v)(1/16+5v/32)−f(v)].

In increasing order of the four intervals, the exact gaps (u−1/5)/24−E(u,v) are

    3671653/2589327360,   168481/110576640,   1533491/655835136,   143/36480.

All four are positive. This excludes β≥T in the entire open size range.

## When X is the larger part

For x>1/2 let m be the number of test directions. For m≤2 there is a Y sign of mass at least 1/4, and (1) gives β≤k/16<T. For m=3 use the three-pair theorem. For m≥4 record all m signs S_i of a random X vertex. For each fixed sign vector s, the expectation of (Σs_i S_i)² is m by pairwise independence. On either of the two signatures s,−s the square equals m². Thus every pair of opposite X signatures has relative mass at most 1/m. All internal X edges join opposite signatures. Their total global mass is at most x²/(4m), since the sum of the squared pair masses is at most 1/m.

Retain a global half inside X by omitting a fraction 2−1/x of one sign of a fixed coordinate. Each internal X edge has one endpoint in this sign. The retained edge mass is therefore at most (b/x)x²/(4m)=k/(4m)≤1/64<T. This finishes all sizes. The uniform Petersen example from the three-pair case verifies sharpness.

## Missing complements

Suppose x≤1/2. Call a pair genuine if it occurs with both signs in Y. If there are no genuine pairs, Y is independent and contains a half. Otherwise define M using only the genuine pairs. In (1) anchor at their largest sign and fill, as before, from all other heavier signs, including every one-sided class if required. The anchor has a realized opposite and hence the selected half of X is independent. In (2) the same restricted M bounds D/L, since only genuine pairs have l_i>0. The two estimates remain valid. For the concentration step use Q′=Σ_{genuine} v_i², which still satisfies Q′≥4D. The cap v_i≤C holds for every summand in Q′. Sort only the genuine directions and let τ be the mass of *everything* outside their leading three. The argument forcing three such pairs and τ<1/25 still works: if the first three partial sums are at most 9/25,18/25,24/25, respectively, the sum of squares of a vector of total mass at most one is at most 199/625. This follows from the same partial-sum majorization, padding any missing mass with arbitrarily small entries and taking a limit. The remaining genuine squares sum to at most τ². The leading three signs are all realized on both sides as required. The treatment of the tail in (4) uses only its column correlations and an independent half of the tail made from its heavier signs. These properties include one-sided classes. At x=2/5 the cap and Q′ force all mass onto three genuine pairs as before. This proves the smaller-side assertion. The same modification applies to the stability argument below when x≤1/2, after deleting the o(n²) exceptional Y edges in the mean-square version.

There is a larger-side consequence without any conditions on the remaining Y classes. Suppose x≥1/2 and just three genuine balanced, pairwise independent tests occur. Internal X edges join opposite *projected* triples and each projected pair has total mass 1/4. Hence its two class masses have product at most 1/64 in the X probability measure, so the global internal X mass is at most x²/16. The one-coordinate omission gives β≤k/16≤1/64, regardless of the other neighborhoods in Y.

There is another larger-side bound when fifteen directions occur, even if none occurs with an opposite. Choose one realized sign from each of fifteen balanced, pairwise independent directions, and sample two independent uniform X vertices. Let H count the chosen sets containing both. The fifteen indicators have mean 1/4 and are pairwise independent, so E H=15/4 and E H²=135/8. An internal X edge forces H=0, since any common test would give a triangle. For integer H≥0 we have 1_{H=0}≤(H−4)(H−5)/20. Thus the ordered internal X-edge density is at most (135/8−9·15/4+20)/20=5/32. Taking a common fraction 1/(2x) of X gives β≤5/256. For the exact common-neighbor condition with unrestricted missing complements, any larger-side case still needing analysis therefore has at most fourteen directions and at most two genuine pairs. The smaller-side result has no such restriction.

## Stability when the tests are only approximately independent

There exists an absolute ε>0 with the following property. Retain the complementary-pair description of the crossing neighborhoods, with both sides of each X test independent (in particular this holds if both Y signs occur). Replace the size and intersection assumptions by

    |E_X S_i| ≤ ε,      |E_X S_i S_j| ≤ ε for distinct directions i,j.

The sharp n²/50 bound still holds. It even holds for any triangle-free graph obtained by changing at most εn² edges of such a triangle-free graph. This tolerance is existential.

Here are the limiting details. Take any sequence of the structured graphs with the displayed errors tending to zero and β tending to T or with liminf β≥T. Pass to a subsequence on which x, β and the bounded parameters under discussion converge. Denote limits by the same symbols in the argument below. Write o(1) for an error tending to zero along this sequence. For small errors the X intersection of any two signed sets of different types has proportion at least (1−3ε)/4. Thus their Y classes cannot be adjacent. Every X edge still joins opposite signatures.

The omission in (2) is exact. In (1) the anchor's opposite X side has mass x/2+o(1), and each other selected column meets it in x/4+o(1). Any mass discrepancy of a half profile can be corrected with o(1) change in normalized cost by adding or deleting that much vertex mass. The errors are uniform in the number of directions. Thus in the limit all scalar consequences of (1) and (2) continue to hold whenever x≤1/2 along the subsequence. If x≥1/2 along it, and there are at least four directions, use any four in the second-moment argument. The expected square for them is at most 4+12ε, so each projected pair mass is at most 1/4+3ε/4. The one-coordinate omission from X changes its cost estimate by o(1), because either sign mass is x/2+o(1) and the larger sign has enough capacity for the omission. This gives a strict limiting gap. One or two directions likewise give a gap by (1).

For the remaining size cases it suffices to pass to limits for just the leading three coordinates. If there are exactly three, put τ=0. Otherwise the limiting cap and second moment give τ≤1/25 by the same partial-sum comparison, whenever the limiting x is in [2/5,1/2]. The eight projected X masses have subsequential limits. Their three sign means and three pair correlations vanish, so the limiting masses are exactly P and l in the indicated parity classes, after relabeling. The heavy union is independent for every graph in the sequence. If its limiting mass is greater than 2/5, independent-set completion gives a strict limiting gap.

For precision about (4), choose a favorable parity orientation supplying half of the leading Y mass at each index. Pass to a subsequence with its orientation, the dominant-coordinate case or three-heavy case, the trim class and the three allocation fractions convergent (discrete choices may be fixed). In the dominant case select the indicated X coordinate half; its mass error is o(1). In the other case take the four indicated projected classes and remove the limiting fraction h/P of the specified heavy class, uniformly. This has mass x/2+o(1), and the leading costs converge to the bounds already proved. These calculations are finite linear combinations of the eight masses. For a tail column all four differences ξ⁺_r−ξ⁻_r equal a common s up to o(1), uniformly over the tail, because their three inner products with the leading coordinate rows are bounded by ε. The three rows are orthogonal with squared norm four. The column mean is o(1) as well, so Σξ⁻_r=−2s+o(1). The individual light masses are l+o(1) and P≥1/8 in the limit. Thus the tail estimate in (4) has uniform o(1) error too. In the dominant case its correlation with the selected coordinate is bounded by ε. These arguments also justify (4) for exactly three directions at limiting x≥1/2, with τ=0.

The strict scalar gaps force x→2/5: sizes below that limit are excluded by k/12, those above by (3)–(4) or the larger-X estimates. At x=2/5 the bounds give Q≥1/3−o(1) and v_i≤1/3+o(1). Hence all but o(1) of the mass is in three directions of masses 1/3+o(1). To see this, for each fixed η>0 the total mass on v_i≤1/3−η is o(1), by summing v_i(1/3+o(1)−v_i); choosing a small η leaves room for precisely three large directions. The individual sign cap in (1) is 1/6+o(1), forcing the six sign masses to tend to 1/6. Equation (4) now forces h→1/4. Thus four X classes and six Y classes each have global mass tending to 1/10.

Outside o(n) exceptional vertices these ten classes have exactly the Petersen incidence pattern, with possible missing edges between opposite Y classes. Every Petersen edge lies in an optimal five-set spanning two edges, by edge transitivity and the finite Petersen check. If a positive limiting edge mass were missing from a permitted rectangle, taking the five classes of such an optimal set containing that edge and correcting their o(n) size discrepancy would give limiting cost strictly below T. Consequently the graphs have edit distance o(n²) to the Petersen blow-up on ten classes of sizes n/10+o(n).

Finally suppose there were counterexamples with arbitrarily small test errors and edit fractions. The minimum fractional half cost changes by at most one unit of normalized cost per unit of normalized edit distance. The structured comparison graphs therefore have liminf β≥T. By the argument just given, the triangle-free counterexamples themselves admit the ten-class Petersen approximation. Norin and Yepremyan prove that a sufficiently accurate such approximation has a sparse half, a contradiction. Bounded orders cause no difficulty, since the vanishing errors then force the exact conditions and zero edits. [Norin and Yepremyan, Definition 4.1 and Theorem 6.3](https://arxiv.org/pdf/1311.5818)

### A mean-square version

In the preceding stability result it even suffices that the following single quantity be at most a sufficiently small absolute constant:

    Σ_i v_i (E_X S_i)² + Σ_{i≠j} v_i v_j (E_X S_i S_j)².

The assumption that both sign sets on X are independent is retained. The optional edit allowance still applies. Here v_i are the actual relative masses of the directions in Y; they need no positive lower bound. For the second term one can equivalently take the mean squared correlation for two random signed Y columns and subtract their probability Σv_i² of belonging to the same direction.

To verify the strengthening take a putative sequence with the mean-square error tending to zero. Write μ_i=E_X S_i and ρ_ij=E_X S_i S_j. Cauchy–Schwarz makes the corresponding weighted sums of absolute errors o(1). A Y edge between different signed directions requires disjoint X sets and hence 1≤|μ_i|+|μ_j|+|ρ_ij| by the signed intersection formula. An edge inside a single signed class requires an empty neighborhood and hence |μ_i|=1. These exceptional Y edges consequently have total normalized mass o(1) and can all be deleted. The graph then has the precise internal edge restrictions used in (2) and (4).

Whenever the largest Y sign has mass bounded below, its direction i has μ_i=o(1) and Σ_{j≠i}v_j|ρ_ij|=o(1). Thus using its full sign first proves (1) up to o(1), including the X mass correction. When x≤1/2 and β is near T, (2) alone bounds M away from zero. The earlier concentration argument now supplies three directions of masses bounded below in the critical size range. Their means and mutual correlations vanish in the limit. For any tail direction j, the error in its four-class sign calculation is bounded by a constant times |μ_j|+Σ_{i leading}|ρ_ij|+o(1). This follows by the same orthogonal-row projection, followed by thinning with a fraction at most one. The sum of those errors against v_j is o(1), which suffices in (4).

When x≥1/2 and the top three direction masses sum to at most 1−η along a subsequence for some η>0, four independent samples of the directions are all distinct with probability at least η³. On that event there exist four choices whose biases and mutual correlations tend to zero: the unconditional expected sum of absolute biases and absolute correlations at distinct pairs tends to zero. These four tests give the larger-X second-moment bound and the one-coordinate omission. In the remaining case the top three carry mass 1−o(1). If the top two already carry 1−o(1), use (1) with M≥1/4−o(1). Otherwise all three leading directions have masses bounded below after passing to a subsequence, so the limiting three-pair calculation applies. This recovers the same Petersen limit in all possible near-extremal cases and proves the assertion.
