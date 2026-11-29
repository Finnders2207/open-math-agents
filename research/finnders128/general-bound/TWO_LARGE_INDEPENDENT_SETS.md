# Two overlapping independent sets force a sparse half

For every fixed 0<η<1/5 there exists ε>0 with the following property. Let G be a finite triangle-free graph of order n with two independent sets I,J satisfying

    |I|, |J| ≥ (2/5−ε)n,
    (1/5−ε)n ≤ |I∩J| ≤ (2/5−η)n.

Then some floor(n/2) vertices span at most n²/50 edges. The tolerance is existential. There are no assumptions about a cut or about the other vertices.

At the lower-overlap endpoint one has a stability statement. Suppose along a sequence that both independent-set masses tend to 2/5, their intersection mass tends to 1/5, and the minimum fractional half cost has lower limit at least 1/50. Then the graphs differ by o(n²) edges from complete five-cycle blow-ups with class sizes n/5+o(n). Thus at the three exact sizes 2n/5, 2n/5, n/5 the uniform five-cycle blow-up is the only graph attaining equality in the fractional bound.

All masses below are relative to n. The fractional half cost β is the minimum of the normalized unordered edge sum over vertex selections of mass 1/2 with each selection fraction in [0,1]. Pairwise rounding gives the floor-sized conclusion. We use the known sparse-half result when the largest independent-set mass α is at least 2/5, and the quantitative bound β≤α(1/2−α)/2 on [2/5,1/2]. Thus α bounded away above 2/5 gives a strict gap. For α≥1/2 the graph has an independent half. [Razborov, Theorem 3.6 and Corollary 3.7](https://arxiv.org/abs/2104.09406)

## Stability at overlap one fifth

Write A=I∩J, B=I∖J, C=J∖I, and Z for the remaining vertices. Suppose |A|, |B|, |C|→1/5 and β≥1/50−o(1). Only B–C edges are possible within A∪B∪C. Write ρ for their density within the rectangle. Taking A and C and filling to a half uniformly from B costs ρ|C|(1/2−|A|−|C|)→ρ/50 in the sense of a vanishing difference. Therefore ρ→1.

For z in Z write a(z), b(z), c(z) for its relative degrees into A,B,C, each divided by the mass of the respective class. The neighborhoods of z within B and C span an empty rectangle, giving b(z)c(z)≤1−ρ. Split Z into L with c(z)≤√(1−ρ) and R with b(z)≤√(1−ρ), choosing either for a vertex eligible for both. Outside subsets of vanishing mass we have

    a(z)+b(z)/2 ≥ 1−o(1) on L,      a(z)+c(z)/2 ≥ 1−o(1) on R.  (1)

For L, start with the half A∪C and a uniform fraction of B; that fraction tends to 1/2. Removing mass λ uniformly from the selected B saves precisely ρ|C|λ. For any fixed η′>0, vertices of L with a(z)+b(z)/2≤1−η′ cost at most (1−η′)/5+o(1) per unit into the original half. Adding mass λ on these vertices costs at most λ²/2 internally. If their total mass stayed bounded below, a small fixed λ>0 would give a strict limiting saving, contradicting β≥1/50−o(1). Exchanging B and C proves the second estimate. For each fixed error the bad mass vanishes, so a diagonal choice gives (1).

Call vertices satisfying (1) with the chosen vanishing error typical. Every typical vertex has a(z)≥1/2−o(1). If two typical L vertices were adjacent, their disjoint A-neighborhoods would force both a-values to be 1/2+o(1). Then (1) would force both b-values to be 1−o(1), incompatible with disjoint B-neighborhoods. The same argument with C applies on R. Thus both L and R span o(n²) edges.

Pass to a subsequence and exchange labels if needed so that L is the larger class. It has mass at least 1/5−o(1). Keep A and C, and fill the remaining 1/10+o(1) mass from L, prioritizing vertices of smallest a-value. All selected edges inside L and between L and C cost o(1). The remaining cost would be at most 1/50 minus a fixed positive amount if a positive mass of L had a(z)≤1−η′ for some fixed η′>0. Hence almost all L vertices have a(z)=1−o(1). They cannot meet typical R vertices by the common-neighbor test in A. This proves that all of Z spans o(n²) edges. Since the reasoning works on either choice of the larger class, the conclusion holds along the full sequence.

Delete the o(n²) edges inside Z and between the pairs L,C and R,B. The result lies in the five-cycle template in cyclic order A,L,B,C,R. Its minimum fractional half cost differs from the original by o(1), since each edit changes the cost of any selection by at most 1/n². Both L and R have mass 1/5+o(1): otherwise the larger of the independent pairs L∪C and R∪B would exceed 2/5 by a fixed amount along a subsequence, giving a strict limiting gap by independent-set completion.

Only o(n²) allowed template edges can be missing. Otherwise choose a cycle edge with a positive limiting missing mass along a subsequence. In the uniform five-cycle blow-up, take one of its endpoint classes in full, its other endpoint at half weight, and the class adjacent to neither endpoint in full. This half pays for precisely that cycle edge. Transferring the fractions to the five classes and correcting the o(1) mass discrepancy yields a strict limiting saving. This proves the stability assertion. A constant sequence gives the exact equality classification, and the five-cycle calculation in the [rooted proof](TWO_TEST_ROOTED_FILL.md) verifies attainment.

## The larger overlaps

To prove the theorem, suppose there are counterexamples for ε tending to zero. Passing to a subsequence, both set masses tend to 2/5, since α≥2/5 is already covered. Let t∈[1/5,2/5−η] be the limiting overlap. For t=1/5 the stability result gives edge mass tending to 1/5. Norin and Yepremyan prove that edge mass at least 1/5−γ for an absolute positive γ guarantees a sparse half in a triangle-free graph. This excludes the endpoint counterexample sequence. [Norin and Yepremyan, Theorem 1.2](https://arxiv.org/abs/1311.5818)

For 1/5<t<3/10, take all I and fill from J∖I. The limiting cost is at most (2/5−t)/10 < 1/50. At t=3/10 the union has mass 1/2+o(1) and costs at most 1/100+o(1). Correcting the o(1) mass discrepancy suffices.

For 3/10<t≤2/5−η take the union as a core of mass m→4/5−t, exceeding α and smaller than 1/2 for sufficiently large indices. It has edge cost at most (2/5−t)²+o(1). The arbitrary-core version of the [completion lemma](INDEPENDENT_COMPLETION.md) allows the remaining mass to be added at cost at most m(1/2−m)/2. For completeness, the vertices with more than m/2 neighbors in the core form an independent set of mass at most α≤m. There are therefore at least 1−2m vertices outside the core with degree into it at most m/2. Their total degrees are at most α≤m, exactly the conditions of that lemma. Doubling the graph handles fractional halves at odd orders. The resulting limiting bound is

    (2/5−t)² + (4/5−t)(t−3/10)/2 = 1/25−t/4+t²/2.

Its difference from 1/50 is (t−1/10)(t−2/5)/2, strictly negative throughout this range. This excludes all counterexamples and proves the theorem.
