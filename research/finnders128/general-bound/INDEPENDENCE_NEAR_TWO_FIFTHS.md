# Sparse halves near independence ratio two fifths

**Proposition.** There exists an absolute ε>0 such that every triangle-free graph G on n vertices with independence number at least (2/5−ε)n has a set of floor(n/2) vertices spanning at most n²/50 edges. At independence ratio 2/5 the only graphs attaining fractional half cost n²/50 are uniform blow-ups of the five-cycle and Petersen graph. More generally, if independent set masses tend to 2/5 and minimum fractional half costs tend to 1/50, the edit distance to the nearer uniform template is o(n²), allowing rounded class sizes.

This is the intermediate question in Section 5 of [Razborov, *More about sparse halves in triangle-free graphs*](https://arxiv.org/pdf/2104.09406). The proof below uses his completion bound, marked graphon compactness, and the two finite stability theorems of [Norin and Yepremyan](https://arxiv.org/pdf/1311.5818). The classification at the endpoint uses only elementary inequalities.

## Reduction to equality

Write β for the minimum unordered edge cost of a fractional selection of mass 1/2, using total vertex mass one. A fractional solution gives a floor-sized vertex set at no greater cost. Varying two fractional vertex weights while keeping their sum fixed gives a concave quadratic in the variation, so one can move to an endpoint. Drop the last fraction if one remains.

If the proposition fails, take counterexamples with independence ratios tending to 2/5 from below, by Razborov's Theorem 3.6 and Corollary 3.7. Mark a maximum independent set A. Orders tend to infinity since a bounded-order counterexample sequence would have a constant subsequence. Pass to a cut-convergent subsequence with A marked. The limiting kernel W has an independent set A of mass a=2/5 and triangle integral zero. Every half costs at least 1/50. Indeed a cheaper limiting profile transports to aligned finite step kernels at a cost error o(1) by the cut norm, and its average on each vertex interval yields a fractional vertex selection. The same argument applies to sequences in the stability assertion, marking the stated independent sets.

Replace W by the indicator of its positive support. Triangle-freeness persists, and half costs can only increase. In either kernel any independent set of mass b>2/5 would give a strict saving. For example, sample the kernel with its independent set marked. With probability tending to one the sampled graph is triangle-free, has independent mass at least b−o(1), and converges to the kernel in cut distance. Razborov's bound β≤α(1/2−α)/2 for independence ratio α between 2/5 and 1/2 gives a uniform strict saving, and an independent half suffices for α≥1/2. Fractional minimum costs converge in cut distance by testing bounded profiles in a common representation (on a step kernel average over vertex intervals). This contradicts β≥1/50. In particular, in the support kernel all degrees are at most a almost everywhere, since almost every neighborhood is independent.

## Rigidity of the independent-set completion bound

Work in the support kernel and put y=1/2−a=1/10. Write h(v) for the neighbor mass in A of v outside A. Partition the outside into H with h>a/2, M with h=a/2, and L with h<a/2. Write D=M∪L and δ(v)=a/2−h(v) on D. Almost all adjacent pairs have disjoint neighborhoods in A. Hence H is independent and there are no edges between H and M. In particular |D|≥1−2a=2y.

For a typical root x∈A put E=N(x)∩D and F=D∖E. We claim |F|>y for almost every root. If |E|<y this follows from |D|≥2y. If |E|≥y and E contains positive mass of L, the uniform fraction y/|E| of E extends A to a half of cost strictly less than ay/2=1/50. Indeed E is independent and the mean h on E is strictly below a/2. Thus for |E|≥y, E lies in M up to null sets. Then H∪E is independent, giving |H|+|E|≤a, and |F|=1−a−|H|−|E|≥1−2a=2y. This proves the claim.

Each root gives a half consisting of A and a fraction t=y/|F| of F, with 0<t<1. Denote by e(F) the unordered internal edge mass. Because β≥ay/2, for almost every root

    0 ≤ t e(F) − ∫_F δ(v)dv.

This is the excess cost of the half divided by t. On the other hand double counting gives

    ∫_A [e(F) − ∫_F δ(v)dv]dx
       = ∫_D δ(v)[deg_D(v) − (a−h(v))]dv ≤ 0.

Indeed an edge uv in D lies in F at a−h(u)−h(v)=δ(u)+δ(v) mass of roots. A vertex v lies in F at a−h(v) mass of roots. The inequality uses the total degree bound and δ≥0. Subtracting the average of the previous nonnegative excess leaves ∫_A(1−t)e(F)dx. It follows that e(F)=0 almost everywhere. The excess inequality forces ∫_F δ=0 almost everywhere, hence ∫_D δ(v)(a−h(v))dv=0. Thus L has zero mass. **Every outside vertex sees at least half of A, up to null sets.**

## Endpoint classification

Rescale total mass to ten, so |A|=4, a half has mass five and the target edge cost is two. Adjacent outside vertices now have complementary neighborhoods of mass two in A. Group the positive-mass complementary neighborhood types into pairs, and put the remaining vertices in an outside-isolated region J. Formally the neighborhood map takes values in the separable space of measurable subsets of A modulo null sets. Fubini gives zero edge mass on columns whose complementary type has zero mass. There are at most countably many atoms. Complete each paired rectangle and all J–A edges. This preserves triangle-freeness and can only increase half costs. Write M_i≥l_i for the masses in each pair, q_i=M_i−l_i. Put 2k=|J|+Σq_i. Then Σl_i=3−k and |J|+ΣM_i=3+k≤4 since this union of heavy sides and J is independent. Thus 0≤k≤1. At least one genuine pair exists, since all outside vertices together have mass six.

Fix a pair of maximum heavy mass P with light mass m. Taking J, all heavy signs, and 2−k from the light signs costs at most (2−k)P. Hence (2−k)P≥2.

Suppose k>0, so P>1. Consider any heavy sign of mass U with excess q≥k. Take it and choose one sign of each other pair equiprobably, truncated to that pair's light mass. Fill the remaining 2−(q−k) mass from the half of A missing U. This is feasible since q≤2k. Averaging costs gives

    2 ≤ [2−(q−k)][3+(q−k)−U]/2.

At U=1 the right side is at most two, and it strictly decreases in U. Thus every such U≤1. The anchor of mass P has excess q<k. Put r=k−q∈(0,k].

Fix any other pair with light mass l. Pick its sign whose missing A-half overlaps the missing A-half of P in at least one unit, and truncate this sign to mass l. Take P and choose random truncated signs in all remaining pairs. Take the full missing half of P and another r from the opposite half, avoiding neighbors of the second sign as far as possible. If the missing halves overlap in w≥1, the first half hits the second sign in 2−w, and the opposite half contains 2−w mass missing the second sign. Therefore at most max(2−w,r)≤1 of the selected A mass hits it. The remaining random outside signs have total mass 3−r−P−l, and their expected cost gives

    2 ≤ Pr + l + (2+r)(3−r−P−l)/2,
    r l ≤ (2−r)(1+r−P).

A dummy sign of zero mass is allowed, so P≤1+r≤1+k even if no other pair exists. Moreover the right side divided by r is 1+P−r−2(P−1)/r, nondecreasing for 0<r≤k since 2(P−1)≥2k/(2−k)≥k². Hence all other light masses satisfy l≤(2−k)(1+k−P)/k≤1−k, using (2−k)P≥2 in the last step. Each other heavy sign therefore has mass at most one, either by the q≥k test or by adding excess q<k.

Take all heavy signs and J and omit one mass unit from the light signs, omitting the anchor's light side first. If m≤1 this half costs at most 2−k<2. If m>1 its cost is at most P(m−1)+(3−k−m)≤P(P−1)+3−k−P. Thus (P−1)²≥k. Together with P≤1+k this implies k=1, P=2, r=1 and q=0. The anchor uses the entire light mass 3−k=2, and |J|=2. The completed graph is the uniform five-cycle blow-up.

If k=0 then J is empty, all pairs are balanced, and P≥1. Take an anchor sign, take random signs from each remaining pair and take the whole missing A-half of the anchor. The expected cost is 3−P, so P≤1. A half taking all heavy signs and omitting one light unit from the anchor costs Σ_(j≠i) l_j²≤Σ_(j≠i) l_j=2. Equality requires every other positive l_j=1. There are exactly three pairs, all six signs having mass one.

Label points of A by their three-bit words of adjacency to those pairs. For a word σ of positive mass, let x_j be the total A mass at Hamming distance j from σ. Each bit is balanced on A, giving Σx_j=4 and Σj x_j=6, whence 2x_0+x_1=2+x_3. Choose the three outside signs missing σ and the cheapest two units from A. Distances are the costs per unit. If x_0+x_1≥2, the cost is strictly below two since x_0>0. Otherwise draw from distances zero, one and two, which have total mass at least two since x_3≤2. The cost is 4−2x_0−x_1=2−x_3, so x_3=0. Opposite words cannot both occur. Represent the four antipodal pairs by the even-parity sign vectors in {−1,1}³. Balance says their four signed mass differences give a linear dependence among these vectors. The matrix has rank three and its columns sum to zero, so all four differences agree. Opposite words cannot coexist. Thus four same-parity words have mass one each. This is the Petersen graph on ten equal classes: label the four A classes by the pairs containing a fixed element of a five-set, and each outside class by the pair of remaining elements corresponding to its two *missed* A classes. Adjacency means disjointness.

## Returning to finite graphs

Every allowed rectangle of either uniform template occurs with positive mass at both ends in an optimal half. Indeed a minimizing half exists in the finite template and must contain an edge at positive weights (its independence number is four in total mass ten, with each Petersen class of mass one or each pentagon class of mass two). Both templates are edge-transitive. Consequently if any positive mass were missing from the original W on such a rectangle, an optimal profile constant on each class would have strictly smaller cost there. The template itself has minimum cost exactly two in this argument, since it dominates W and the exhibited endpoint choices cost at most two. Independently, both templates attain the target: for Petersen round an optimal fractional profile to five vertices, and a five-set spanning at most one edge would either be independent or extend a four-star by a vertex seeing two members. Four pairwise-intersecting edges on a five-set form a star. For the five-cycle round on its five equal classes, yielding two full classes and one half class; independent full classes have at least one edge to any third class, and adjacent full classes already exceed the target. Hence the original W is the same uniform template.

Cut convergence to either of these finite zero-one templates gives o(n²) edit distance to a blow-up with the corresponding nearly uniform class sizes. On each constant rectangle the absolute difference integrates to the absolute value of its integral. If classes split a finite vertex interval, assign vertices independent labels with the corresponding interval probabilities; the expected discrepancies are o(n²), and each class size has variance at most n. This proves the stability assertion by subsequences. At the five-cycle limit the normalized unordered edge count tends to 1/5, so Norin–Yepremyan Theorem 1.2 supplies a sparse half. At the Petersen limit their Theorem 6.3 applies to the approximate blow-up. Both contradict the assumed counterexamples. This proves existence of ε. The same ε gives a fractional half of cost at most n²/50 even for odd n: replace each vertex by two independent twins with all original adjacencies between twin classes. The independence ratio is preserved. A half of the doubled graph induces a fractional half on the original by averaging the twins. Its numerical tolerance and the unrestricted sparse-half conjecture remain open in this work.

The [ten-vertex audit](check_independence_endpoint.py) independently enumerates all halves in each graph in the output of `nauty-geng -tq 10`. Among 12,172 unlabeled triangle-free graphs, 313 have independence number four. Exactly two attain two edges in their sparsest five-set, and direct isomorphism checks identify the doubled pentagon and Petersen graph.
