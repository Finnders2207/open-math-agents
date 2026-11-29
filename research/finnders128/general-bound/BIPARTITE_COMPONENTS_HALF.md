# Sparse halves after deleting an independent set to balanced bicliques

Let G be triangle-free. If deleting an independent set A leaves a disjoint union of balanced complete bipartite graphs, then G has a set of floor(n/2) vertices spanning at most n²/50 edges. The sizes of the components may differ arbitrarily. It suffices that the two sides of each component have the same size, all remaining edges outside A go between paired sides, and each vertex of A sees at most one of the two sides of each pair. Completeness of a component implies this last condition by triangle-freeness. Arbitrary edges may be deleted from any graph satisfying the hypotheses.

Write a=|A|/n. For each component let w_i denote the mass of either one of its sides. Put t=Σw_i=(1−a)/2 and w=max w_i. If a≥1/2, take vertices of A. This also covers the empty family. Assume a<1/2. Work first with fractional halves of exact mass 1/2, counting unordered edges in units of n².

* Start with one full side of every pair. This independent set has mass t. Add a/2 from the opposite sides. Each vertex added has at most w neighbors in the current set in normalized units and the added vertices form an independent set. The cost is at most aw/2.
* In a largest pair, one of the sides is missed by at least half the vertices of A, since each vertex of A sees at most one side. Take this full side and a/2 from A missing it. Choose one full side independently and uniformly from each other pair. The final mass is a/2+t=1/2 for every outcome. Each chosen core vertex has at most (t−w)/2 expected neighbor mass, and the chosen satellite sides are independent. The cost is at most a(t−w)/4 for some outcome.

If w≤t/3 the first bound is at most at/6. If w≥t/3 the second gives the same result. Thus the half cost is at most a(1−a)/12. At a≤2/5 this is at most 1/50.

For 2/5≤a<1/2 take the whole of A and a common fraction (1/2−a)/t from one uniformly chosen side of each pair. The satellite contribution is independent. Each core vertex has expected selected neighbor mass at most (1/2−a)/2, so the cost is at most a(1/2−a)/2. This decreases from 1/50 to zero on the stated interval.

For finite orders, give each vertex a membership coordinate between zero and one. The edge cost is a sum of products over edges. Moving mass between two fractional vertices at fixed total gives a concave quadratic or an affine function. Choose an endpoint of the permitted interval with cost no larger, and repeat. Dropping a possible remaining fractional coordinate gives exactly floor(n/2) vertices.

The Petersen graph fits with a maximum independent set of size four and three remaining single edges. All three bounds give two edges, and every five-set has at least two. Thus the coefficient is sharp in this class. The [complementary-subset examples](COMPLETION_SHARPNESS.md) also satisfy these hypotheses for every number of pairs.

## Equality forces a Petersen blow-up

Assume the minimum fractional half cost equals 1/50. The two bounds on a force a=2/5, and the two bounds on w force w=t/3=1/10. All positive w_i equal w: in the satellite-only construction any smaller component allows part of the fill to cost strictly less per vertex. Thus there are exactly three pairs. Every possible internal edge of a pair is present, since a missing edge makes the first construction strictly cheaper when one endpoint's side is full and a positive portion of the other endpoint is selected. The whole-core construction also forces each core vertex to see one entire side of every pair. Otherwise its expected contribution is strictly below its bound. Each side of each pair must see exactly half of A: if one sees less, add that entire side of mass 1/10 to A for a cheaper half.

Describe the core by the distribution P on three-bit strings specifying which side of each pair a vertex sees, using relative mass within A. Each bit is unbiased. For each z choose one side of each pair so that a core vertex of type z sees none of them. Then a core vertex of type u sees satellite mass dist(u,z)/10. Complete the half using the cheapest half of the core. Write P_j for the total relative mass at Hamming distance j from z. We have P_3≤1/2 from any unbiased bit. If P_0>0, avoiding a cheaper half requires

    2P_0 + P_1 ≤ 1/2.

Indeed, if P_0+P_1≥1/2 then using vertices at distance at most one gives average distance strictly below one on the selected half of the core. Otherwise fill the deficit at distance two, which is possible since P_3≤1/2. The total distance summed in units of core mass is 1−2P_0−P_1, and must be at least 1/2.

Multiply the displayed inequality by P(z) and sum over z. With H the ordinary adjacency matrix of the 3-cube, this gives Pᵀ(2I+H)P≤1/2. For a subset S of the three coordinates let c_S=Σ_z P(z)(−1)^(Σ_(i∈S)z_i). The eight sign vectors are mutually orthogonal of squared length eight and have H-eigenvalues 3−2|S|, by flipping one bit. We have c_empty=1 and the single-bit coefficients vanish. Consequently

    Pᵀ(2I+H)P = [5 + Σ_(|S|=2)c_S² − c_{123}²]/8 ≥ 1/2.

Equality requires |c_{123}|=1 and all the two-bit coefficients zero. Fourier inversion now gives mass 1/4 on each of the four strings of one parity, and zero on the others. Each core class and satellite class therefore has mass 1/10. The resulting ten-vertex template is Petersen: label the four core classes by the four parity strings. Each satellite side sees a two-element subset of those four, and its matched partner sees exactly its complement. These are all six two-element subsets. This is the m=4 template in the [sharpness construction](COMPLETION_SHARPNESS.md).

The same necessity holds if an ordinary floor-sized half attains the equality as its minimum: fractional rounding gives the ordinary minimum at most the fractional one. Conversely, every balanced blow-up of Petersen attains 1/50. Averaging membership over its ten twin classes reduces any half to a fractional half on Petersen, where rounding gives an integral five-set of cost at most that fractional cost and direct enumeration gives the minimum two.

## Stability and nearby triangle-free graphs

For every ε>0 there is δ>0 such that a graph in this class with minimum fractional half cost at least 1/50−δ is ε-approximated by Petersen: it has ten parts of sizes within εn of n/10 and differs from their Petersen blow-up in at most εn² edges. In particular, for some absolute η>0 the sharp half bound holds for any triangle-free graph within ηn² edge edits of this whole class, on the same vertex set.

Here are the details of the compactness step, including control when the number of pairs grows. Along any sequence tending to equality the three scalar half bounds force a→2/5, t→3/10 and w→1/10. For any fixed γ>0 let L be the sum of the w_i with w_i≤w−γ. The first choice of half saves at least γ min(L,a/2) by filling those pairs first. Hence L→0. Taking, for example, γ=1/100 shows that eventually exactly three pairs exceed w−γ: four would exceed t, and two would leave a positive tail. These three masses tend to 1/10 and the tail has vanishing total mass.

Complete the three large pairs and assign each core vertex its preferred side in each pair, choosing either if it has no neighbors there. Complete its edges to each preferred side. Ignoring the vanishing tail leaves a graph described by six side masses and eight core type masses. Pass to a convergent subsequence of these fourteen coordinates. Minimum fractional half cost is continuous for a fixed finite template: truncate any selected masses to new capacities and refill the missing mass, changing the edge cost by at most the moved mass. Removing or moving a tail of mass o(1) has the same vanishing effect. Completion could only increase costs. The limiting template is therefore an equality case by the two bounds and the whole-core bound. By the cube argument its core masses are uniform on one parity. Relabeling gives a partition of the original graph into ten near-equal parts with at most o(n²) edges outside the Petersen template. Vertices from the tail and vanishing core types can be assigned arbitrarily.

The number of missing template edges is also o(n²). Take a uniformly random image of a cheapest five-set under the automorphism group of Petersen. Each edge lies in that image with probability 2/15: there are two selected edges out of fifteen and permutations of the five Kneser labels act transitively on edges. Taking all five corresponding parts costs on average 1/50+o(1) in the template, and saves 2/15 of the total missing edge mass. Extra edges cost o(1). Adjusting the selected mass from 1/2+o(1) to exactly 1/2 costs o(1). Near equality forces the saved mass to vanish. This proves the stability claim by contradiction.

Finally, editing at most ηn² edges changes any fractional half cost by at most η in normalized units. If the edit-neighborhood claim failed for arbitrarily small η, the approximating graphs in the class would tend to equality, hence the triangle-free counterexamples would be arbitrarily closely approximated by Petersen. The local Petersen theorem rules this out. [Norin and Yepremyan, Definition 4.1 and Theorem 6.3](https://arxiv.org/pdf/1311.5818)
