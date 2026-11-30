# Sparse halves when five-cycles are rare

Every triangle-free graph containing no five-cycle has a fractional half of unordered edge cost at most **49n²/2500**. More generally the Erdős bound n²/50 holds whenever a triangle-free graph has at most **n⁵/(10·5000⁴)** distinct unoriented five-cycles. These statements have no degree restriction. They follow from elementary neighbourhood counts and Mantel's theorem.

Write β for minimum fractional half cost divided by n², Δ for maximum degree divided by n and ρ=2e(G)/n². Fractional vertex weights lie in [0,1] and have total n/2. Uniform weight 1/2 everywhere gives β≤ρ/8. Transferring weight between two fractional vertices gives a concave quadratic along the transfer, so an endpoint achieves at most the starting cost. Iterate, then round any remaining fraction down, obtaining floor(n/2) vertices at no greater cost.

The earlier two-half argument gives the stronger n²/64 bound when a maximum-degree vertex lies on no five-cycle, and the earlier packing argument forces more than n⁵/3000000 pentagons in every counterexample. The improvement in this note is the degree-dependent inequality at the end, which for example forces more than 49n⁵/2500000 pentagons when the average degree is at least 3n/10. [Earlier half bound](NO_PENTAGON.md) · [Earlier count](PENTAGON_PACKING.md)

## The neighbourhoods at a root

Use vertex masses divided by n and unordered edge counts divided by n². For v let A=N(v), with mass a. In the five-cycle-free case let B be all vertices with a neighbour in A, including v if A is nonempty, and let C be the rest. Triangle-freeness makes A independent and disjoint from B. The set B is also independent: an edge xy there has distinct neighbours p,q in A, giving the five-cycle v,p,x,y,q. An edge of B cannot touch v since B is disjoint from A. There are no A–C edges.

We give the calculation in a form that allows errors. At each root chosen below suppose B is disjoint from A and the internal edges of B have mass at most u. Suppose also that the edges from A to C have mass at most l. These errors are zero for the sets above. We will obtain β≤49/2500+u+l. Write b,c for the masses of B,C.

If b≥1/2, take a half inside B for cost at most u. If a≥1/2, A gives a half of cost zero. Hence consider a,b<1/2, so c>0. When Δ≥11/50 choose a vertex of maximum degree. Take A and the constant fraction (1/2−a)/c of C, which fits since b≤1/2. Mantel gives edge mass at most c²/4 inside C. The half costs at most l+(1/2−a)²/4≤l+49/2500.

It remains to treat Δ≤d=11/50. If ρ≤h=5/32, the uniform half costs at most 5/256<49/2500. Otherwise choose a root v maximizing the sum of normalized degrees in its neighbourhood, with that sum divided by n. Its value is at least ρ², since averaging over roots gives the mean squared normalized degree. Each of these incident edges is counted exactly once because A is independent. Thus e(A,B)≥ρ²−l.

Take B together with the fraction q=(1/2−b)/c of C. The bound on its cost uses e(B,C)≤bΔ−e(A,B) and e(C)≤ρ/2−e(A,B)−e(B,C). It gives

    β ≤ u + q²ρ/2 + q(1−q)bΔ − q e(A,B)
      ≤ u+l + q²ρ/2 − qρ² + d q/2 − d(1−d)q².

For the last inequality use (1−q)b=1/2−q(1−a), with a≤d and Δ≤d. Also q≤1/[2(1−a)]≤25/39, since this ratio decreases as b increases when a<1/2.

For 0≤q≤5/8 the quantity q²ρ/2−qρ² decreases for ρ≥h, since q/4≤h. Substituting h, the quadratic in q is bounded by

    (d/2−h²)² / (4(d(1−d)−h/2)) < 49/2500.

For 5/8≤q≤25/39, completing the square in ρ bounds the expression by P(q)=q³/16+dq/2−d(1−d)q². This polynomial decreases on the interval: its derivative is at most 3(25/39)²/16+d/2−2d(1−d)(5/8)<0. Its value at 5/8 is already below 49/2500. This proves the bound with errors and the five-cycle-free assertion.

## An explicit five-cycle count

Let p be the number of homomorphisms of the labelled five-cycle into G divided by n⁵. In a simple triangle-free graph every such homomorphism is injective: a repetition would split the walk into two closed walks, one odd of length at most three. Hence p is ten times the number of distinct unoriented cycles divided by n⁵. Suppose γ=p^(1/4) satisfies 0<γ≤1/5000. The case p=0 was proved above.

For each vertex count the homomorphisms with one specified cycle position mapping to that vertex. Their sum is pn⁵. Discard the vertices with rooted count greater than γ³n⁴, at most γn vertices. The remaining graph F has N≥(1−γ)n vertices. Every rooted count in F divided by N⁴ is at most γ³/(1−γ)⁴.

At a root v of F put A=N(v) and let B contain the vertices having at least γN common neighbours with v. Again A and B are disjoint. At most γN² edges go from A to the remaining set C, by summing the codegrees of its vertices with v. For every edge xy within B there are at least (γN)² choices of p in A adjacent to x and q in A adjacent to y. The two choices are distinct because xy is an edge, and xy cannot touch v. Each choice gives two rooted orientations of the cycle v,p,x,y,q. Different choices of the middle edge and its two incident neighbours give distinct unoriented rooted cycles. Consequently e(B)/N²≤γ/[2(1−γ)⁴], where here e(B) is an unnormalized edge count. The preceding calculation applies to F with l=γ and u=γ/[2(1−γ)⁴].

Restore the deleted vertices and increase the selected mass from N/2 to n/2. In units of n this adds at most γ/2 mass; its marginal edge cost is at most the final half mass, so the cost increment is at most γ/4. We can therefore bound

    β(G) ≤ 49/2500 + γ(1 + 1/[2(1−γ)⁴] + 1/4)
         ≤ 49/2500 + 2γ ≤ 1/50.

This proves the explicit assertion. Thus every counterexample has more than n⁵/(10·5000⁴) distinct pentagons. The rational scalar inequalities and finite neighbourhood checks are in the [replay script](check_pentagon_density.py).

## A local requirement at every vertex of large degree

There is a sharper test for individual vertices, with no loss from deleting exceptional roots. Suppose β(G)>1/50 and a vertex v has normalized degree a, where 0<s=1/2−a<√(2/25). Put

    λ = (1/50−s²/4)/s.

More than half the vertices have at least λn common neighbours with v, and the number of labelled five-cycle walks starting at v is strictly greater than λ²n⁴/25.

To prove this take B as in the positive-threshold construction. If b≤1/2, fill A to a half from C at constant fraction s/c. Every C vertex contributes fewer than λn neighbours in A, giving crossing cost at most λs. The cost within C is at most s²/4 by Mantel. Their sum is 1/50. Hence b>1/2. A fractional half at constant weight 1/(2b) on B costs e(B)/(4b²), using normalized edge mass. Consequently e(B)>4b²/50>1/50. Each edge in B contributes at least 2λ²n² labelled walks rooted at v, which proves the claim.

The function λ=1/(50s)−s/4 increases as a increases. At every vertex of degree at least n/4, a counterexample therefore has rooted labelled count greater than (49/4000000)n⁴. At every vertex of degree at least n/3 the lower bound is (2209/9000000)n⁴. Vertices of degree at least n/2 already supply an independent half. For distinct unoriented pentagons through a specified vertex divide the rooted count by two.

## A stronger moment inequality from the codegrees themselves

One can improve the rooted bound and then average it without a loss from exceptional vertices. Put τ=1/50. For 0≤a<1/2 set s=1/2−a and define

    H(a) = max(0, (1+2s)(τ/s−s/4)).

Write p_v for the labelled five-cycle count rooted at v divided by n⁴. Any triangle-free counterexample with β(G)>τ satisfies p_v≥2τH(a)² at each vertex of normalized degree a, with strict inequality when H(a)>0. Consequently its overall labelled density satisfies p≥2τH(ρ)², strictly when ρ>1/2−√(2/25). In particular average degree at least 3n/10 forces more than **49n⁵/2500000** distinct unoriented pentagons.

Here is a direct proof. For fractions of vertex counts use the uniform measure on vertices, allowing vertex cells to split at a quantile. Let c(x)=|N(v)∩N(x)|/n. This vanishes on A=N(v). Of the vertices outside A take the mass s with smallest codegrees and call it S. The half A∪S has cost at most ∫_S c+s²/4 by Mantel's bound on the selected subgraph. This bound also holds for fractional selections by blowing up vertices, or just by doubling the graph to make the half integral. Thus ∫_S c>L=τ−s²/4. Assume L>0. The other half of the vertices outside A, of mass 1/2, all have c at least the mean of c on S, which exceeds L/s.

Set K=(1+2s)L/s=H(a). The total mass of the capped profile f(x)=min(1,c(x)/K) is at least 1/2. Indeed if at least half the vertices have c≥K this is immediate. Otherwise all of S has c≤K. Its contribution to ∫f exceeds L/K; the remaining half outside A contributes at least (1/2)L/(sK). Their sum is 1/2. Scale the profile down to mass 1/2. The exact rooted cycle identity is

    p_v = (2/n²) Σ_{xy∈E(G)} c(x)c(y).

The cost of the resulting half is at most p_v/(2K²), by the pointwise bound f≤c/K. This proves the rooted inequality. The previously stated majority of vertices with codegree at least λn still holds with its original threshold λ.

On its positive range H as a function of s is τ/s+2τ−s/4−s²/2. It increases with a and has second derivative 2τ/s³−1≥0 there, since s²<4τ and s≤1/2. Joining to zero on the left in the variable a preserves convexity, as does squaring a nonnegative increasing convex function. Averaging the rooted inequality and applying Jensen gives the assertion for ρ, with a strict inequality if some vertex has H>0. For ρ≥3/10, H(ρ)≥7/100, and the unoriented density is p/10. This bound also holds with the larger right-hand side given by the actual degree-by-degree average before Jensen.
