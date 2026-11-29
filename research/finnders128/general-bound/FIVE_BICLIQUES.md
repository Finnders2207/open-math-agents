# A short majority proof for five bicliques on either side

Let G be triangle-free and let every component within each side of a cut be complete bipartite with its two color classes of equal size. If **either side has at most five components**, G has a half spanning at most **5n²/256 < n²/50** edges. With at most three components on either side the bound improves to **(2−sqrt(3))n²/16**. Side sizes and crossing density are arbitrary. The opposite side may have arbitrarily many components.

Use the [parity inequality for two bicliques](BICLIQUE_CUTS.md). Set A=2−sqrt(3). For a component pair write u for its crossing density and T for the signed even-minus-odd density. Then u≤A+(1/2−A)t with t=2|T| in [0,1]. The expression u−m|T| is therefore at most max(A,1/2−m/2) for every m≥0.

Choose independent fair orientations on the side with few components and pad it with zero-mass components up to five. Every component on the opposite side takes the negative majority of those five fair signs after multiplying each by the sign of its own T entry. A fair sign has correlation 3/8 with the majority of five: it is pivotal precisely when the other four split two and two, an event of probability 6/16. Reversing all orientations preserves these choices. As in the [two-sided calculation](TWO_SIDED_BICLIQUES.md), averaging a half and its reversal gives expected crossing cost at most xb max(A,1/2−3/16)/4≤5/256, where x,b are the side masses. The internal cost vanishes. With three fair signs the pivotal probability is 1/2, so the maximum is A, giving A/16.

Two extensions follow directly.

* If the five largest components of either side carry a fraction M of that side, use those five signs in the response, still choosing all other signs independently and fairly. For ignored signs the correlation vanishes and u≤1/2. Thus β≤xb[1/2−3M/16]/4. In particular M≥24/25 suffices for n²/50. Three distinguished components similarly give β≤xb[1/2−(1/2−A)M]/4, which suffices for M≥(9/50)/(1/2−A).
* With unequal color-class sizes, let d be the sum of their absolute size differences over all components, divided by n. Symmetrize capacities within each component, apply the corresponding result above, then truncate and refill as in [the mass-transfer proof](COMPONENT_PARITIES.md). This adds at most d/4. In particular **five components on either side and d≤3/1600** still suffice for n²/50. The numerical constant comes from 4(1/50−5/256).

More generally the same proof applies to connected bipartite pieces without requiring them to be complete if every vertex's neighborhood in each opposite piece is monochromatic in the designated two-coloring. The [component-pair inequality](BICLIQUE_CUTS.md) uses exactly this local property. One may complete the edges between opposite colors *within* each piece without creating a triangle. A zero-weight dummy can supply a missing color class for the capacity argument.

## A side of size at most 3n/8, with no component-count restriction

The n²/50 bound also holds at **every crossing density** whenever the smaller side has at most 3n/8 vertices and every component within both sides is a balanced biclique. Write v₁≥v₂≥… for the larger-side component proportions. Both arguments below can be tested at x=3/8 and b=5/8. A bound from orientations scales with xb, which only decreases as x decreases. A half using just the larger side remains feasible in global vertex masses as b increases with the v_i fixed. Its internal cost depends only on the selected masses.

Put s=11/16. If v₁+v₂+v₃≥s, the three-component estimate above is at most (15/256)[1/2−(sqrt(3)−3/2)s]<1/50. Use sqrt(3)>433/250 for the final rational comparison. Pad with zero masses when needed.

Otherwise start by taking one color in every larger-side component. Complete a half using the other colors, filling the smallest components first. Taking a fraction θ_j of the second color in component j adds b v_j θ_j/2 vertices in normalized mass and costs b²v_j²θ_j/4. At x=3/8 one must leave a fraction 1−x/b=2/5 of these extra color masses unused. Omitting as much as possible from the first component alone therefore shows that the cost is at most b²R/4, where, with a=v₁, y=v₂, z=v₃,

    R ≤ a²−a min(a,2/5) + y²+z(1−a−y).

Here the squared masses after the two largest sum to at most z(1−a−y). Let t=y+z≤s−a. For fixed a,t the quantity y²+z(1−a−y) is convex in z on [0,t/2]. Evaluating both endpoints bounds it by max(t²,t(1−a)/2).

* If a≤1/4, the first component is fully omitted and y²+z(1−a−y)≤y(1−a)≤3/16.
* If 1/4≤a≤2/5, use t≤s−1/4=7/16. The remainder is at most max((7/16)²,(7/16)(3/4)/2).
* If 2/5≤a≤s, bound R by the maximum of a²−2a/5+(s−a)² and a²−2a/5+(s−a)(1−a)/2. Both quadratics are convex on this interval, so it suffices to substitute a=2/5 and a=s.

Every displayed upper bound for R is less than 128/625=4/(50b²). This proves the assertion for arbitrary component sizes by elementary inequalities.
