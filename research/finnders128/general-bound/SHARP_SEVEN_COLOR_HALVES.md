# The sharp sparse-half coefficient for seven colors

For every properly seven-colorable graph G, some set of floor(n/2) vertices spans at most **3e(G)/14** edges. The constant is exact already for balanced complete seven-partite graphs with even class size. No balance assumption on the given coloring is needed. For each η>0 the coefficient for triangle-free seven-colorable graphs of ordered density at least 3/28+η is uniformly smaller. This gives a sharp coloring inequality for arbitrary graphs. The unrestricted Erdős density result through 0.193 already covers the direct 14/75 density threshold that one gets by comparing the seven-color coefficient to n²/50.

Write E=e(G)/n² and β for the minimum unordered edge cost of a fractional half. A fractional half can be rounded to a set of floor(n/2) vertices of no greater cost by transferring mass between fractional vertices. The edge cost is concave in each such transfer. In the complete balanced seven-partite model a minimizing half fills three classes and half of a fourth, by the same concavity argument on the class totals. Its cost is 4.5 of the 21 class-pair edge units.

## When three colors always fit in a half

If every three colors together have mass at most 1/2, each four-color union has mass m≥1/2. Each of its four colors has mass at least m−1/2. Choose one color with probability equal to its share of the union and uniformly delete exactly m−1/2 from that color. For m=1/2 take the union directly. Every vertex in the union has the same deletion marginal, and no edge loses both endpoints because the deleted portion is independent. If J is the cost inside the union, the expected retained cost is (1−m)J/m, hence J≥βm/(1−m). Here m<1 since the mean of the masses of the four triples in a unit-mass quartet would be 3/4.

Sum over the 35 quartets. Every edge appears in ten and the mean quartet mass is 4/7. Convexity gives

    10E ≥ β Σ m/(1−m) ≥ (140/3)β.

Thus β≤3E/14. If E>0 and equality holds, strict convexity forces every quartet to have mass 4/7. Comparing quartets differing by one label gives all seven colors mass 1/7.

## The other mass profiles

Suppose some triple has mass at least 1/2 and β≥κE>0, with κ=3/14. No independent set has mass as large as 7/25. An independent half suffices for still larger masses, and the complementary trials for an independent set of mass a<1/2 give β/E≤(1−2a)/[4(1−a)²]. This function decreases and its value at 7/25 is below κ.

Every pair of classes has total mass below 11/25. To see this, let J be its internal edge cost and take one class completely, avoid the other, and fill uniformly elsewhere. Mixing this half and its complement as in the [six-color argument](SHARP_SIX_COLOR_HALVES.md) gives J≤E−4β. A union of mass at least 1/2 would already contain a half of cost at most J<β. For a smaller union let r>1/2 be the complement mass. Take a uniform half of the complement and its opposite, with probabilities 1−c and c, where c=1/(2r). Their mean cost is c²J+c(1−c)E. Hence J≥4r²β−(2r−1)E. Together these imply 4κ(1+r²)≤2r. The left side minus the right decreases on [1/2,1] and is positive at r=14/25, excluding pair mass at least 11/25.

Sort class masses a₁≥…≥a₇. The remaining domain satisfies a₁≤7/25, a₁+a₂≤11/25 and a₁+a₂+a₃≥1/2. The [integer certificate](seven-color-cover.json) partitions it into 372 convex polytopes. Its [standard-library verifier](check_seven_color_halves.py) proves strict inequality on their entire union. The proof at each leaf is a distribution of actual half selections.

Each trial fills a specified set S of color classes, takes the missing mass 1/2−a(S) from a further color j, and takes nothing else. The checker verifies 0≤1/2−a(S)≤aⱼ everywhere on the leaf. Give this trial unnormalized probability waⱼ for its certified positive integer w. For a class-pair edge whose labels both lie in S the weighted retained product is waⱼ. For an edge from S to j it is w(1/2−a(S)); all other pairs have zero. This multiplication by the pivot mass makes every edge numerator and the normalizer linear functions of the class sizes. A zero-mass pivot has zero probability.

For each pair the checker evaluates 14 times its numerator minus 3 times the normalizer at all vertices of the polytope. Every difference is strictly negative and the normalizer is positive. Both properties extend to the entire polytope by linearity. In homogeneous integer coordinates each vertex is divided by the sum of its coordinates. Thus the expression for twice the missing mass before normalization is the sum outside S minus the sum inside S. All computations use integers or rational numbers. The smallest certified saving below 3/14 on this domain is 26093861/21656500448506.

The sorted simplex starts with vertices uniform on a prefix of the labels. Indeed a sorted mass vector is their convex combination with coefficients i(aᵢ−aᵢ₊₁), setting a₈=0. Intersect with the three initial half spaces and then apply the binary splits in the certificate. The vertices of each half-polytope are old vertices on that side and intersections where an old edge crosses the splitting plane. In the seven-dimensional homogeneous cone, two different rays joined by an edge section have at least five linearly independent tight homogeneous equations in common. The verifier uses exact rank and includes every such crossing. The split tree covers both sides at every node.

    python3 check_seven_color_halves.py

## Strictness for triangle-free graphs

For fixed η>0, suppose there were triangle-free seven-colorable graphs of ordered density ρ≥3/28+η with β/E tending to 3/14. Pass to a cut-convergent subsequence with the seven color classes marked. The limiting triangle-free graphon has positive density, a proper coloring and equality. Bounded-profile testing makes the fractional half cost continuous in cut distance. The arguments above apply directly to the limit, including the strict finite cover. Thus all seven classes have mass 1/7.

Every quartet has the same internal edge mass by equality in the sum of quartet bounds. Comparing two quartets replacing class i by class j shows that the differences between their pair masses to any three of the other five classes sum to zero. Varying the triple shows all five differences coincide and hence vanish. Consequently all pair masses are equal. Every half consisting of three full classes and half a fourth is optimal, since their mean on each quartet attained β. Within the partial class a cheaper selection for degree into the three full classes would improve the half. Therefore degree into any such triple is constant almost everywhere on the partial class. Taking differences and using the sum over triples gives constant individual class-degrees, all equal to u=ρ/6 by equality of pair masses.

Choose a typical root in one of three full classes and let U be its positive-support neighbors in the other four classes. It is independent by triangle-freeness, of mass s≥4u>1/14. The independent-set bound above gives s≤7/25<2/7. Fill the three full classes with fraction t=1/(14s) of U. Every U vertex has degree 3u into the full classes, so this costs exactly as much as an optimal fill from one class. The marginal cost on U is 3u. At the root, already fully selected, it is 2u+4ut>3u since t>1/4. Typical roots are in the support of the L¹ distribution of their rows within their color. Thus a positive-mass set near the root also satisfies the strict marginal inequality. Moving a sufficiently small mass from it to the unused capacity on U lowers the cost, since the negative first-order change dominates the quadratic remainder. This excludes equality and gives the uniform gap. [Compactness and the same transfer for six colors](SHARP_SIX_COLOR_HALVES.md)
