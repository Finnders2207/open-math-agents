# Sparse halves from five or six colors

Every properly five-colorable graph has a set of floor(n/2) vertices spanning at most e(G)/5 edges. This coefficient is sharp for general graphs. Every properly six-colorable graph has such a set spanning at most 7e(G)/34 edges. Neither statement requires triangle-freeness or equal color sizes.

For triangle-free graphs this gives the sparse-half target n²/50 through ordered density 2e(G)/n²≤1/5 with five colors and through 34/175 with six. In the five-color case there is in fact an absolute ε>0 up to which the density ceiling increases to 1/5+ε. The argument for that strict extension is below.

Give all vertices together mass one, put E=e(G)/n², and denote minimum fractional half cost by β, counting unordered edges. A fractional half assigns selection weights in [0,1] of total mass 1/2. Transferring mass between two fractional coordinates makes edge cost concave along the transfer, so some endpoint costs no more. Repeat and drop any last fraction to obtain the floor-sized set.

## The cost of a pair and a triple

Suppose β≥E/5>0 and A,B are disjoint independent sets. Neither has mass 1/2 or more. Put j=e(A,B)/n². Take A, avoid B and use a constant fraction z of the remainder to reach a half. Take also its complement. Mixing these two trials with probabilities 1−z and z yields cost z(1−z)(E−j), as the A–B edges are absent and every other edge has this expected endpoint product. Thus j≤E−4β≤β. In particular |A|+|B|≤1/2. A larger union would give a half by taking a uniform fraction of it, costing strictly less than β. This also covers an empty class. In the hypothetical strict case β>E/5 every pair has mass strictly below half.

Consider three color classes of total mass m≥1/2, with internal edge cost j. Put h=m−1/2. Since every two classes together have mass at most a half, each class has mass at least h. If h>0 choose one of the three classes with probability equal to its mass divided by m and omit h mass uniformly from it, taking everything else in the triple. Only one independent color is reduced, and each vertex loses mean selection h/m. Consequently every edge in the triple has expected retained product 1−2h/m. The same formula holds at h=0. This proves

    j ≥ β m/(1−m).

A triple of mass one cannot occur under the pair bounds, since the mean of its three pair masses would be 2/3.

## Five colors

The complement of each triple consists of two colors, so every triple reaches half. The ten triple masses have mean 3/5, and every edge is counted three times in their total costs. Convexity gives

    3E ≥ β Σ_(triples) m/(1−m) ≥ 10β (3/5)/(2/5) = 15β.

This precludes β>E/5. In a balanced complete five-partite graph, in units where every class has mass one, an optimal profile takes two classes in full and a third at half weight. To see this, transfer between two partially used classes until one reaches an endpoint. Its cost is two out of the ten units of total edge mass. This attains the bound, including for ordinary halves when each class has even size.

## Six colors

Suppose β>7E/34>E/5. Split the six colors into two triples and write m≥1/2 for the larger mass. Its cost is at least βm/(1−m). If the other triple has cost j, the two complementary uniform half trials, one supported on the large side with fraction 1/(2m), imply

    j ≥ 4m²β−(2m−1)E.

For example, writing c=1/(2m) and J for the large triple's internal cost, the trials cost c²J and j+(1−c)(E−j−J)+(1−c)²J. Their mixture with weights 1−c and c cancels J, giving β≤c²j+c(1−c)E.

For every 1/2≤m<1 one has

    (7/34)[m/(1−m)+4m²] − 2m + 3/5 > 0.

Bound m/(1−m) below by its tangent at 9/16. The resulting quadratic is (14/17)m²−(110/119)m+309/1190, with minimum 8/29155. Hence each split has combined internal cost exceeding 2E/5. There are ten unordered splits and each edge occurs in four. This contradicts their total cost of 4E.

## A strict improvement in triangle-free five-colorable graphs

For every fixed η>0 there exists δ>0 such that if G is triangle-free, properly five-colorable and ρ=2E≥2/15+η, then β≤(1/5−δ)E. In particular choose any η<1/15. For a sufficiently small fixed ε>0 the five-color bound now extends the n²/50 conclusion through ρ=1/5+ε.

Here are the details. If uniform strictness failed, pass to a cut-convergent subsequence with the five color classes marked and their vertex proportions converging. The limiting [0,1]-valued graphon W is triangle-free, proper on its five colors, and has positive density ρ≥2/15+η. The density and β are continuous under this convergence. For β this follows by testing any [0,1]-valued profile in a common representation, bounding its quadratic cost discrepancy by the cut norm by layer cake, and averaging profiles on finite vertex intervals. The five-color proof holds for kernels and shows β=E/5 in the limit. We show this equality is impossible. Bounded-order sequences can equivalently be treated as constant step kernels. [Graphon compactness with marked parts](https://pikhurko.github.io/E/GrebikPikhurko26ejp.pdf)

All ten triple masses are equal by strict convexity in the five-color proof. Therefore all five color classes have mass 1/5. Every half taking colors i,j in full and half of a third color k uniformly is optimal: on each triple the mean of its three such trial costs attains β and each cost is at least β. Comparing the costs on one triple shows its three class-pair edge masses agree. Consequently every pair has mass E/10. For fixed i,j,k the selected half of k can be replaced by its cheapest half for degree into i∪j. Since the uniform half was already optimal, this degree is constant almost everywhere on k. Varying i,j among the four other colors shows each individual class-degree is constant on k. Thus each vertex has degree ρ/4 into each of the four other classes, almost everywhere.

Every independent set has mass less than 8/25. Indeed if |I|=b∈[8/25,1/2), the two complementary uniform trials, applied with I as the small part of internal cost zero, give β≤E(1−2b)/[4(1−b)²]. The last coefficient decreases in b, and at 8/25 equals 225/1156<1/5. An independent half is also excluded. In particular almost every positive-support neighborhood has mass at most 8/25, as a positive triangle integral would otherwise be necessary for an edge inside that neighborhood.

Fix a typical root x of color i. Omit from the four other colors a color j containing the largest mass of its positive-support neighbors. Let U be all its positive-support neighbors in the three remaining colors. Then

    1/10 < 3ρ/4 = ∫_U W(x,v)dv ≤ |U| ≤ (3/4)(8/25)=6/25.

The set U is independent. Take colors i,j in full and a fraction t=(1/10)/|U| of U. This is an optimal half: the two full colors cost E/10, and every U vertex sees ρ/2 in them, so the fill costs ρ/20=E/10. Its degree cost per additional unit on U is ρ/2 because U is independent. For the root x the marginal cost on its fully selected color is

    ρ/4 + t∫_U W(x,v)dv = ρ/4 + t·3ρ/4 > ρ/2,

since |U|≤6/25<3/10. The strict inequality also holds on a positive-mass subset of color i. Formally the measurable row map z↦W(z,·) takes values in the separable space L¹. Almost every x belongs to the support of the row distribution conditional on its color. For any sufficiently small L¹ ball about its row the preimage in color i has positive mass, and integration on the now fixed U changes by at most the ball radius. Take x typical also for equitability and independence of its support neighborhood.

Move a sufficiently small positive mass from those fully selected vertices to the unused capacity on U. The first variation is strictly negative, and the quadratic remainder is bounded in absolute value by twice the square of the moved mass. This contradicts optimality. The uniform gap and the claimed density extension follow. The same conclusion even permits an approximately proper coloring. There exists ε>0 such that a triangle-free graph of density at most 1/5+ε with a five-part partition spanning in total at most εn² edges inside its parts has a sparse half. Otherwise a sequence with both errors tending to zero has a properly five-colored limit with β≥1/50 and density at most 1/5. The five-color bound forces density exactly 1/5, which the strict improvement excludes. The chromatic numbers of the finite graphs in this statement need not be bounded. The tolerances are existential. At finite error b=n⁻² times the number of monochromatic edges, deleting these edges, applying the five-color theorem and then restoring them gives the explicit bound β≤(E+4b)/5 as well.

The [finite arithmetic check](check_five_color_halves.py) compares the bounds with direct minimization on 800 unequal weighted color models. It also realizes the exchange on a triangle-free graph with vertices (i,x) for five colors i and x in the eight-cycle. Join two vertices exactly when their colors differ and their cycle coordinates are adjacent. Its order is 40 and its 160 edges give ρ=1/5. The construction starts at 32 edges, takes a full unit off the root and spreads it among six neighbors in three other colors, obtaining a fractional half costing 29 edges. Pairwise rounding yields a 20-vertex set with at most 29 edges.
