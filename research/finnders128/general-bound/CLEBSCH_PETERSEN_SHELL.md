# A sharp bound around a Petersen subgraph of Clebsch

Fix a vertex of the Clebsch graph. Its five neighbours form an independent set, and its ten other vertices induce a Petersen graph. Give the ten Petersen labels equal masses. The selected vertex and each of its five neighbours can have any nonnegative masses. Normalize the total to one and let q be the total mass of those six exceptional labels. The minimum fractional half edge cost satisfies

    β ≤ 1/50 − (3533/494900) q.                                  (1)

The coefficient of q is best possible. Equality occurs precisely at the uniform Petersen graph and at a second weighting. In units of total mass 392, the latter has mass 19 on each Petersen label, 29 on each neighbour and 57 on the central vertex. Its minimum on 196 units is exactly 2,508 edges. The finite blow-up with those integer class sizes attains that value. Deleting edges in a graph mapped to this template preserves the upper bound, and rounding gives an ordinary set of floor(n/2) vertices.

## Why unequal neighbours are easier

Here is a general fact about vertex weights. Let U be a set of k labels. Suppose every permutation of U extends to an automorphism of the host preserving the capacities outside U. Then, at any prescribed selection mass, replacing the capacities on U by a vector that majorizes them can only decrease the minimum edge cost. Majorization means the total is unchanged and the sum of the j largest capacities increases or stays equal for each j. In particular equal capacities are worst at fixed total.

Fix an optimal selection for the original vector. The group hypothesis makes U either independent or a clique. For each position in U compute the cost of its edges to the selected exterior, per unit added at that position. Transport the exterior selection by an automorphism so these marginal costs increase as the new capacities decrease. Preserve the total mass selected in U and fill its positions greedily in this order. The first j positions now contain the smaller of that total and the j largest new capacities summed. This is at least the mass on the j largest originally selected positions. Sorting the old selected masses against increasing costs already minimizes their scalar product over permutations. Summation by parts shows that the new choice costs at most this much. In the clique case the internal cost is half the squared total minus half the sum of squares of the occupancies. The new occupancy vector majorizes the old, so this internal cost also decreases or stays equal. Exterior cost is preserved. This proves the comparison, including arbitrary ties and zero capacities.

Represent Clebsch by the even subsets of a five-element set, adjacent at symmetric difference four. The central vertex is the empty set. Its neighbours are the five complements of singletons, called spokes here. The Petersen vertices are the ten two-element sets. A spoke indexed by i sees the pairs containing i, and two pair labels are adjacent if they are disjoint. Every permutation of the five symbols preserves equal capacities on the Petersen labels. The comparison reduces (1) to weights p on each pair, s on each spoke and r on the centre.

## Certificate with three parameters

Write N=10p+5s+r and Q=5s+r. In the plane N=1 start with the triangle p,s,r≥0. Subdivide it into polygons and triangles. Each terminal region specifies a set of fully selected labels and one additional label to take in exactly the amount needed for a half. The selection is affine in p,s,r throughout that region. Feasibility at its vertices implies feasibility everywhere in it. The difference between N²/50−(3533/494900)NQ and the edge cost is homogeneous quadratic. Nonnegative values of its symmetric bilinear form on every pair of vertex rays prove nonnegativity on the full cone over that region.

The verifier reconstructs all 51 terminal regions from the triangle, checks each half directly against the Clebsch adjacency definition, and uses 13 distinct profiles. The only vertex rays attaining equality are (1,0,0) and (19,29,57), in the order (p,s,r). The verifier also checks strictness of the mixed coefficient if a region contains both. To see that the second ray actually attains equality, transfer mass between two partly filled labels until one reaches an endpoint. Edge cost is affine or concave along the transfer. Thus an optimum has at most one partial label. Enumerating the full masks and possible final labels gives exactly 2,508, while enumerating Petersen five-sets gives its minimum of two edges. [Integer verifier](check_petersen_shell.py) · [Subdivision certificate](petersen_shell_certificate.json)

At the second ray an unequal split among the five spokes strictly improves the bound. Choose the least massive spoke to have index i. Take the four pair labels containing i in full. They are independent, and require another 120 units to reach 196. The spoke i costs 76 per unit and each other spoke costs 19. When the spokes are all 29 the other four supply 116 units and the remaining four cost 76 each. Any unequal split of the 145 units gives strictly more than 116 outside the least massive spoke. It strictly reduces the total cost. This establishes the equality statement for the original arbitrary spoke weights.

## Two arbitrary spokes on a uniform Petersen graph

The twelve-label host 0x1ffe consists of Petersen and two of its spokes. Explicitly, in the indexing of the three-colour reduction, labels 6 and 10 are the spokes and the other ten induce Petersen. Their Petersen neighbourhoods are distinct four-stars. [Host indexing](THREE_COLOUR_CLEBSCH.md)

Let the ten Petersen capacities be p and let the two spoke capacities be a≥b≥0. Put t=a+b. For a half of the total 10p+t, the **exact unnormalized minimum** is

| Range | Minimum edge cost |
|---|---|
| 0≤t≤2p | p(2p−(a−b)/2) |
| 2p≤t≤4p | (p+b)(2p−t/2) |
| t≥4p | 0 |

For the first range take all of the heavier spoke. The six pair labels avoiding its symbol induce three disjoint edges. Take one endpoint of each in full. Add mass 2p−(a−b)/2 from their partners at cost p per unit. For the second range take both spokes and the three pairs among the remaining three symbols. These five labels are independent. From pairs containing the lighter spoke's symbol and one of the remaining three symbols, take another 2p−t/2. These labels are independent of each other and each sees exactly one selected pair and the lighter spoke. In the last range the five independent labels already hold half. The formulas agree on the boundaries.

For the lower bound it suffices again to consider full masks and one pivot. Feasibility, the order a≥b and the restrictions on t define polyhedral cones in (p,a,b). On each cone subtract the asserted quadratic from the actual cost. All symmetric mixed coefficients on pairs of extreme rays are nonnegative in all 31,056 nonempty profile regions of the first two ranges. The standalone checker obtains the rays by intersecting boundary planes and checks these inequalities with integers. [Two-spoke verifier](check_two_spokes.py)

## Transfer to unequal Petersen populations

Put x=1−q and let d be half the sum, over the ten Petersen labels, of the absolute deviations of their actual masses from x/10. Keep the centre and spokes as given. Let E be the normalized number of edges outside allowed label pairs in a triangle-free graph. A sufficient condition for the original graph to have a sparse half is

    E + (8/25)d ≤ (3533/494900)q.

Indeed clipping the reference half to actual capacities loses at most d mass, and its cost is at most the reference value plus E. The core completion bound then gives the conclusion. For the two-spoke host the exact table gives the stronger allowance 1/50 minus the tabulated cost in total-mass-one units. In particular that cost is at most x²/50: the first expression is at most 2p², and throughout the second range the second expression differs from the first by b(p−t/2)≤0. Thus E=0 and d≤(1−x²)/16 suffice even for unequal Petersen populations on this twelve-vertex host. [Core completion inequality](CLEBSCH_TRANSLATIONS.md)

## Arbitrary edges outside a Petersen subgraph

There is also a direct result for triangle-free graphs without a Clebsch homomorphism assumption. Suppose a fraction 1−q of the vertices splits into ten equal classes indexed by the pairs on five symbols. Within this core, edges may occur only between disjoint pairs. Call an outside vertex good if, for some symbol i, every core class it sees contains i. Outside vertices may have arbitrary edges to one another. Write b for the fraction of all vertices which are outside and fail the good-vertex condition. Then

    2q+b ≤ 1/2  implies  β ≤ [2−q+2b−4qb+b²]/100.             (2)

In particular all-good outside vertices of total mass q≤1/4 give β≤1/50−q/100. Even if only half the outside vertices are good, q≤1/5 suffices for the conjecture. When every permitted rectangle of the core is complete, triangle-freeness guarantees that a vertex's core labels pairwise intersect. Such a family either shares a symbol or consists of the three edges of a triangle. Thus the only possible bad vertices in that case have precisely those three core labels.

Assign each good vertex to a witnessing symbol. Some symbol receives mass at least (q−b)/5. Take exactly z=(q−b)/5 from its assigned vertices, using a uniform fraction if necessary. This selection sees none of the six core labels avoiding the symbol. Those six labels induce at most three independent edges in the template, and each label has mass p=(1−q)/10. Choose one endpoint of each edge in full, then take the remaining 1/2−z−3p from the three opposite endpoints. The remaining amount is nonnegative. It fits since 6p+z≥1/2 is exactly the assumed size condition. Each additional unit costs at most p inside the core. The chosen exterior has edge mass at most z²/4 by the triangle-free Mantel bound, also for fractional occupancy by balanced blow-up and continuity. We obtain β≤p(1/2−z−3p)+z²/4, which expands to (2). Missing core edges can only help.

More generally the same construction works with any z≤1/2 available in a single good group if 6p+z≥1/2, with cost at most p[1/2−z−3p]₊+z²/4. If the positive part vanishes, simply trim the three independent endpoint classes to the required mass.
