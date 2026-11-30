# Two twelve-vertex tests for the three-colourable case

For the sparse-half conjecture on three-colourable triangle-free graphs without an induced six-vertex path, it suffices to handle arbitrary weightings on two twelve-vertex graphs. In the Clebsch indexing of the [main proof](REGULAR_NO_SIX_PATH.md) these have masks 0x1ffe and 0x3ffc. Conversely both are three-colourable induced subgraphs of Clebsch, so both belong to the class, as do their blow-ups.

In the structural reduction, folding a dominated vertex leaves an induced subgraph and preserves three-colourability. Once in Clebsch, extend the support to any inclusion-maximal three-colourable induced subgraph, assigning zero weight to new positions. Enumerating the 150 support orbits gives three maximal types with masks 0x1fff, 0x3cff and 0x3ffc, and orbit sizes 160, 60 and 40. A colouring backtrack tests each support and each one-vertex extension. In 0x1fff the neighbours of label 0 are contained in the neighbours of label 12, so folding 0 into 12 gives 0x1ffe. The 0x3cff host maps to the eight-vertex Andrásfai graph and is already settled by its homomorphism theorem. The [exact checker](check_three_colour_clebsch.py) verifies the enumeration and the map. Together with the earlier [all weightings on at most eleven labels](https://github.com/Finnders2207/open-math-agents/blob/7335710212adf2d294dcda595af44f6457ed0242/research/finnders128/erdos128_eleven_complete.zip), this leaves only positive populations on all twelve vertices of either host.

The [complete proof for two joined six-cycles](JOINED_SIX_CYCLES.md) settles all weightings of 0x3ffc. Its certificate covers 61,113 representative simplices. The [complete three-colour theorem](THREE_COLOUR_P6_THEOREM.md) also covers all 46,411 regions of 0x1ffe and concludes this reduction.

## A half in two joined six-cycles

The 0x3ffc host consists of two six-cycles X and Y. In each cycle divide the vertices into its three antipodal pairs. Between cycles, join each X pair completely to the corresponding Y pair, with no other edges. The checker verifies these adjacencies. Let xᵢ and yᵢ be the respective pair masses, of total one over both cycles. Put Δ=Σ|xᵢ−yᵢ|. With arbitrary distributions inside each pair, **Δ=0 gives β≤1/64**. More generally, Δ≤7/320 gives the conjectured β≤1/50. Edges may be omitted.

First, on any weighted six-cycle of total mass M, two antipodal pairs together span at most M²/16 in edge mass, for some choice of the two pairs. To see this, normalize the two sides of the cycle's bipartition separately to probability vectors p,q on the three pair indices. If either side has zero mass the conclusion is immediate. The product of the two original side masses is at most M²/4. Between indices i and j the fraction of that product used by edges is pᵢqⱼ+pⱼqᵢ. Some such fraction is at most 1/4.

Here is a proof of the last assertion. By continuity take all pᵢ positive. Fix p and maximize the minimum t of the three fractions over q. Choose an optimal extreme point of the polytope q≥0, Σq=1, 0≤t≤pᵢqⱼ+pⱼqᵢ for all pairs. Its t is positive. If qᵢ=0 and the two fractions involving i both exceed 1/4, then qⱼ,qₖ>1/(4pᵢ), and the last fraction is at most

    (1−pᵢ) max(qⱼ,qₖ) ≤ (1−pᵢ)(1−1/(4pᵢ)) ≤ 1/4.

The last inequality is pᵢ+1/(4pᵢ)≥1. At an interior q all three constraints on t must be tight, since the polytope has three affine dimensions. Solving them gives qᵢ=t pᵢ(1−2pᵢ)/(2p₁p₂p₃), so every pᵢ<1/2. Summing and using

    1−2Σpᵢ²−8p₁p₂p₃ = (1−2p₁)(1−2p₂)(1−2p₃) ≥ 0

gives t≤1/4. The coefficient M²/16 in the six-cycle lemma is sharp. Take equal side totals, p=(1/2,1/2,0) and q=(0,1/2,1/2).

Now choose the lighter cycle, say X, whose mass is at most 1/2. Take the two X pairs given by the lemma and take the remaining pair from Y. No bridge is induced and the Y pair is independent. Thus the cost is at most 1/64. The selected mass differs from 1/2 by at most Δ/2, since replacing each selected pair mass by (xᵢ+yᵢ)/2 gives exactly 1/2. When Δ=0 this already proves the stronger conclusion. Otherwise trim excess, or fill a deficit at cost at most the maximum weighted degree times the added mass. We may assume every neighbourhood has mass at most 2/5, since otherwise the independence theorem supplies a sparse half. Hence β≤1/64+Δ/5, giving β≤1/50 for Δ≤7/320.

## Arbitrary pair totals with equal weights at opposite vertices

Suppose each antipodal pair divides its mass equally between its two members. The three xᵢ and three yᵢ can now be arbitrary, including zero. Then β≤1/50. If the largest independent mass is at most 2/5, the following elementary argument gives β≤961/51200.

Put tᵢ=xᵢ+yᵢ and B=Σxᵢyᵢ. For i≠j, the union of pair i from X and pair j from Y is independent. Adding the bounds xᵢ+yⱼ≤2/5 and xⱼ+yᵢ≤2/5 leaves tₖ≥1/5 for the third index. Choosing one bipartition class in each cycle selects exactly half and costs B/4, since it takes exactly half of every pair.

Let c=9/80. If mᵢ=min(xᵢ,yᵢ)≤c for every i, then mᵢ(tᵢ−mᵢ)≤c(tᵢ−c)+(c−1/10)². When tᵢ≥2c, the quadratic is increasing up to c. Otherwise its maximum tᵢ²/4 differs from c(tᵢ−c) by (c−tᵢ/2)²≤(c−1/10)². Hence B≤c(1−3c)+3(c−1/10)²=3/40, giving β≤3/160.

Otherwise some column k has both masses at least c. Consider the union of pair k from X and the other two pairs from Y, and its complement. Use whichever has mass at least half. Let z≥c be the isolated pair's mass and v the larger of the other two pair masses. Fill from the isolated pair and the larger pair first. Any remaining deficit is (1/2−z−v)₊. Each unit of the smaller pair costs v/2, because its adjacent class in the larger pair has exactly half the mass v. For z≤1/2 the cost is at most (1/2−z)²/8≤961/51200. A larger z gives an independent half. Independent mass above 2/5 is already covered by Razborov. This proves the assertion.

The [translation certificate](CLEBSCH_TRANSLATIONS.md) strengthens this elementary estimate. The two-cycle host is obtained by deleting a column from each layer of the sixteen-label crown model. For pair masses divided equally between their two vertices, the exact universal bound is 1/54, attained already on the two-cycle host.

## Arbitrary weights on one entire six-cycle

The conjecture also holds if the six labels of X have equal masses and all six masses on Y are arbitrary. Write X,Y for the cycle masses and a=X/3 for an antipodal pair mass in the first cycle. One bipartition class of the first cycle and half the second cycle taken from a single bipartition class together cost XY/12. This suffices whenever X≤2/5 or X≥3/5. Assume 2/5≤X≤3/5 below.

If some yₖ+2a≥1/2, take pair k from Y and the other two pairs from X. Its isolated pair has mass z=yₖ≥1/2−2a≥1/10. Filling the isolated pair and then one whole X pair before the other costs at most (1/2−z)²/8≤1/50, as above (a pair of mass at least half by itself gives zero).

In the remaining case every complementary choice, with two Y pairs and the remaining X pair, has sufficient total mass. The three Y pairs have signed imbalances given by their mass on one bipartition class minus their mass on the other. Choose two whose imbalances have the same weak sign. Their matching edge mass is at most uv/2, where u≤v are their pair totals, because it equals half the product of their totals minus half the product of their imbalances. Fill the isolated X pair and the larger Y pair first, then use a constant fraction of the smaller Y pair if necessary. The resulting cost is at most v(1/2−a−v)₊/2≤(1/2−a)²/8≤1/50, since a≥1/10. This argument imposes no symmetry on the weights in the second six-cycle.

The same two-pair choice works with both cycles split arbitrarily internally if xᵢ=X/3 and yᵢ=Y/3 for every column and the heavier cycle has mass X≤18/25. Choose the same-weak-sign pair in that heavier cycle. Both selected pair masses are X/3, the isolated mass is Y/3, and the raw side has mass (1+X)/3≥1/2. After the isolated pair and one whole X pair, only 1/6 remains, for cost at most X/36≤1/50.

## Equal column totals with completely arbitrary splits

Assume xᵢ=X/3 and yᵢ=Y/3 for all three columns, and exchange the cycles so X≥Y. Within each pair its two members can have any nonnegative masses adding to its total. Then

    β ≤ min(X/36, XY/12) ≤ 1/54.

The second trial is the two-bipartite-parts construction with crossing proportion 1/3. For the first, take two X pairs whose signed imbalances have the same weak sign and the remaining Y pair. Their raw mass is (1+X)/3≥1/2. Take the whole Y pair, one entire X pair and then enough of the other X pair in constant proportion to add the remaining 1/6. The matching edge mass between the two X pairs is at most (X/3)²/2, giving X/36. On [1/2,2/3] use X/36; on [2/3,1] use X(1−X)/12, which decreases there. Equality therefore requires X=2/3. [Bipartite-parts argument](TWO_BIPARTITE_PARTS.md)

At X=2/3, equality also requires that each of the three X pairs split evenly. If two imbalances have strictly the same sign the matching mass in the preceding trial is strictly smaller. Otherwise, if any imbalance is nonzero there is also a zero imbalance. Take the nonzero pair in full and the balanced pair partially. Transfer some of the partial occupancy inside the balanced pair to its member with the smaller neighbour mass. Both members have positive slack since the fill fraction is 3/4. This strictly improves the half.

There is an exact formula for the remaining light-cycle splits, which includes asymmetric equality cases. Work in units with total mass 18: every heavy label has capacity two and light pair i has capacities 1+hᵢ and 1−hᵢ, where −1≤hᵢ≤1. Then the minimum edge cost of mass nine is

    6 − 2 max(0, h₁h₂, h₁h₃, h₂h₃).

To obtain the normalized minimum divide by 18². Consequently the exact coefficient 1/54 occurs precisely when the heavy labels all have mass two in these units and there are at most one strictly positive and at most one strictly negative light imbalance, with exchange of layers and relabelling permitted. Two light pairs can therefore be unbalanced at the extremum.

Permute columns and, if necessary, reverse the light signs in all three columns to arrange h₁≥h₂≥h₃ and h₂≥0. Then h₁h₂ is the largest of the four products in the formula. For the upper bound take the full light pairs 1 and 2 and the full heavy pair 3. They have mass eight and span 2−2h₁h₂ edges. One unit from a heavy label of column 1 completes the half and adds four edges.

For the lower bound an optimum has at most one partially occupied label by concavity along a two-label transfer. Fix a mask of full labels and a candidate partial label. Its residual occupancy is an affine function of the three imbalances. Intersect the ordered parameter region with the two constraints that this occupancy lies between zero and the label capacity. On that polytope subtract 6−2h₁h₂ from the cost of the profile. This is a quadratic polynomial. The checker constructs every vertex as an intersection of three independent supporting planes, using homogeneous integer coordinates. It evaluates the symmetric bilinear form of the homogenized difference at every pair of polytope vertices. All values are nonnegative, so every convex combination has nonnegative quadratic difference. There are 12,310 feasible mask-and-pivot domains, including lower-dimensional ones. All tests use integer arithmetic. [Exact formula checker](check_two_cycle_splits.py)

The other twelve-vertex host, 0x1ffe, is Petersen with two additional independent vertices joined to two distinct four-stars. When all Petersen labels have equal capacities, the exact minimum is known for every pair of additional capacities; the same proof gives an explicit tolerance for unequal Petersen weights. [Exact two-spoke solution](CLEBSCH_PETERSEN_SHELL.md)

## Limitation of using only halves inside a coordinate side

Each side of each of the five coordinate cuts induces four disjoint matching edges on its labels. A sparse half need not fit inside any one of these ten sides. On the twelve labels of 0x1ffe in increasing order, take masses

    90, 308, 1268, 85, 1124, 355, 284, 1443, 1, 76, 1080, 1464.

The total is 7,578 and the maximum independent mass is 3,031, below two fifths of the total. The goal on a half is at most 1,148,521.68 edges. The best half contained in a coordinate side costs 1,148,561, whereas the actual minimum is 910,050. To compute the constrained value, in each matching edge fill the heavier endpoint before its partner. At any fixed selected mass in the pair this minimizes the product. All heavier endpoints are free, and the remaining capacities can be used in increasing order of their partner's mass. The checker applies that rule on all ten sides and independently enumerates the unrestricted minimum. [Exact obstruction check](check_two_spokes.py)
