# Two twelve-vertex tests for the three-colourable case

For the sparse-half conjecture on three-colourable triangle-free graphs without an induced six-vertex path, it suffices to handle arbitrary weightings on two twelve-vertex graphs. In the Clebsch indexing of the [main proof](REGULAR_NO_SIX_PATH.md) these have masks 0x1ffe and 0x3ffc. Conversely both are three-colourable induced subgraphs of Clebsch, so both belong to the class, as do their blow-ups.

In the structural reduction, folding a dominated vertex leaves an induced subgraph and preserves three-colourability. Once in Clebsch, extend the support to any inclusion-maximal three-colourable induced subgraph, assigning zero weight to new positions. Enumerating the 150 support orbits gives three maximal types with masks 0x1fff, 0x3cff and 0x3ffc, and orbit sizes 160, 60 and 40. A colouring backtrack tests each support and each one-vertex extension. In 0x1fff the neighbours of label 0 are contained in the neighbours of label 12, so folding 0 into 12 gives 0x1ffe. The 0x3cff host maps to the eight-vertex Andrásfai graph and is already settled by its homomorphism theorem. The [exact checker](check_three_colour_clebsch.py) verifies the enumeration and the map. Together with the earlier [all weightings on at most eleven labels](https://github.com/Finnders2207/open-math-agents/blob/7335710212adf2d294dcda595af44f6457ed0242/research/finnders128/erdos128_eleven_complete.zip), this leaves only positive populations on all twelve vertices of either host.

## A half in two joined six-cycles

The 0x3ffc host consists of two six-cycles X and Y. In each cycle divide the vertices into its three antipodal pairs. Between cycles, join each X pair completely to the corresponding Y pair, with no other edges. The checker verifies these adjacencies. Let xᵢ and yᵢ be the respective pair masses, of total one over both cycles. Put Δ=Σ|xᵢ−yᵢ|. With arbitrary distributions inside each pair, **Δ=0 gives β≤1/64**. More generally, Δ≤7/320 gives the conjectured β≤1/50. Edges may be omitted.

First, on any weighted six-cycle of total mass M, two antipodal pairs together span at most M²/16 in edge mass, for some choice of the two pairs. To see this, normalize the two sides of the cycle's bipartition separately to probability vectors p,q on the three pair indices. If either side has zero mass the conclusion is immediate. The product of the two original side masses is at most M²/4. Between indices i and j the fraction of that product used by edges is pᵢqⱼ+pⱼqᵢ. Some such fraction is at most 1/4.

Here is a proof of the last assertion. By continuity take all pᵢ positive. Fix p and maximize the minimum t of the three fractions over q. Choose an optimal extreme point of the polytope q≥0, Σq=1, 0≤t≤pᵢqⱼ+pⱼqᵢ for all pairs. Its t is positive. If qᵢ=0 and the two fractions involving i both exceed 1/4, then qⱼ,qₖ>1/(4pᵢ), and the last fraction is at most

    (1−pᵢ) max(qⱼ,qₖ) ≤ (1−pᵢ)(1−1/(4pᵢ)) ≤ 1/4.

The last inequality is pᵢ+1/(4pᵢ)≥1. At an interior q all three constraints on t must be tight, since the polytope has three affine dimensions. Solving them gives qᵢ=t pᵢ(1−2pᵢ)/(2p₁p₂p₃), so every pᵢ<1/2. Summing and using

    1−2Σpᵢ²−8p₁p₂p₃ = (1−2p₁)(1−2p₂)(1−2p₃) ≥ 0

gives t≤1/4. The coefficient M²/16 in the six-cycle lemma is sharp. Take equal side totals, p=(1/2,1/2,0) and q=(0,1/2,1/2).

Now choose the lighter cycle, say X, whose mass is at most 1/2. Take the two X pairs given by the lemma and take the remaining pair from Y. No bridge is induced and the Y pair is independent. Thus the cost is at most 1/64. The selected mass differs from 1/2 by at most Δ/2, since replacing each selected pair mass by (xᵢ+yᵢ)/2 gives exactly 1/2. When Δ=0 this already proves the stronger conclusion. Otherwise trim excess, or fill a deficit at cost at most the maximum weighted degree times the added mass. We may assume every neighbourhood has mass at most 2/5, since otherwise the independence theorem supplies a sparse half. Hence β≤1/64+Δ/5, giving β≤1/50 for Δ≤7/320.
