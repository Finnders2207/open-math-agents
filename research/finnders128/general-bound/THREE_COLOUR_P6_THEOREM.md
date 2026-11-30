# The Erdős sparse-half bound for three-colourable graphs without an induced six-vertex path

Every three-colourable triangle-free graph with no induced path on six vertices has a set of floor(n/2) vertices spanning at most n²/50 edges. No regularity or minimum-degree hypothesis is needed. More generally the same conclusion holds for every triangle-free graph avoiding both an induced six-vertex path and the [twelve-vertex extension of the Grötzsch graph](CLEBSCH_FOUR_COLOUR_OBSTRUCTION.md). The conclusion transfers to graphs admitting a homomorphism to any of these hosts. The coefficient is sharp on balanced pentagon blow-ups.

## Reduction to the two finite calculations

It suffices to prove the fractional assertion for arbitrary nonnegative class weights of total mass one. A half in a homomorphic image pulls back by using the same inclusion fraction at each preimage, with no increase in edge cost. Rounding between two partially occupied vertices until at most one remains fractional, and dropping any final fraction, gives the ordinary floor-sized half. Components can be handled separately: taking half of each yields a total cost bounded by the target times the sum of squared component masses, which is at most one.

Whenever one vertex's open neighbourhood is contained in another's, fold the former onto the latter. The result is an induced subgraph and receives a homomorphism from the original graph. Apply the structure theorem of Chudnovsky, Seymour, Spirkl and Zhong to the connected reduced host. In the case of a nontrivial simplicial homogeneous pair the two sides' exterior adjacency relations imply another neighbourhood containment, as shown in the [reduction proof](REGULAR_NO_SIX_PATH.md). The climbable outcome is covered by the [arbitrary-weight climbable proof](CLIMBABLE_SPARSE_HALVES.md). The V₈-expansions map to the eight-vertex Andrásfai graph and its sparse-half theorem applies. This leaves only induced subgraphs of the Clebsch graph. [Structure theorem, Theorem 1.1](https://web.math.princeton.edu/~pds/papers/P6/paper.pdf) · [Andrásfai sparse-half theorem](https://arxiv.org/abs/1609.05712)

Represent Clebsch by the sixteen even five-bit strings, adjacent at Hamming distance four. The inclusion-maximal three-colourable supports have three symmetry types. One maps to the eight-vertex Andrásfai graph. A dominated-vertex fold in a second leaves twelve-label support 0x1ffe, which consists of a Petersen graph and two additional independent vertices. The third is support 0x3ffc, the two joined six-cycles. The [support enumeration](check_three_colour_clebsch.py) reconstructs these cases. For the extension to four colours with the specified twelve-vertex induced subgraph forbidden, the [second enumeration](check_clebsch_obstruction.py) leaves only the Grötzsch graph, covered by its [eleven-vertex proof and equality certificate](GROTZSCH_HALVES_EQUALITY.md).

## Continuous coverage

For each twelve-label host use Razborov's independent-set bound whenever the largest independent mass is at least 2/5. On the complementary closed polytope the verifier reconstructs all extreme points and the simplicial cover modulo automorphisms. Each leaf gives a rational mixture of feasible halves, interpolated over its simplex. All coefficients of the appropriately homogenized expected cost minus 1/50 are nonpositive. This proves the result for the entire simplex, including all boundary weights. Splitting nodes partition a simplex into its two pieces along an edge midpoint. [Razborov, Corollary 3.7](https://arxiv.org/pdf/2104.09406)

| Clebsch support | Initial representative simplices | Bisections | Quadratic leaves | Cubic leaves | Quartic leaves |
|---|---:|---:|---:|---:|---:|
| Petersen with two additional vertices, 0x1ffe | 46,411 | 19,041 | 43,714 | 21,738 | 0 |
| Two joined six-cycles, 0x3ffc | 61,113 | 10,656 | 58,268 | 13,501 | 0 |

Extract erdos128_three_colour_p6_free.zip and run the following with Python 3.10 or newer and assertions enabled.

    python3 check_three_colour_clebsch.py
    python3 check_clebsch_obstruction.py
    python3 check12.py 1ffe certificate-1ffe-full.zip
    python3 check12.py 3ffc certificate-3ffc-full.zip

Both twelve-label runs must report COMPLETE, giving 107,524 initial representative simplices in total. The Grötzsch replay is separately available in erdos128_grotzsch_equality.zip.
