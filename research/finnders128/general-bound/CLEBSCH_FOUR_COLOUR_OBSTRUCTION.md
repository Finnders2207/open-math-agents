# A twelve-vertex obstruction in the four-chromatic case

Define H on twelve vertices. Start with a pentagon v₀,…,v₄. Add five independent vertices uᵢ, each adjacent to v_(i−1) and v_(i+1), and an apex adjacent to all uᵢ. These eleven vertices form the Grötzsch graph. Add one final vertex adjacent to exactly u₀, u₁ and v₃.

If a connected triangle-free graph with no induced six-vertex path has no induced H, it maps either to a three-colourable triangle-free graph with no induced six-vertex path or to the eleven-vertex Grötzsch graph. This applies in particular to four-chromatic input graphs, for which the Grötzsch alternative is forced. Thus the sharp sparse-half bound holds throughout this four-chromatic H-free class, as well as for graphs mapping to its members. The 11-vertex weighted certificate proves the Grötzsch case. [Eleven-vertex certificate](https://github.com/Finnders2207/open-math-agents/blob/7335710212adf2d294dcda595af44f6457ed0242/research/finnders128/erdos128_eleven_complete.zip)

Repeatedly fold a vertex with neighbourhood contained in another vertex's neighbourhood into that vertex. This preserves a homomorphism from the original graph, and the resulting graph is induced, so it still excludes H. Apply the [structural reduction](REGULAR_NO_SIX_PATH.md). The climbable graphs are three-colourable (two colours on the original bipartition and the third on subdivision vertices), and the V₈-expansions map to the three-colourable V₈. The simplicial homogeneous pair alternative is excluded by neighbourhood incomparability. The remaining case is an induced Clebsch support. [Chudnovsky, Seymour, Spirkl and Zhong, Theorem 1.1](https://web.math.princeton.edu/~pds/papers/P6/paper.pdf)

In the standard even-bitstring labelling, H has mask 0x3def and the Grötzsch graph has mask 0x3ded. Exhausting the 150 support orbits leaves eight non-three-colourable supports with pairwise incomparable neighbourhoods. Their respective numbers of copies of H in its orbit are as follows.

| Support | 3ded | 3def | 3dff | 3ffd | 3fff | 7eff | 7fff | ffff |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Copies | 0 | 1 | 4 | 6 | 18 | 36 | 120 | 480 |

The enumeration constructs all 480 images of H by coordinate permutations and even translations and tests their inclusion. The only remaining support is the Grötzsch graph itself. The [exact checker](check_clebsch_obstruction.py) also identifies the adjacencies of H with the above description. The argument for a disconnected graph applies separately to each component.
