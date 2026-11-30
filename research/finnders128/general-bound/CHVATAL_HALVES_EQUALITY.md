# Equality and stability on the Chvátal graph

The only weighted Chvátal blow-ups attaining fractional half cost 1/50 are complete balanced pentagon blow-ups. The same assertion holds for all graphs mapping to the Chvátal graph. Furthermore, some ε>0 permits adding at most εn² edges to any such graph while preserving the sparse-half conclusion whenever the resulting graph remains triangle-free.

The [Chvátal certificate](CHVATAL_SPARSE_HALVES.md) covers 54,548 representative simplices. Its 124,917 terminal pieces yield 1,891 distinct candidate zero faces with no common independent set of mass 2/5. These faces have 1,600 automorphism orbits. Exactly 1,611 supplementary rational records suffice to prove that every actual equality point has independent mass at least 2/5. The checker follows the [zero-face verification](JOINED_SIX_CYCLES_EQUALITY.md), rebuilding all regions and checking every extra record. The [independence endpoint theorem](INDEPENDENCE_NEAR_TWO_FIFTHS.md) leaves a balanced pentagon or Petersen. A Chvátal graph has 24 edges and is four-regular. Deleting two vertices leaves 16 or 17 edges, so none of its ten-vertex induced subgraphs can be a Petersen graph with its 15 edges. The positive support of an extremal completion is therefore a balanced pentagon blow-up. Each permitted edge occurs in a positive fraction of the optimal pentagon trials; deleting any positive mass of such edges makes the bound strict.

Compactness of the simplex of twelve class weights and the [large sparse set lemma](APPROXIMATE_THREE_COLOURS.md) now give the edit tolerance by the same argument as for the joined six-cycles. Any sequence of completed host blow-ups tending to equality has an independent class set of mass 2/5−o(1). Its preimage spans o(n²) edges in a perturbation using o(n²) edits.

Extract erdos128_chvatal_equality.zip and place generic-0-5.json.gz from erdos128_twelve_catalogue_host_5.zip alongside it. Run with Python 3.10 or newer and assertions enabled.

    python3 catalogue_equality.py generic-0-5.json.gz strict-chvatal.zip
