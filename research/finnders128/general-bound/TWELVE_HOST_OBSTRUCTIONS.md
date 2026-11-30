# Nineteen remaining triangle-free hosts on twelve vertices

Let G admit a homomorphism to a triangle-free graph H on at most twelve vertices. Then G has a set of floor(n/2) vertices spanning at most n²/50 edges whenever H has maximum degree at most four, minimum degree at least four, at most twenty edges, or at least twenty-five edges. The degree and edge conditions refer to the unweighted host H. Class populations in G are arbitrary and any template edges may be omitted. The conclusion also holds when H excludes either K₅ or K₃,₃ as a minor. In particular it holds for arbitrary weights on every planar triangle-free host of order at most twelve.

More precisely, only nineteen isomorphism classes of H remain outside the following proof. All have twelve vertices. In order of edge counts 21 through 24 there are respectively 4, 8, 5 and 2 classes. Every one contains one of four 21-edge graphs as a spanning subgraph. These are necessary conditions for a counterexample. No counterexample is known among the nineteen.

## The new 25-edge host

Among the eight twin-free maximal triangle-free hosts of order twelve, exactly one has 25 edges. It is index 7 in the earlier catalogue. Its ordered adjacency masks are

    3840, 3712, 3392, 3264, 2848, 1232, 556, 298, 149, 83, 47, 31.

The full arbitrary-weight certificate reconstructs 28,033 representative simplices using 233 distinct points and verifies 113,293 further splits. The terminal mixtures comprise 23,138 quadratic, 118,177 cubic and eleven quartic certificates. This proves the sharp bound 1/50 on the entire host, including all its spanning subgraphs. Extract the [portable proof](../erdos128_twelve_catalogue_host_7.zip) and run `python3 check_named_host.py 7` with assertions enabled. The remaining maximal hosts already certified have indices 0, 1, 2, 5 and 6. [Previous results on twelve-vertex hosts](REGULAR_TWELVE_HOSTS.md)

## Exhausting the subgraphs

Extend H to a maximal triangle-free graph on the same vertices. A pair of equal open neighbourhoods can be identified, leaving at most eleven labels, already certified. The twelve-vertex catalogue has 147 maximal graphs up to isomorphism and eight survive this twin reduction. Among them only indices 5, 6 and 7 have minimum degree at least four, and none has more than 25 edges. [Order-eleven proof and certified maximal catalogue](../erdos128_eleven_complete.zip)

For the two remaining maximal graphs, indices 3 and 4, descend recursively by deleting one edge. Stop a branch when its graph embeds as a spanning subgraph in one of the six certified targets, or when two vertices can be identified leaving a triangle-free eleven-vertex target. Both tests remain sufficient after further edge deletions. Two distinct vertices can be identified in this fashion exactly when they are nonadjacent and there is no edge between their open neighbourhoods. These conditions prevent a loop and a triangle in the quotient. Any homomorphism to a smaller triangle-free graph must identify such a pair.

Before taking isomorphism classes, the search retains 9, 15, 7 and 1 labelled subgraphs at sizes 21 through 24 from index 3, and 6, 11, 6 and 1 from index 4. Equal edge count converts spanning injective containment into isomorphism. Removing duplicates across both searches gives the nineteen classes above. Each minimal graph has maximum degree five, so any host with maximum degree at most four is covered. All hosts of order at most eleven were already covered.

The [enumeration checker](check_twelve_obstruction_edges.py) prints adjacency masks for the four minimal graphs. Run it with the catalogue extracted from the order-eleven proof.

    python3 check_twelve_obstruction_edges.py erdos128_twelve_catalog_and_patterns.json.gz


Each of the four minimal graphs contains **both** K₅ and K₃,₃ as minors. For each target the checker supplies disjoint connected vertex sets, one per target vertex, and verifies an edge between the corresponding sets for every required adjacency. These witnesses persist in every spanning supergraph. Excluding either minor therefore suffices, and in particular every planar host in the stated order range is covered.
