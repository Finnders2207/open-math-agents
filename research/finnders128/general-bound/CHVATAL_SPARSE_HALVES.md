# A sharp sparse half in every weighted Chvátal graph

Give the twelve vertices of the Chvátal graph arbitrary nonnegative real weights summing to one. There is a feasible subweight of mass one half with unordered edge cost at most 1/50. In particular every graph admitting a homomorphism to the Chvátal graph has floor(n/2) vertices spanning at most n²/50 edges.

In the twelve-vertex maximal triangle-free catalogue the Chvátal graph has index 5 among the twin-free hosts. To obtain the NetworkX labelling from the catalogue ordering, use the permutation

    0, 10, 11, 2, 3, 5, 7, 8, 4, 1, 9, 6.

The [identification checker](check_chvatal_labels.py) verifies all 66 pair adjacencies against the construction in the [NetworkX source](https://networkx.org/documentation/stable/_modules/networkx/generators/small.html#chvatal_graph). In the catalogue ordering, labels 0, 1, 5, 8 and 10 induce a pentagon. Giving each mass 1/5 attains the coefficient 1/50.

Use the independent-set bound when the maximum independent mass is at least 2/5. The complementary closed polytope has 428 vertices. An automorphism-reduced subdivision uses 365 distinct points and 54,548 representative simplices. The archived proof rebuilds the region and verifies the rational mixture on every leaf after subdivision. This covers the continuum of weights. [Razborov, Corollary 3.7](https://arxiv.org/pdf/2104.09406)

Extract erdos128_twelve_catalogue_host_5.zip and run the following with Python 3.10 or newer and assertions enabled.

    python3 check_named_host.py 5
