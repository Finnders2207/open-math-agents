# Sparse halves on hosts with few branching vertices or few independent cycles

Let H be a triangle-free graph. In each connected component remove leaves repeatedly and discard isolated vertices. Call the result its 2-core. A branching vertex has degree at least three in this core. Every graph G admitting a homomorphism to H has a floor-sized half spanning at most n²/50 edges under any of the following hypotheses, which may be chosen separately for each component.

- The core has at most six branching vertices.
- The component has cycle rank at most five. For a connected component this rank is the number of edges minus the number of vertices plus one.
- The branching vertices form an independent set, of any size. In particular the result holds for arbitrary subdivisions of multigraphs in which every edge is subdivided at least once and the resulting simple graph is triangle-free.

All populations in the fibres of the homomorphism are unrestricted. Trees map to a pentagon. A component which is a cycle maps to a pentagon if it is odd and to an edge if it is even. Leaf attachments extend any map to a host with no isolated vertices. Componentwise fractional halves combine since the sum of squared component masses is at most the square of the total mass.

## Extending a map over all chains

In a core with a branching vertex, split the edges into maximal paths whose internal vertices have degree two. The endpoints are branching vertices and may coincide for a cycle attached at one branch. Let F be the graph of edges joining two branching vertices directly. Use a triangle-free target T in which each nonadjacent distinct pair has a common neighbour, each distinct pair has a walk of length three, and the minimum degree is at least two. Any two labels a,b then have a walk of length four: choose a neighbour of a different from b, and use its length-three walk to b. Walks of all greater lengths follow by induction.

An injective induced embedding of F into T now extends across the whole core. Chains of length two cannot join vertices adjacent in F, by triangle-freeness. Chains of length three have distinct endpoints. Each has the required walk, and longer chains can join arbitrary labels. In fact it is enough for the map to preserve the edges of F and preserve nonadjacency for the pairs joined by a two-edge chain. All other nonedges of F can become edges.

For k≥2 the Andrásfai graph A_k has labels modulo 3k−1, with cyclic differences k through 2k−1 as edges. Its neighbourhoods are distinct cyclic intervals of length k. Nonadjacent pairs have overlapping neighbourhoods, so the graph is maximal triangle-free. In any twin-free maximal triangle-free graph, two distinct nonadjacent vertices u,v have a three-edge path: choose x in N(u) outside N(v), using incomparable neighbourhoods. Maximality gives x and v a common neighbour. Neighbourhood inclusion in a maximal triangle-free graph forces equality, since a neighbour of one outside the other's neighbourhood could have no common neighbour with the latter. Adjacent pairs admit a three-step backtrack. Thus these targets satisfy the walk conditions. Any k consecutive labels of A_k form an independent set, so arbitrarily many independent branching vertices embed by taking k large enough. The desired sparse halves on graphs mapping to A_k follow from [Bedenknecht, Mota, Reiher and Schacht](https://arxiv.org/abs/1609.05712).

## Six branching vertices

Use three targets: A₇ and the [first](../erdos128_first_generic_twelve.zip) and [second](../erdos128_second_generic_twelve.zip) certified generic twelve-vertex hosts. Their indices are 0 and 1 among the twin-free maximal graphs. The [exact checker](check_branch_vertex_halves.py) verifies the walk conditions on all pairs and an induced embedding for each of the 38 triangle-free graphs on six vertices. For fewer vertices pad F by isolates.

## Five independent cycles

If the core has b branching vertices and cycle rank r then the sum of degree minus two on the branching vertices is 2r−2. Hence b≤2r−2. For r≤5 there are at most eight. If b=8 the core is subcubic, covered for arbitrary weights by the [subcubic-host theorem](../erdos128_subcubic.zip). For b=7 there is at most one vertex of degree four and all other degrees are three. There are at most eleven chains, by summing the seven degrees and dividing by two.

There are 107 triangle-free graphs F on seven vertices. The three targets cover 97 by induced embeddings. For each of the ten others, form all supergraphs obtained by adding one or two edges that remain triangle-free and have an induced embedding into one of the targets. An actual two-edge chain forbids adding the edge between its endpoints. If all the supergraphs were unavailable, these forbidden pairs would meet every candidate set of additions. Their union with the original edge set of F uses at most eleven pairs, has maximum degree at most four, and has at most one degree-four vertex, since each pair requires at least one distinct chain. The checker enumerates the possible hitting sets under these constraints and finds none. Thus one candidate embedding extends over all the chains. This proves the result for every cycle rank through five.

The seven-vertex catalogue is reconstructed from the empty graph, adding a new vertex with any independent neighbourhood and identifying isomorphic outputs by an exact adjacency search. The finite proof requires only standard Python with assertions enabled.

    python3 check_branch_vertex_halves.py
