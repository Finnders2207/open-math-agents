# Triangle-free hosts with at most twenty edges

Let G be an n-vertex graph admitting a homomorphism to a triangle-free graph H with at most twenty edges. Some set of floor(n/2) vertices of G spans at most n²/50 edges. The order of H and the populations of its classes are arbitrary. The coefficient is sharp on balanced pentagon blow-ups. More generally each component of the 2-core of H may have at most twenty edges, with arbitrarily many tree attachments.

## Reducing the host

The weighted assertion on a disjoint union follows by taking half the weight in each component. The normalized squared component masses sum to at most one. A tree maps to an edge. In a connected component containing a cycle, the deletion of a leaf preserves a homomorphism into the remaining graph: map the leaf to another neighbour of its parent. Alternatively extend a homomorphism outwards from the 2-core along the attached trees.

Identify any nonadjacent pair joined by no path of length three. The identified pair creates no loop, and a triangle using the merged vertex would give a length-three path between the original vertices. The quotient thus remains triangle-free, has fewer vertices and no more edges. Transferring all class weights along a homomorphism suffices for the source graph. Repeat until the host has at most twelve vertices, which is covered for at most twenty edges by the [twelve-vertex theorem](TWELVE_HOST_OBSTRUCTIONS.md), or no more identifications are possible. In the latter case a connected graph of order at least thirteen has minimum degree at least two by the leaf argument. The degree sum bounds its order by twenty.

## The finite remainder

Enumerate connected triangle-free graphs of minimum degree two and at most twenty edges. At orders thirteen through twenty the counts, in ascending order, are

    1773164, 3580677, 2688013, 802313, 98350, 4755, 81, 1.

The length-three test leaves exactly three thirteen-vertex graphs and none at larger orders. All three have twenty edges. For an unordered nonedge, a length-three walk must be a path. The supplied filter computes, for every vertex, its one-step, two-step and three-step sets by unions of open neighbourhoods. Save the retained graphs in graph6 format. With nauty 2.9.3 and a C++17 compiler the census can be reproduced as follows, running with shell pipeline failure detection enabled. [nauty and Traces](https://pallini.di.uniroma1.it/)

    c++ -O3 -std=c++17 check_sparse_host_folds.cpp -o check_sparse_host_folds
    for n in 13 14 15 16 17 18 19 20; do
        geng -ctd2 "$n" 0:20 | ./check_sparse_host_folds > "retained-$n.g6" || exit 1
    done

The three remaining certificates cover 2,709, 4,565 and 101 representative simplices of the respective weight regions. All 7,375 cells have direct quadratic mixture proofs. For independent mass at least two fifths apply [Razborov's Corollary 3.7](https://arxiv.org/pdf/2104.09406). On the remaining polytope the verifier checks all region vertices, reconstructs the full subdivision up to automorphisms and verifies every rational quadratic coefficient. Fractional halves imply ordinary floor-sized halves by pairwise rounding. Extract the [portable certificate](../erdos128_twenty_edge_hosts.zip) and run the following with Python 3.10 or newer and assertions enabled.

    python3 check_sparse_twenty.py

## Adding arbitrarily many long paths

For a connected original host the theorem persists if one repeatedly adds a path of at least four edges between existing vertices, with new internal vertices. A path returning to its starting vertex is allowed whenever the resulting graph is simple and triangle-free. To see this, keep folding the original connected host until there is no admissible pair, including after reaching twelve vertices. A bipartite host can be sent to a pentagon. Otherwise the final host has minimum degree at least two, and every distinct pair of vertices is joined by a walk of length three: for an edge use backtracking, and for a nonedge use irreducibility. From any label a choose a neighbour distinct from the desired target b. This gives a walk of length four from a to b. Walks of every larger length follow by taking one arbitrary first step and inducting. Thus each added path extends the homomorphism to the same certified target. This also works when the original host consists of one vertex or one edge by using the pentagon directly.
