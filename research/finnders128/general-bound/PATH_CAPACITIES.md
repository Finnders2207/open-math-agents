# A greedy capacity argument for more edge-disjoint four-vertex paths

In a triangle-free counterexample to the sparse-half bound n²/50, let I be a largest independent set or a maximum-degree neighborhood. Every maximal packing of edge-disjoint three-edge paths with endpoints in I and both middle vertices outside I has **more than 7n²/800** paths. This improves the [transversal bound](PATH_EDGE_PACKING.md). The improvement uses the unused endpoint edges to choose the second set in the half construction.

For each vertex x outside I its capacity is the number of edges it sends to I. A packing uses at most this many middle edges incident to x, since each needs a distinct endpoint edge there. Conversely, any set of middle edges respecting all capacities lifts to edge-disjoint paths. At each vertex assign its chosen middle edges distinct incident edges to I. The two assigned endpoints of one middle edge must differ by triangle-freeness, and the resulting path is induced because I is independent and the graph is triangle-free.

Given a maximal packing of k paths, let S be the outside vertices that have exhausted their capacities, including vertices of zero capacity. Let B consist of the other outside vertices. Every middle edge within B was used, since otherwise unused endpoint edges extend it to another path. Put z=k/n², M=e(B)/n² and E=e(I,S)/n². Counting the two ends of every used middle edge shows

    E + 2M ≤ 2z.

Indeed the ends at vertices in S count exactly their total capacity and each B-internal middle edge contributes two other ends. Deleting the edges from I to S and the middle edges in B meets all paths. For the two-profile inequality we can equivalently use B directly.

With T=1/50, h=1/2−|I|/n, and D the normalized maximum degree, we may assume h>0. We have Dh≤1/16 as before. Suppose z≤7/800. Then 0≤M≤z<T and E≤2(z−M). It suffices by the [two-profile inequality](PATH_EDGE_PACKING.md) to show

    1/16 + 2(z−M) ≤ 2T + 2√[T(T−M)].

The right side minus the left is concave in M, so check M=0 and M=z. At zero this follows from 1/16+2z≤4T. At z it follows from z≤7/800<7/512=T−(1/16−2T)²/(4T). This yields a sparse half and proves the contrapositive. For a maximum-degree neighborhood these paths give as many five-cycles through the root sharing no edges away from the root.
