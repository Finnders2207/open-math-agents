# Edge-disjoint paths forced around every largest independent set

In any triangle-free graph on n vertices violating the sparse-half bound n²/50, fix a maximum independent set I. There are more than

    [(4√29−17)/800] n² > n²/177

pairwise edge-disjoint induced four-vertex paths with their endpoints in I and their two internal vertices outside I. The same conclusion holds for I equal to the neighborhood of any maximum-degree vertex. In that case each path completes to a five-cycle through the vertex, and no edge away from the vertex is shared by two of these cycles. This supplements the [vertex-disjoint path bound](INDEPENDENCE_EXTENSION.md), which allows a linear number of paths with no shared vertices.

## Endpoint and middle edges have different costs

Use uniform vertex masses 1/n and divide edge counts by n². More generally, for an independent set I of mass a below 1/2, let D be the maximum normalized degree and h=1/2−a. Suppose an edge set meets every path of the indicated kind. Write E for its edge mass incident to I and M for its edge mass outside I. For any positive target T, the following two conditions imply the existence of a floor-sized half of cost at most T.

    M ≤ T,    Dh+E ≤ 2T + 2√[T(T−M)].                         (1)

Delete the specified edges temporarily. Let B consist of the vertices outside I still adjacent to I, and let R be the rest outside I. In the original graph, the I-to-R edge mass p is at most E, and the edge mass Q(B) inside B is at most M. Indeed, a surviving edge of B would have surviving neighbors in I at both ends. These neighbors are distinct by triangle-freeness. Together the three surviving edges would give an induced path, as independence of I and triangle-freeness exclude all chords.

If the mass b of B is at least 1/2, take a uniform fraction of B. Its cost is at most M. Otherwise let j=1/2−b, r=h+j and u=h/r. Use two half profiles on the original graph. One takes all I and a fraction u of R. The other takes all B and a fraction 1−u of R. Put t=Q(R) and write s for the B-to-R edge mass. The degree sum gives p+s+2t≤Dr. With probability u² choose the second half and otherwise choose the first. Their mean cost is at most

    (Dh+p)u(1−u) + Q(B)u² ≤ (Dh+E)u(1−u) + Mu².             (2)

This follows by expanding the two costs, up+u²t and Q(B)+(1−u)s+(1−u)²t. The coefficient of t cancels after the degree bound. By (1), subtracting the right side of (2) from T gives at least [√T(1−u)−√(T−M)u]². Rounding two fractional coordinates at a time to an endpoint preserves mass and cannot increase the minimum cost because edge cost is concave along the transfer. For odd n discard the last fractional vertex. This proves (1).

## Packing the paths

For a maximum independent set, D≤a because every neighborhood is independent. For a maximum-degree neighborhood, D=a. Hence Dh≤a(1/2−a)≤1/16 in both cases. If a≥1/2 an independent half already exists.

Take any inclusion-maximal family of edge-disjoint paths of the indicated kind. Its union meets every such path. For k paths the union has E=2k/n² and M=k/n². Set z=k/n² and T=1/50. Condition (1) holds if z≤(4√29−17)/800. Indeed this threshold is below T, and is the positive root of

    (1/16+2z−2T)² − 4T(T−z) = 4z² + (17/100)z − 7/6400.

Thus every maximal packing in a counterexample exceeds the stated bound. For a maximum-degree vertex v, no internal vertex of the path can equal v, since both its internal vertices must touch each other outside N(v). Adding v to the path gives the claimed five-cycle.

The same calculation distinguishes the two pure kinds of obstruction. Every transversal using only endpoint edges has mass greater than 7/400, and every transversal using only middle edges has mass greater than 7/512. These follow from (1) with M=0 or E=0 respectively. The argument also applies to other independent sets upon retaining the actual factor D(1/2−a).
