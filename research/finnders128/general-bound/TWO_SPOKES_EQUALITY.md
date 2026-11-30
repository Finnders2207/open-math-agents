# Equality in the Petersen graph with two additional vertices

Take the Petersen graph on the ten pairs of a five-element set, with disjoint pairs adjacent. Add two independent vertices, each joined to the four pairs containing its own distinguished element, with the two distinguished elements different. For arbitrary real weights summing to one the sparse-half bound is sharp. Its only fractional equality graphs on positive weight are balanced pentagon and Petersen blow-ups, allowing splits into twins. The same classification holds for every graph mapping to this twelve-vertex host.

This is support 0x1ffe in the [three-colour theorem](THREE_COLOUR_P6_THEOREM.md). On the region where every independent weight is at most 2/5, its base certificate covers 46,411 original representative simplices using 19,041 bisections and 65,452 terminal mixtures. Every terminal mixture has nonpositive coefficients in homogeneous barycentric coordinates. Wherever equality is possible, the quadratic must vanish identically on the relatively open simplex face containing the point. Such faces are covered by the cliques on the zero diagonal positions with zero pair coefficients. This includes boundary points. [Full explanation of the zero-face procedure](JOINED_SIX_CYCLES_EQUALITY.md)

The exact audit identified 113 distinct candidate faces without a common independent set of mass 2/5, in 107 automorphism orbits. 109 supplementary rational certificates cover every candidate: either a strict barycentre bound reduces the candidate to a union of proper zero faces, or a midpoint subdivision covers it in two pieces. The checker establishes that equality always requires an independent set of mass at least 2/5. The [independence endpoint classification](INDEPENDENCE_NEAR_TWO_FIFTHS.md) then leaves exactly the balanced pentagon and Petersen blow-ups. Both occur on this host. For a graph mapping into the host, complete the permitted edges first. An independent class set of mass 2/5 in an extremal completion lifts to the original graph, so the same endpoint theorem proves its equality classification.

Extract erdos128_three_colour_p6_equality.zip and place certificate-1ffe-full.zip from erdos128_three_colour_p6_free.zip alongside its files. Run with Python 3.10 or newer and assertions enabled.

    python3 verify_strict12.py 1ffe certificate-1ffe-full.zip strict-1ffe.zip

The report must say EQUALITY VERIFIED after checking all 46,411 original simplices.
