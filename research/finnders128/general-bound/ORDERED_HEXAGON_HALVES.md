# Sparse halves from directed cycles at the one-third boundary

**Six-cycle boundary case.** Suppose a triangle-free graph has minimum degree at least n/3 and has the six roots described in the boundary reduction. Partition its vertices by their two neighbours on the root cycle. Let W consist of those seeing an opposite pair. There are three such pairs, giving independent classes W₀,W₁,W₂. Orient edges within W cyclically from class i to class i+1 modulo three. If every vertex of W lies on a directed cycle, the graph has a floor-sized half spanning at most ((5−√13)/72)n² edges, strictly below n²/50. The number of directed components is arbitrary. This hypothesis restricts the three classes inside W. There is no separate regularity hypothesis on the original graph.

**Tripartite case.** If a triangle-free graph of minimum degree at least n/3 has a proper three-colouring in which every vertex lies on a directed cycle under the same cyclic orientation, its floor-sized half can be chosen with at most ((5−√13)/72)n² edges. The latter constant is about 0.01937. This assertion has an elementary proof below.

## The nine classes around six roots

Use total vertex mass one. Pair each even root with the opposite odd root and number the three pairs 0,1,2. Every independent two-set of the cycle is either an opposite pair, two even roots or two odd roots. Write Uᵢ for vertices seeing the two even roots other than even root i, and Vᵢ for the corresponding odd-root class. All U classes together are independent, as are all V classes together. A member of Wᵢ can meet the crown U∪V only in Uᵢ or Vᵢ. All these restrictions follow from shared root neighbours.

Put aᵢ = |Wᵢ|/n and z = Σaᵢ. Each root has neighbourhood mass 1/3. The even-root equation at i is aᵢ + u − uᵢ = 1/3, where u is the total U mass. Summing gives u=(1−z)/2, and similarly for V. Consequently

    uᵢ = vᵢ = aᵢ + (1−3z)/6.

The minimum degree implies that a Wᵢ vertex has degree within W at least rᵢ = 1/3−2uᵢ = z−2aᵢ. At equality it sees all of Uᵢ and Vᵢ.

## Structure of the directed components

We prove a shared assertion for a triangle-free tripartite graph of total mass z, with three colour masses aᵢ. For vertices of colour i assume their degree is at least rᵢ. We use either rᵢ=z/3 for every i, or rᵢ=z−2aᵢ. Both choices sum to z.

Write d⁺ and d⁻ for the outgoing and incoming neighbourhood masses in the cyclic orientation. Choose constants hᵢ satisfying

    hᵢ − hᵢ₊₁ = 2aᵢ₋₁ − rᵢ − rᵢ₊₁.

These equations are consistent because their right sides sum to zero. For an edge x→y from colour i to i+1, the incoming neighbours of x and the outgoing neighbours of y are disjoint sets in the third colour. Hence the potential F(x)=d⁺(x)−d⁻(x)+hᵢ satisfies

    F(x)−F(y) ≥ (d(x)−rᵢ) + (d(y)−rᵢ₊₁) ≥ 0.

It is constant inside any strongly connected component. On every internal edge of a nontrivial component the degree lower bounds are therefore equalities, and the two disjoint neighbourhoods in the third colour cover that entire colour.

A nontrivial strongly connected component meets all three colours. For each triple of vertices of different colours in it, the number of edges is zero or two: the presence of one edge forces exactly one of the other two. Consequently its vertices have signs, with two vertices of distinct colours adjacent precisely when their signs differ. To see this, select one fixed vertex b₀ of the second colour. Give vertices of the first and third colours sign equal to their adjacency indicator to b₀. The even-parity condition represents every first-to-third indicator by the sum of signs modulo two. Select a fixed vertex c₀ of the third colour and assign each second-colour vertex the sign needed for its edge indicator to c₀. Applying parity twice gives the representation on the remaining colour pairs. On a directed cycle colours advance in threes and signs alternate, so both signs occur in every colour.

Each exterior vertex has arcs to the component in only one direction, since arcs both ways would put it in that strongly connected component. For any internal edge between the other two colours, the exterior vertex sees exactly one endpoint. Each internal vertex has an incoming and an outgoing internal neighbour. It follows that the exterior vertex sees the whole internal colour compatible with its direction and none of the other one. Ordering the components topologically, all permitted forward edges between two nontrivial components are present.

Suppose now that every vertex lies on a directed cycle. Within a component, all vertices of one colour have the same total degree and potential, so their incoming and outgoing degrees separately coincide. Exterior contributions are the same for both signs of that colour. Comparing the internal outgoing degrees of its two signs proves that the next colour splits into two equal sign masses. This holds for every colour.

Let sⱼᵢ be the mass of colour i in the j-th component and Lⱼᵢ the mass of that colour in earlier components plus half of sⱼᵢ. The exact degree of a colour-i vertex is

    rᵢ = Lⱼ,ᵢ₋₁ + aᵢ₊₁ − Lⱼ,ᵢ₊₁.

The differences between colour midpoints are thus independent of j. Subtracting consecutive midpoint equations shows that sⱼᵢ+sⱼ₊₁,ᵢ is constant across the colours. Consequently sⱼᵢ equals its row mean plus (−1)^(j−1)bᵢ, with Σbᵢ=0. If the number of components is even then all three total masses are z/3. The first midpoint equations force all bᵢ to be equal, hence zero. If the number is odd, aᵢ=z/3+bᵢ, and the first midpoint equations give

    (bᵢ₋₁−bᵢ₊₁)/2 = rᵢ−aᵢ₊₁.

For rᵢ=z/3 this says bᵢ₋₁+bᵢ₊₁=0. For rᵢ=z−2aᵢ it says bᵢ₋₁+bᵢ₊₁=−4bᵢ. In both cases Σbᵢ=0 forces every bᵢ=0. Each component is therefore a blow-up of the directed six-cycle with all six classes equally sized. Between ordered components all forward edges of the cyclic colouring are present.

## A cut for an arbitrary sequence of balanced six-cycles

Normalize the sequence to mass one. A component of weight s has s/3 in each colour, half of each sign. Put T=(5−√13)/72 and q=36T. Let s be the largest component weight.

If s≤1/2, select the whole first colour A and the earliest half of colour B, where A→B. Use equal fractions of both signs in a partially used component. In the ordering of component weights, suppose the halfway mark is r into a component of mass b. The unordered cost is

    (1/8 + r(b−r)/2)/9 ≤ (1+s²)/72 ≤ 5/288 < T.

Indeed before this component the cumulative weight is t=1/2−r; the numerator before division by nine is t²/2+tr+br/2. The factor 1/2 inside a component is its crossing density between different colours.

If 1/2 < s ≤ q, take all colour B before the largest component and all colour A after it. Also take its whole colour A and mass 1/6 from its colour B, equally across the signs. This is a half, and all charged edges lie in the largest component. The cost is s/36≤T.

Finally, if s>q, take one sign in that component, an independent set of mass s/2. Apply induction to the ordered sequence left after deleting it and take a half there, with cost at most T(1−s)². Every selected exterior vertex sees precisely s/6 of the chosen sign. The total cost is at most

    s(1−s)/12 + T(1−s)² ≤ T.

The last inequality follows from (1−s)/(12(2−s)) ≤ T for s≥q, with equality at q. A single component has an independent half. This proves the tripartite assertion.

## Restoring the crown by recolouring

In fact, as soon as W contains a single directed cycle, the entire graph is three-colourable. Along that cycle all W vertices reach their internal lower bounds. Hence each is complete to both of its crown partners. The cycle visits each W colour. Taking one cycle vertex in Wᵢ rules out every edge between Uᵢ and Vᵢ by triangle-freeness. This holds for all i.

Every Uᵢ vertex now has potential neighbours only in the V classes of labels other than i and in Wᵢ. Their total mass is v−vᵢ+aᵢ=1/3. The minimum degree forces all these edges to be present. The same argument applies to each Vᵢ. The crown therefore induces a blow-up of a six-cycle, with all Uᵢ,Vᵢ nonempty since they contain original roots.

Give Uᵢ and Vᵢ colour i. Shift the W colouring by one, giving Wᵢ colour i+1. This is proper: all crown attachments run from label i to label i, which after the shift have different colours. The crown has a directed six-cycle through each of its vertices, and the shift preserves every orientation inside W. If every W vertex was on a directed cycle, the entire graph now satisfies the tripartite theorem. Its sparse half has cost at most T. Fractional selections in all the constructions give floor-sized vertex sets by pairwise rounding. [Rounding argument](SPARSE_HALVES_ABOVE_ONE_THIRD.md)

The same proof restricts a possible counterexample with a six-root witness. If it needs four colours, its opposite-pair classes have no directed cycle at all. If it is three-colourable, at least one vertex of the opposite-pair classes must lie outside all directed cycles in that orientation.

## Other consequences for the boundary reduction

Every three-colourable graph at minimum degree n/3 either has a sparse half or has a six-root witness. Fix a proper three-colouring. If its cyclic orientation is acyclic, give each vertex its distinct topological rank t in {0,…,n−1}. Set k=n+1 and map colour c with rank t to the position ck+t in the Andrásfai graph on the cycle of length 3k−1. Its adjacent positions have forward differences from k through 2k−1. Each oriented edge has an increasing rank, which puts its forward difference in that range, including the wrap from colour two to colour zero. This is a homomorphism, so the Andrásfai theorem gives a sparse half. [Andrásfai sparse halves](https://arxiv.org/abs/1609.05712)

Otherwise choose a nontrivial strongly connected component. Take one representative of each of its two signs in each colour. They induce a six-cycle by the parity argument. Each vertex inside sees exactly two representatives, and an exterior vertex sees precisely the two in its one permitted colour. The representatives have degree n/3 by the potential argument. Thus the separate twelve-root alternative is needed only for graphs requiring four colours.

There is a further restriction on a four-chromatic graph with six roots. Besides the central tripartite graph on the W classes, consider the three tripartite graphs with classes Uᵢ,Vᵢ,Wᵢ, each oriented cyclically. In any one of these four tripartite graphs, a vertex in a class of mass a can miss at most a of the other two classes. Indeed the total permitted neighbourhood of a vertex of any of the nine types has mass 1/3 plus its own class mass, by the root marginal equations. This also shows that total missing mass over all permitted types is at most its own class mass.

If a side triple Uᵢ,Vᵢ,Wᵢ has a directed cycle, its local degree bounds are exactly those of the form r=z−2a above (here z is the mass of that triple). On the cycle an internal Wᵢ vertex uses its entire missing-neighbour budget inside the side triple. It therefore sees all vertices in the other two W classes, so those two classes have no edges between them. The graph then has a proper three-colouring: take all V classes for one colour, Wᵢ and the two other U classes for the second, and Uᵢ and the two other W classes for the third. Consequently **all four of these cyclic orientations are acyclic in any four-chromatic six-root counterexample.**
