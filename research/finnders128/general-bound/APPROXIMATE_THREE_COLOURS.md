# Sparse halves with errors in a three-colouring

There is an absolute ε>0 with the following property. Let G be triangle-free on n vertices with minimum degree at least (1/3−ε)n. If its vertices can be partitioned into three sets spanning in total at most εn² within-set edges, then some floor(n/2) vertices span at most n²/50 edges.

We prove two statements also valid without any minimum degree assumption. The first gives the explicit bound β(H)≤ρ(H)²/8 for a complete blow-up H of an Andrásfai graph. Here ρ(H)=2e(H)/n² and β is the minimum unordered fractional half cost divided by n². The second shows that a triangle-free graph obtained by adding at most cn² edges to a graph homomorphic to an Andrásfai graph has a sparse half for some absolute c>0. The target bound stays exactly 1/50 under this perturbation.

## A density-sensitive interval calculation

This argument adapts the circle intervals and periodic summation of Bedenknecht, Mota, Reiher and Schacht, Proposition 3.1. Keeping the mean forward interval count as the centring constant yields a bound in terms of the actual density of the completed graph. [Original proof](https://arxiv.org/pdf/1609.05712)

Represent the vertices of H by distinct points on the unit circle, with two points adjacent precisely when their clockwise separation is strictly between 1/3 and 2/3. Such a representation follows by spreading each fibre slightly around its host point. Choose the spread so that no two points differ by exactly 1/3. Double every vertex if necessary to make n even, which preserves ρ and the fractional half cost. If α(H)≥n/2 the assertion follows by taking an independent half.

For a vertex x let b(x) be one half plus the number of vertices strictly clockwise between x and x+1/3. Every distinct nonadjacent pair contributes exactly once to the sum, in the direction of its shorter arc. Thus its mean over the n vertices is B=n(1−ρ)/2.

Start at a point ξ of the form x−1/3, and let z be the last of the first n/2 clockwise vertices. Its clockwise separation from ξ is strictly between 1/3 and 2/3, since every closed arc of length 1/3 is independent and has fewer than n/2 vertices. Put ξ′=z−1/3 and let L be the vertices in [ξ,ξ′), of size v. Write h for the number of edges among these n/2 vertices. An edge's clockwise-first endpoint must lie in L, and for each vertex x in L its later neighbours are precisely the vertices after x+1/3 through z. Subtracting b(x) from the number of vertices from x through z with x counted at half weight gives this number. If x has rank j in the half, that half-weight count is n/2−j+1/2. Summing over the first v ranks gives

    Σ_{x∈L} (b(x)−B) = v nρ/2 − v²/2 − h
                        = n²ρ²/8 − (v−nρ/2)²/2 − h.

The map ξ↦ξ′ advances strictly and maps the finite set of starts to itself. On one periodic orbit its consecutive half-open intervals cover the circle a positive integral number of times. Summing their left sides gives zero by the definition of B. Some orbit interval therefore has nonnegative left side and its corresponding half satisfies h≤n²ρ²/8. This proves the asserted fractional bound, including odd original orders by averaging on the twins. The same bound holds for every spanning subgraph, using the density of its completion.

## A large vertex set containing few edges

There exists c₀>0 such that a triangle-free graph containing a set of at least (2/5−c₀)n vertices spanning at most c₀n² edges has a sparse half. To prove this, take a putative sequence of counterexamples with c₀ tending to zero. The normalized fractional half cost is greater than 1/50 by pairwise rounding. Pass to a cut limit with the sets marked, trimming their masses to 2/5+o(1) when necessary. The limit kernel W is triangle-free, the marked set has mass 2/5 and is independent since its internal edge integral tends to zero. The fractional half value is cut-continuous, so every half of W costs at least 1/50. The endpoint argument then identifies W as a uniform five-cycle or Petersen blow-up. All its hypotheses concern only this limiting kernel and its marked independent set. [Endpoint proof](INDEPENDENCE_NEAR_TWO_FIFTHS.md)

Convergence to either zero-one template gives edit distance o(n²) to a nearly uniform blow-up, by rounding the aligned vertex labels as in the endpoint proof. Near the five-cycle the unordered edge density tends to 1/5. Theorems 1.2 and 6.3 of Norin and Yepremyan respectively give sparse halves near the five-cycle and the Petersen graph. This contradicts the choice of the graphs. Bounded orders also follow by taking balanced blow-ups, since a strict fractional violation persists under blow-up. [Finite stability theorems](https://arxiv.org/abs/1311.5818)

## Adding edges to a graph with an Andrásfai homomorphism

Suppose we have triangle-free counterexamples G with spanning subgraphs F homomorphic to Andrásfai graphs and e(G)−e(F)=o(n²). Complete each F to the full host blow-up H on the same vertices, retaining empty fibres if needed. Then β(G)≤β(F)+o(1)≤β(H)+o(1). The interval calculation forces ρ(H)≥2/5−o(1). Some vertex in H has degree at least ρ(H)n. Its neighbourhood is independent in H and F, and hence spans only o(n²) edges in G. The preceding large-set result now contradicts the assumed failure. This sequence argument proves the assertion with a uniform positive c. Equivalently one can use any c small enough that c≤c₀ and √(8(1/50−c))≥2/5−c₀.

## Applying the three-colour result

Take a putative counterexample sequence to the theorem at the start of this note. If bn² edges lie within the three parts, remove vertices incident with more than √b n within-part edges and then remove the remaining within-part edges. There are at most 2√b n removed vertices. When b=0 retain all vertices. The resulting graphs F have a proper three-colouring, minimum degree at least (1/3−o(1))|F| and fractional half values differing from those of G by o(1). Indeed changing o(n²) edges changes normalized costs by o(1), and changing o(n) vertices changes the mass to fill and its possible costs by o(1).

By the strict alternative below one third, these F must eventually map to Andrásfai graphs. Otherwise their fixed strict saving would yield a sparse half in G as well. Restore the deleted vertices as isolated vertices, which preserves the homomorphism. The number of edges needed to recover G from this spanning subgraph is o(n²). The preceding perturbation result yields the contradiction. All constants in this three-colouring statement are existential. [Strict alternative and sampling argument](THREE_COLOUR_BELOW_ONE_THIRD.md)
