# Induced bipartite sets in a hypothetical sparse-half counterexample

Let G be a triangle-free graph on n vertices with every floor(n/2)-vertex set spanning more than n²/50 edges. The following are strict upper bounds on the proportion of vertices of any induced bipartite subgraph.

| Ordered density at most | Bipartite proportion below | Certificate |
|---|---|---|
| 0.194 | 0.447 | [Class-size intervals](bipartite-97_500.json) |
| 0.195 | 0.451 | [Class-size intervals](bipartite-39_200.json) |
| 0.200 | 0.485 | [Class-size intervals](bipartite-1_5.json) |

These conditions also allow a small number of edges inside the two colors. For example, at density at most 1/5, a set containing at least 48.5% of the vertices and admitting a bipartition with at most 0.0000049n² edges inside the two classes already forces a sparse half.

Write M for the indicated proportion. Trim a hypothetical induced bipartite graph to mass exactly M, allowing independent twins of original vertices. Write s≥M/2 for its larger color size. The [single-class extraction](INDEPENDENT_EXTRACTION.md) excludes s at or above the verified independence cap. Cover the remaining s by closed intervals [a,M−b]. Throughout such an interval the two disjoint classes can be trimmed to masses a and b. Start the exact block edge calculation with both classes. The intermediate stages force another disjoint independent set in the remaining vertices. Positive integer combinations of half-cost, degree and density inequalities give a contradiction at the last stage, as in the single-class proof. The checker verifies that every interval meets its predecessor and that the union reaches the single-class cap.

If the initial classes contain internal edge masses w₁,w₂, the extra term for each class is wᵢ times its density multiplier minus the sum of its squared selection fractions times their half multipliers. Using the smaller of those two coefficients bounds the entire calculation in terms of w₁+w₂. For the class-size range excluded by the single-class argument, apply its own sparse-core tolerance. The checker reports the resulting strictly admissible tolerances before rounding.

    python3 check_bipartite_extraction.py bipartite-97_500.json bipartite-39_200.json bipartite-1_5.json

For every pair of vertices v,w the union N(v)∪N(w) is induced bipartite. Assign vertices in the overlap to either independent neighborhood. Its mass is therefore below M. Conditional on any fixed root sample, the difference between M and this mass can multiply a square of a conditional expectation and preserve nonnegativity. The union_psd and union_pair flag rows use an additional independent sampled vertex to represent membership in the union. Both the bipartite bound and its original single-class input are replayed before these rows are used.
