# Sparse halves for four-chromatic triangle-free graphs at minimum degree n/3

The subsequent three-colour argument settles the complete minimum-degree boundary. [Full boundary theorem](THREE_COLOUR_BOUNDARY.md)

Let G be a four-chromatic triangle-free graph on n vertices with minimum degree at least n/3. There exists a set of floor(n/2) vertices spanning at most n²/50 edges. In particular, a counterexample to Erdős #128 with minimum degree at least n/3 must have a three-chromatic maximal triangle-free extension of minimum degree exactly n/3.

To reduce to a maximal graph, add edges on the same vertices while preserving triangle-freeness. The minimum degree cannot decrease and the graph still needs at least four colours. The theorem of Li and Li gives four-colourability at this degree. A sparse half in the extension works in the original graph. Strictly above n/3 our previous proof covers all chromatic numbers, and bipartite graphs have an independent half. At the exact boundary we proved a counterexample must have six tight roots forming an induced cycle. The four-chromatic cases there reduce to two word shapes after the short cases are excluded. This note covers both shapes simultaneously for every remaining word length. [Li and Li](https://arxiv.org/abs/2609.24097) · [Dense case](SPARSE_HALVES_ABOVE_ONE_THIRD.md) · [Six roots](SIX_ROOT_BOUNDARY.md) · [Reduction to long words](FOUR_COLOUR_BOUNDARY_WORDS.md)

## An upper bound using ten or eleven classes

The central word has h=4 or 5 layers with colours A,B,C,A or A,B,C,A,B. Both inactive sides have one layer of each type. Combine all the repeated layers of the active side C into its three independent classes W_C, U_C and V_C. The W_C vertices already occupy the single central C layer. We keep each original central layer and the two side classes for each colour, giving h+6 independent classes.

Use fractions of n throughout. Write x₀,…,xₕ₋₁ for the central layer masses, aᵢ for the total central mass of colour i, and z for their sum. Put yᵢ=aᵢ+(1−3z)/6. The root equations give mass yᵢ to each of Uᵢ and Vᵢ. Hence the entire population vector is the affine function

    w(x)=(x₀,…,xₕ₋₁,y_A,y_B,y_C,y_A,y_B,y_C).

Define the symmetric zero-diagonal matrix M of permitted pairs. Two central layers can be adjacent exactly when their indices differ by 1 modulo 3 in absolute value. Central vertices can meet only the U and V classes of their own label. Between Uᵢ and Vⱼ all off-diagonal pairs are permitted, as is the one diagonal pair at C. No other pairs are permitted. All h+6 classes are populated, so Mw≥1/3 coordinatewise. If f=x₀ and l=x₄ for h=5 or l=0 for h=4, the matching bound in the word proof gives 2(f+l)≤y_C. Indeed the sum of those endpoint masses is at most the normalized side matching size divided by the number of active transitions, which is at least two. Each matching edge uses a distinct U_C vertex.

The verifier enumerates the bounded polytope defined by x≥0, z≤1, y≥0, Mw≥1/3 and y_C≥2(f+l). It intersects every independent choice of h supporting planes and retains the points satisfying all inequalities. It finds five vertices for h=4 and seven for h=5.

## The three edge densities on the active side

Let d₁,d₂,d₃ be the actual bipartite edge densities between the three pairs of the active classes. Choose one vertex uniformly and independently in each class. The expected number of edges among the chosen vertices is d₁+d₂+d₃. Triangle-freeness bounds this by two. Consequently there are qᵢ≥0 summing to one with qᵢ≤1−dᵢ for every i. This follows by filling three capacities whose sum is at least one.

Let Mᵢ be M with the ith active pair deleted. The true density matrix between the aggregate classes is bounded entrywise by the convex combination Σqᵢ Mᵢ. For any feasible selection of mass fⱼ from class j, use equal fractional weights fⱼ/wⱼ on its vertices. Its normalized edge cost is then at most Σqᵢ fᵀMᵢf/2. This allows arbitrary adjacency patterns inside the three active pairs.

For each population polytope we certify a probability distribution of fractional half selections that works for **all three matrices with the same distribution**. The standard interpolation checker verifies exactly the same certificate tree, weights and orders on each Mᵢ. For any admissible actual population, interpolate the selections on the cell containing it. Linearity in the density matrix bounds the expected cost for the actual graph by the largest of the three verified bounds. At least one selection attains that bound or better. The pairwise rounding argument on the original graph gives an integer set of floor(n/2) vertices.

| Central word | Population vertices | Certificate cells | Upper bound divided by n² |
|---|---:|---:|---:|
| A,B,C,A | 5 | 7 | 287/14352 |
| A,B,C,A,B | 7 | 14 | 19195/959808 |

Both bounds are strictly below 1/50. This proves the asserted four-chromatic case. Run `python3 check_long_boundary_words.py` in the accompanying directory. It checks the population polytopes and the shared half certificates using Python's standard library and exact rational arithmetic. [Interpolation and rounding](SPARSE_HALVES_ABOVE_ONE_THIRD.md)

At minimum degree n/3, the open part of our argument is a three-colourable graph whose cyclic orientation has both a directed cycle and a vertex outside every directed cycle. An acyclic orientation maps to an Andrásfai graph; if every vertex is cyclic, the ordered six-cycle argument gives a sparse half. Degrees below n/3 remain outside this theorem. [Three-colour cases](ORDERED_HEXAGON_HALVES.md)
