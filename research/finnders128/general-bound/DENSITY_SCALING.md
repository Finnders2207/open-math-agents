# Sparse halves after reweighting edges

Let G be a triangle-free graph on n vertices and ρ=2e(G)/n². Write T=1/50 and d₀=773/4000. The verified low-density theorem also gives

    β(G) ≤ T·max(1,ρ/d₀),

where β is the minimum internal edge count on floor(n/2) vertices, divided by n². Thus at ρ≥d₀ a half spans at most 160/773 of the edges of G. At ordered density 1/5 this gives β≤16/773 (about 0.020699). The conjectured value there is 0.02. This improves on the bound 99/4000 wherever d₀≤ρ<76527/320000. [Low-density theorem](UNRESTRICTED_DENSITY_EXTENSION.md) · [All-density estimate](SORTED_NEIGHBORS.md)

## Edge weights

Give each existing edge uv a capacity wᵤᵥ in [0,1]. If its total capacity is at most L=d₀n²/2, there is a floor-sized half whose total internal capacity is at most Tn².

Indeed, fix ε>0 and replace each vertex by m independent copies. On each original edge join each pair of copies independently with probability (1−ε)wᵤᵥ. The support is still triangle-free. The expected density has a strict margin below d₀. With probability tending to one its actual density is at most d₀, and all vertex subsets have actual internal cost within o((mn)²) of their expected cost simultaneously. For example the threshold (mn)^(7/4) has Hoeffding tail exp(−Ω((mn)^(3/2))), sufficient for the union bound over at most 2^(mn) subsets. Apply the low-density theorem, project the chosen half to the fractions of each clone class selected, and pass to a convergent subsequence as m grows. The limiting fractions sum to n/2 and have cost at most Tn²/(1−ε) on the original capacities. Sending ε to zero and rounding the limiting fractional half gives the assertion. In rounding, transferring mass between two fractional coordinates produces a concave quadratic because the capacity between them is nonnegative. Drop a final fractional vertex to reach floor(n/2).

The scalar estimate follows by taking every original edge to have capacity min(1,d₀/ρ), treating the empty graph separately. The argument applies to any finite induced remainder in its own units.

## One distribution that works for every spanning subgraph

There exists a probability distribution on the floor-sized halves of this fixed G with the following simultaneous guarantee. For every choice of capacities w on its edges whose sum is at most L, the expected internal capacity is at most Tn². In particular, for every spanning subgraph F of G,

    expected internal edges of F ≤ Tn²·max(1,e(F)/L).

To see this, give one player a half and the other a vector of capacities in the capped simplex above. Their payoff is the internal capacity. The edge-weight result bounds the maximum over capacities of the minimum over halves. Finite-dimensional minimax therefore gives a distribution on halves with the same bound against every capacity vector. For a spanning subgraph rescale its indicator if needed. Each expectation is over the same distribution. The guarantee concerns the individual expectations across subgraphs.

Equivalently, let pₑ be the probability that both endpoints of edge e are selected. In decreasing order, the sum of the largest L values pₑ, interpolated at fractional L and stopped at e(G), is at most Tn². This follows by assigning unit capacity to the largest entries first. If e(G)≥L, a threshold λ in [0,Tn²/L] exists with

    λL + Σₑ max(pₑ−λ,0) ≤ Tn².

One may take λ to be the entry at rank ceil(L) for positive L. This is an edge-by-edge form of the density estimate that survives choosing a spanning subgraph after the distribution has been fixed.


Using the [0.1933 unrestricted ceiling](UNRESTRICTED_DENSITY_EXTENSION.md) in the same capacity argument gives β≤(200/1933)ρ for ρ≥0.1933, in particular β≤40/1933 at ρ=1/5. For properly three-colored triangle-free graphs, the [0.2415 ceiling](THREE_COLOR_DEFECT.md) gives β≤(40/483)ρ for ρ≥0.2415. This is at most 80/483 of the graph’s edge count. Independent thinning of a blow-up retains the proper coloring, so the proof applies to arbitrary nonnegative capacities bounded by one on each edge.
