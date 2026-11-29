# Transferring a high-density maximum-cut bound to nearby densities

Write ρ=2e(G)/n² and I(G) for the fewest edges inside a cut divided by n². Suppose I(G)≤J is known above normalized density R<1/2 for all finite triangle-free graphs (asymptotic statements suffice by uniform blow-ups). For every 0<ρ≤R and every λ∈[0,1) satisfying

    ρ + λ²(1/2−ρ) ≥ R

we have I(G)≤J/(1−λ)². For a strict input threshold one first increases λ slightly and passes to the limit. This gives a continuous high-density bound below R, even on regular graphs.

Choose a uniform ordered edge uv. Its endpoints' average normalized degree has expectation E[d²]/ρ≥ρ, where d is the normalized degree of a uniform vertex. Fix an edge attaining at least that expectation. On the same graph mix the original uniform vertex weights with λ times the distribution giving each of u,v mass 1/2, keeping total mass one. The ordered edge density of this weighted graph is at least

    (1−λ)²ρ + 2λ(1−λ)ρ + λ²/2.

Approximate the weights by rational weights or use rational λ and a blow-up. Its best cut has internal mass at most J. Cuts in a blow-up can be chosen unsplit on every twin class by separate affinity. The original-original pairs contribute at least (1−λ)² I(G) to every cut, proving the claim.

For example, take R=3197/10000, J=1/25 from the Balogh–Clemen–Lidický high-density theorem, and λ=1/40. For normalized density ρ≥(1600R−1/2)/1599, the cut budget is at most 64/1521. This gives an additional input for optimizing the unrestricted sparse-half bound. [Primary source](https://arxiv.org/abs/2103.14179)
