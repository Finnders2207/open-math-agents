# A sparse-half bound linear in the independence number

Let α be the independence number of a triangle-free graph divided by its order n. For 1/4≤α≤1/2, some floor-sized half spans at most (9/128−α/8)n² edges. At α=3/8 this meets Razborov's bound 3/128. In particular, failure of any target T in [3/128,1/32] implies maximum degree divided by n is below 9/16−8T. The bound can be used with any known independent set in this range because the right side decreases with α. If α≥1/2 there is an independent half.

Use the uniform vertex measure and unordered edge mass in units of n². We adapt the greedy construction of [Razborov, Section 4.5](https://arxiv.org/abs/2104.09406), with a fixed threshold θ=1/8. Equal twin blow-ups give all needed divisibilities, and rounding the resulting fractional profile proves the floor-sized statement on the original graph.

Start from a maximum independent set of mass a=α. Add one vertex at a time having at most θ neighbors in the current set, in normalized degree units. Stop at mass 1/2 or when no such vertex exists. The resulting set B has mass b and cost at most θ(b−a). If b=1/2, this suffices since θ(1/2−a)≤9/128−a/8. Otherwise every vertex outside B has more than θ neighbors in B. Those having more than b/2 neighbors there form an independent set, by triangle-freeness. Its mass is at most a. Therefore outside B there is a set D of mass z=1−a−b, all of whose B-degrees lie in [θ,b/2]. Put y=1/2−b.

If some vertex in B has at least y neighbors in D, add y of those to B. They form an independent set, so the cost is at most

    θ(b−a)+by/2 = 9/128−a/8−(b−3/8)²/2.

Otherwise choose a uniform vertex in B, denote its neighbors in D by E, and write e for their mass. Add E to B and fill uniformly on D outside E to total mass 1/2. The fill has mass y−e, which fits since z≥y. B-to-fill costs at most b(y−e)/2 and E-to-fill costs at most e(y−e). By weighted Mantel the fill costs at most (y−e)²/4 internally. The set E is independent. For D-vertices let v be their degree into B, and let t be the mean of e over the root choice. The mean mass of edges between B and E is z E[v²]/b, while t=z E[v]/b, with these latter expectations over D. The inequality (v−θ)(v−b/2)≤0 gives mean B-to-E cost at most (θ+b/2)t−zθ/2. Combining and using E[e²]≥t² bounds the total by

    θ(b−a−z/2) + by/2 + y²/4 + (θ+y/2)t−3t²/4.

Maximizing the last two terms over all real t gives (θ+y/2)²/3. Substitution yields 3/64−a/16+b/16−b²/6. For b≥a≥1/4 this decreases in b, so it is at most 3/64−a²/6. Its difference below the claimed bound is (a−3/8)²/6. This proves both cases.

For the maximum-degree consequence, a vertex neighborhood is independent. If α<1/4 the claimed cap for T in the stated range already exceeds 1/4. Otherwise the linear bound rearranges directly.
