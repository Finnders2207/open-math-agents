# Completing a maximum independent set to a sparse half

Let G be a finite triangle-free graph, let n be its order, and let A be any maximum independent set of size a≤n/2. There is a set U of exactly floor(n/2) vertices containing A with

    e(U) ≤ a(floor(n/2)−a)/2.

More generally, for every integer y between zero and floor((n−2a)/2), A can be extended by y vertices at a cost of at most ay/2. For independence ratio α=a/n this gives the normalized half bound α(1/2−α)/2 throughout 0≤α≤1/2. Above 1/2 an independent half exists. Razborov proved the half bound under the hypothesis α≥3/8. [Razborov, Theorem 3.6](https://arxiv.org/abs/2104.09406)

## A completion lemma

In the following all sizes and degrees are ordinary vertex counts. Fix any nonempty vertex set B of size b. Let D be a set disjoint from B such that each i in D has h_i≤b/2 neighbors in B and at most b−h_i neighbors in D. For any y≤|D|/2 one can add y vertices from D to B while introducing at most by/2 edges.

Put δ_i=b/2−h_i. For each root v in B, let E_v be its neighbors in D and F_v the remaining vertices of D. The set E_v is independent. If some E_v has size at least y, any y of its vertices suffice.

Otherwise every F_v contains at least y vertices. For an edge ij inside D, triangle-freeness makes its endpoints' neighborhoods in B disjoint. Hence precisely b−h_i−h_j=δ_i+δ_j roots have both i and j in F_v. Also i belongs to b−h_i of the sets F_v. If d_D(i) is its degree in D, double counting gives

    Σ_v [e(F_v) − Σ_(i in F_v) δ_i]
        = Σ_(i in D) δ_i [d_D(i)−(b−h_i)] ≤ 0.

Choose a root with a nonpositive bracket. A uniformly chosen y-subset W of F_v has vertex inclusion probability t=y/|F_v| and pair inclusion probability at most t. Thus E[e(W)]≤t e(F_v)≤E[Σ_(i in W) δ_i]. Adding its h_i edges to B costs at most by/2 in expectation in total. At least one choice attains that bound. The empty fill is immediate.

## Applying the lemma

Take B=A and take D to be all outside vertices with h_i≤a/2. The outside vertices with more than a/2 neighbors in A are independent because any two have a common neighbor. There are at most a of them, so |D|≥n−2a. Every neighborhood of G is independent, so the maximum degree is at most a. In particular d_D(i)≤a−h_i, as needed. This proves the assertion directly at finite orders. To get a fractional half of exact mass 1/2 even for odd n, double each vertex into independent twins and apply the integer result. A maximum independent set doubles in size, since the support of an independent set of twins is independent in the original graph. Averaging twin membership gives the required half-profile and preserves the normalized edge cost.

There is also a version useful for cores B which already span edges. The same proof gives an improvement whenever Δ(G)<b and many outside vertices have fewer neighbors in B. Suppose |D|≥2y and h_i≤b/2−s for all i in D, with s≥0. Put κ=(b−Δ(G))s/(b/2+s). If Δ(G)≤b and D is nonempty, κ≤s whenever Δ(G)≥b/2−s. Under these conditions one can add y vertices at cost at most (b/2−κ)y. Indeed, in the double count subtract δ_i−κ in place of δ_i. The resulting sum is at most Σ_i [−(b−Δ(G))δ_i+κ(b/2+δ_i)]≤0 since δ_i≥s. The independent E_v case costs at most (b/2−s)y. For arbitrary Δ(G)≤b one may replace κ by min(s,κ).

The [finite audit](check_independent_completion.py) checks the integer counting identity and constructs fills directly on small labeled graphs. The argument above applies at every order.

## Examples and a cut consequence

In the doubled pentagon (replace each vertex of a 5-cycle by two independent twins) and the Petersen graph, every maximum independent set has four vertices and its cheapest extension to five vertices adds exactly two edges. The inequality is attained. In the Clebsch graph, the independence ratio is 5/16, below 3/8. Each of its sixteen maximum independent sets extends to eight vertices at a minimum cost of six edges. The audit independently enumerates all these extensions.

For a cut whose smaller side B has size b between the independence number and n/2, at most b outside vertices have more than b/2 neighbors in B. They form an independent set. All degrees in G are at most b. The same lemma therefore gives a half containing the entire smaller side, with at most e(B)+b(floor(n/2)−b)/2 edges. This statement allows any choice of the cut, regardless of its optimality.

For a target of k≤floor(n/2) vertices the extension from A costs at most a(k−a)/2 when a≤k. A uniform k-set also costs at most a k²/(2n) in expectation, since Δ≤a. Writing s=k/n, these two estimates imply a k-set with at most n² s³(1−s)/2 edges. Indeed if a/n≤s(1−s) use uniform sampling. If s(1−s)≤a/n≤s use completion and the fact that z(s−z) decreases for z≥s/2. For a≥k one may take an independent k-set.
