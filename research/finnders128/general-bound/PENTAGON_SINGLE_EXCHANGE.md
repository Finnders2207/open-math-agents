# Replacing one vertex of a maximum-degree pentagon

Write the edge density of a triangle-free graph as e(G)/n²=1/5−δ, and suppose its independence ratio is below 2/5. For 0<δ≤2/625, there is a pentagon whose two-neighbour classes contain all but at most

    n (1−sqrt(1−200δ))/10

vertices. The induced graph on those five classes maps to a pentagon. The first-order term in the removed fraction is 10δ. The case of independence ratio at least 2/5 already has a sparse half by [Razborov, Corollary 3.7](https://arxiv.org/pdf/2104.09406).

Give each vertex mass 1/n and define D(v)=2/5−deg(v)/n. Every deficit is strictly positive because each neighbourhood is independent. Their mean is 2δ. Choose a pentagon C=(c₀,…,c₄) minimizing r=ΣD(c_i). The [initial pentagon argument](DENSE_PENTAGON_BOOTSTRAP.md) gives r≤50δ. Indeed the vertices of deficit at most 10δ have mass at least 4/5, so they contain an odd cycle. A shortest such cycle of length at least seven would have average original degree at most 23n/70, contradicting 2/5−10δ>23/70 throughout this interval.

Let V_i consist of vertices whose pentagon neighbours are c_(i−1), c_(i+1). Their union omits mass z≤r: each omitted vertex loses at least one of its two possible incidences with C. Write w_i for their masses. Nonconsecutive classes are jointly independent, and the four classes other than V_i split into two such pairs. Hence w_i>1/5−z≥1/5−r.

For every x in V_i, replacing c_i by x leaves a pentagon. This holds trivially for x=c_i, and the two defining neighbour incidences supply the replacement for every other x. Since C minimizes the degree deficit sum, D(x)≥D(c_i). Integrating this individual comparison gives

    ∫_(core) D ≥ Σ w_i D(c_i) > (1/5−r)r.

In particular the total deficit on the omitted vertices is less than 2δ−r(1/5−r). The concave polynomial f(u)=u(1/5−u)−2δ satisfies f(0)<0 and f(50δ)=δ(8−2500δ)≥0. Since f(r)<0 and r≤50δ, the smaller root gives the asserted bound, including at δ=2/625. This comparison uses only one-vertex exchanges, so no estimate of the probability of a complete random transversal is required.
