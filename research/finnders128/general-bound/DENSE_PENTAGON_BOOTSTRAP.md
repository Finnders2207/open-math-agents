# A sparse half above edge density 2362/11895

Every triangle-free graph G on n vertices with at least (2362/11895)n² edges contains floor(n/2) vertices spanning at most n²/50 edges. The coefficient 1/50 is sharp. The edge condition is (1/5−17/11895)n², approximately 0.1985708281n². The high-density theorem of Norin and Yepremyan gives a positive interval below 1/5. This argument obtains the displayed interval by improving a pentagon of large degree sum. [Norin and Yepremyan, Theorem 1.2](https://arxiv.org/abs/1311.5818)

Put q=1/61 and δ=17/11895. Normalize masses by n and edges by n². If the independence ratio is at least 2/5, use Razborov's theorem. Otherwise each vertex degree divided by n is below 2/5, since its neighbourhood is independent. Define D(v)=2/5−deg(v)/n. Its mean is at most 2δ. [Razborov, Corollary 3.7](https://arxiv.org/pdf/2104.09406)

## A first pentagon of large degree sum

The set H of vertices with D(v)≤10δ has mass at least 4/5 by the mean bound. Its induced graph cannot be bipartite, since the larger bipartition class would be independent of mass at least 2/5. Take a shortest odd cycle in H, of length k. If k≥7, every vertex of H has at most two neighbours on the cycle. For a vertex outside the cycle with three or more neighbours, the successive gaps between its cycle neighbours are at least two. Some gap is odd and has length at most k−4, giving a shorter odd cycle through the vertex. For a vertex of the cycle use that a shortest odd cycle has no chord. An arbitrary vertex outside H has at most k/2 neighbours on the cycle by triangle-freeness.

Writing z₀≤1/5 for the mass outside H, the mean normalized degree of the cycle vertices in the original graph is then at most 2(1−z₀)/7+z₀/2≤23/70, whereas each has degree at least 2/5−10δ>23/70. Thus k=5. In particular the minimum r of Σ_(v∈C)D(v) over all pentagons C satisfies r≤50δ.

## Improving the pentagon

Choose a pentagon attaining r. A vertex has at most two neighbours on it. Vertices with exactly two neighbours fall into five core classes, labelled i when their neighbours on the cycle are i−1 and i+1. Two incompatible labels (equal or distinct nonconsecutive) have a common cycle neighbour, so the induced core maps to a pentagon. The remaining vertices have total mass z≤r. Indeed the mean over all vertices of two minus their number of neighbours on the pentagon is exactly r.

If r≤q, the [vertex-deletion theorem](PENTAGON_VERTEX_DELETION.md) proves the result. Suppose r>q. Write w_i for the five core class masses and p=1/5−r. Their nonconsecutive pairs are independent. Each class has mass at least 1/5−z≥p because the other four classes partition into two nonconsecutive pairs. All classes are positive since r≤50δ<1/5.

Let T denote the complete pentagon on these five core classes, and write M for the missing permitted edge mass in the core. Put h_i=2/5−w_(i−1)−w_(i+1)≥0. Their sum is 2z. The template edge density satisfies

    2e(T) = (2/5)(1−z) − Σ_i w_i h_i
          ≤ (2/5)(1−z) − (1/5−z)2z.

The removed vertices have degrees at most 2/5, so the original core has edge mass at least 1/5−δ−2z/5. Subtraction gives M≤z²+δ.

Choose one vertex independently and uniformly from each core class. The probability of failing to obtain all five cycle edges is at most M/p² by a union bound over the five consecutive class pairs. The expected sum of the five deficits is at most 2δ/p, since all deficits are nonnegative and the class masses are at least p. Every successful choice has sum at least r by minimality. Consequently

    r(1−(r²+δ)/p²) ≤ 2δ/p.

Substituting p=1/5−r gives F(r)≤0 for the concave quadratic

    F(u) = u(1/25−2u/5+δ) − 2δ/5.

But F(q)=0, F(50δ)>0 and q<50δ. Concavity gives F(r)>0 throughout q<r≤50δ. This contradiction shows that the chosen pentagon leaves at most q mass outside its core. Applying the vertex-deletion theorem completes the proof, including at the stated density threshold. [Exact constants and integral box certificate](check_pentagon_deletion.py)
