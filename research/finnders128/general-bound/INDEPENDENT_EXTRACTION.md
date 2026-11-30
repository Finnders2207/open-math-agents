# Independent sets forced by failure of the sparse-half bound

Let G be triangle-free on n vertices. If every set of floor(n/2) vertices spans more than n²/50 edges, its independence ratio satisfies each applicable row.

| Ordered density 2e(G)/n² at most | Independence ratio strictly below | Witness |
|---|---|---|
| 0.193 | 0.240 | [Eight stages](extract-193_1000.json) |
| 0.1935 | 0.241 | [Nine stages using two induced-set inequalities](extract-1935-241.json) |
| 0.194 | 0.244 | [Eight stages](extract-97_500.json) |
| 0.195 | 0.248 | [Eight stages](extract-39_200.json) |
| 0.200 | 0.270 | [Five stages](extract-1_5.json) |

The same bounds apply to the maximum degree divided by n because each neighborhood is independent. For example, a triangle-free graph of ordered density at most one fifth with an independent set on at least 27% of its vertices has a sparse half. The density or independence hypotheses are inclusive at both endpoints.

## Extracting another independent set

Use vertex mass one and divide unordered edge counts by n². An independent class can be trimmed to any specified smaller mass by splitting vertices into twins with the same neighbors and no edges between twins. A fractional half averages back onto the original vertices, preserving its mass and edge cost. Transferring equal mass between two fractional vertices makes the edge cost a concave function of the transfer, so a cheaper endpoint removes at least one fractional coordinate. Discarding a possible final fractional coordinate gives the desired ordinary floor-sized set.

Suppose disjoint independent classes of masses a₁,…,aₖ are available. Write R for the remaining vertices and r for their total mass. Write wᵢⱼ for the edge mass between two blocks and w for the edge mass inside R. For any vertex x, its neighbors in R form a candidate for the next independent class. If no such class reaches mass b, every wᵢR is at most baᵢ by averaging over class i. Averaging inside R gives 2w≤br. These are the degree inequalities for that stage. At the final stage b=1, so they hold automatically.

Fix any selection of fractions fᵢ on the independent classes and z on R with total mass one half. Its cost is Q=Σ fᵢfⱼwᵢⱼ+Σ fᵢzwᵢR+z²w. Failure requires Q≥1/50. A sharper inequality follows by partitioning R into k' equal parts. Let C=35/48 in general and C=1/2 for k'=3. The total internal edge mass in the parts is at most Cr²/(2k'²). Apply weights consisting of floor(k'z) ones, the fractional part of k'z, and zeros, uniformly permuted. Each vertex still has expected weight z. Two distinct parts have covariance −v/(k'−1), where v=z(1−z)−{k'z}(1−{k'z})/k'. The expected cost is therefore at most

    Q − [v/(k'−1)] [w − Cr²/(2k')].

This upper bound must also be at least 1/50. The value k'=0 in a certificate denotes the original uniform trial. The general balanced-part proof and its three-part input are given in the [partition note](EQUITABLE_PARTITION_POTENTIAL.md).

The sum of all edge masses is at most half the density ceiling. A cross-block mass lies between zero and the product of its block masses. The internal mass w lies between zero and r²/4 by weighted Mantel. For each stage the certificate supplies positive integer multipliers for selected half, degree and density inequalities. The verifier writes them with left side at most zero, sums them, then computes the minimum of that affine expression over the box of possible block edge masses. A strictly positive minimum proves that stage's assumptions inconsistent. Thus each intermediate stage forces a new independent class in R. The final stage contradicts failure itself.

For density one fifth, the forced successive masses are 0.270, 0.185, 0.132, 0.095 and 0.074. The first four stages construct the next class and the fifth forces the half. For 0.193 the masses are 0.240, 0.175, 0.127, 0.097, 0.075, 0.061, 0.048 and 0.041. Run the standard-library checker from this directory with assertions enabled.

    python3 check_independent_extraction.py extract-193_1000.json extract-97_500.json extract-39_200.json extract-1_5.json

## The first set may itself contain edges

The first marked class A need only have the indicated mass. If its internal edge mass is w₀, the density expression increases by w₀, and the cost of each half increases by f₁²w₀. All degree inequalities used to extract subsequent independent classes continue to hold, since they count edges into R. In a given stage, let m>0 be the verified minimum before adding w₀. Let c be the density multiplier minus the sum of the half multipliers times their respective f₁². The same contradiction holds when m+cw₀>0. The checker evaluates this exactly at every stage. The following slightly rounded-down tolerances allow equality.

| Ordered density ceiling | Fraction in A, at least | Edges inside A divided by n², at most |
|---|---|---|
| 0.193 | 0.240 | 0.0000067 |
| 0.194 | 0.244 | 0.0000057 |
| 0.195 | 0.248 | 0.0000046 |
| 0.200 | 0.270 | 0.0000086 |

A larger core can be trimmed to the stated mass, with its internal edge cost decreasing. The conclusion in each row is the existence of a sparse half. In the first row there is also an unrestricted eight-position proof, as follows.

## Unrestricted density through 0.193

For 77/400≤2e(G)/n²≤193/1000, failure of the sparse-half conclusion forces every degree below 6n/25 by the eight extraction stages. Under that cap, the [410-term flag certificate](eight-193_1000.json) gives a contradiction on every eight-vertex type by the [recursive cut argument](RECURSIVE_PARTITIONS.md). The checker first verifies the referenced extraction proof, then averages the rational inequalities over all 4,682,270 labeled triangle-free eight-vertex graphs, sampling positions with replacement from G. All 410 class averages are strictly negative. Combined with the previous intervals this proves the conjectured half bound for all ordered densities at most **193/1000**. Run the following command with assertions enabled.

    python3 check_capped_flags.py eight-193_1000.json

## A cut with a three-colorable side

Write T=1/50. If the ordered density is at most 1/5 and all halves cost more than T, every bipartite induced subgraph has mass strictly less than 1/2. Indeed, for disjoint independent classes A,B of mass below 1/2, take all of A, none of B, and a constant fraction p of the remaining vertices to reach a half. Mixing with the complement in proportions 1−p and p gives expected cost p(1−p)(E−J), where E is total edge mass and J is mass between A and B. Failure implies J<E−4T≤T. If A∪B had mass at least 1/2, taking a half within it would already cost at most J. An independent half also solves the problem directly.

Consider a cut whose larger side L has mass r=1/2+h and is three-colorable. Each of its three independent colors has mass at least h, since its other two colors together form a bipartite set of mass below 1/2. Choose one color with probability equal to its proportion of L and delete mass h uniformly within that color. Every vertex of L is deleted with probability h/r, and the deleted set is independent. If J is the edge mass on L, the retained half costs (1−2h/r)J in expectation. Thus J>Tr/(1−r). The saving over uniform selection is (h/r)²J, at least Th²/[r(1−r)]. Complementing the trial preserves the saving. The case r=1 is impossible since each pair of the three colors has mass below 1/2.

For a side defined by its adjacency patterns to fixed roots, support in the union of three root neighborhoods gives a three-coloring by assigning each vertex to one incident root. This applies to either shore and also to fractional pattern membership by splitting twins. In the scalar lower line of the [recursive cut calculation](RECURSIVE_PARTITIONS.md), the three-colorable larger shore supplies an additional choice of gain 16Trh²/(1−r). The other orientation uses the existing general gain. The [signed lower line](three_color_cut_rows.py) bounds these two branches separately using exact fractions on each imbalance interval.
