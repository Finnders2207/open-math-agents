# An explicit edge-density threshold for the sparse-half conjecture

Every triangle-free graph with at least (3997/20000)n² edges has a set of floor(n/2) vertices spanning at most n²/50 edges. There are no hypotheses on its chromatic number or maximum degree. This gives an explicit value γ=3/20000 in the high-density statement of Norin and Yepremyan's Theorem 1.2. The argument uses Häggkvist's strict three-eighths minimum-degree theorem and Razborov's independence bound. [Norin and Yepremyan](https://arxiv.org/pdf/1311.5818) · [Häggkvist, Odd cycles of specified length in nonbipartite graphs](https://doi.org/10.1016/S0304-0208(08)73552-7) · [Razborov, Corollary 3.7](https://arxiv.org/pdf/2104.09406)

Give vertices total mass one. If the independence ratio is at least 2/5, Razborov's theorem supplies the desired half. Otherwise every degree is less than 2n/5. The mean deficit of normalized degrees from 2/5 is at most 3/10000 by the edge hypothesis. For 1≤j≤49 set

    τ_j = j/2000,   q_j = min(floor((1830−19j)/10), 399−8j)/10000.

Let z(s) be the mass of vertices whose deficit exceeds s. Its integral over nonnegative s equals the mean deficit. There must be a j with z(τ_j)≤q_j. Otherwise monotonicity gives an integral greater than Σ q_j/2000 = 6019/20000000 > 3/10000. Fix this j, put τ=τ_j and q=q_j, and call the vertices of deficit greater than τ low. Their mass z satisfies z≤q.

The remaining graph has minimum degree at least (2/5−τ−z)n, which exceeds 3(1−z)n/8 because τ+5q/8<1/40. Häggkvist's theorem gives a homomorphism of the remaining graph to a five-cycle. Use the five preimages as core classes L_i, indexed cyclically.

Write s_i for the mass of L_(i−1) together with L_(i+1). This set is independent, so s_i≤2/5. Since |L_i|=1−z−s_(i−2)−s_(i+2), every class has mass at least p=1/5−q. Every core vertex in L_i misses at most t=τ+q mass in its two permitted core classes: its overall degree is at least 2/5−τ, at most z can come from outside, and the available mass is s_i≤2/5.

For a low vertex, call a core class strong if it has more than t mass of neighbours there. The vertex has no neighbours in either class consecutive to a strong one. Indeed any such neighbour misses at most t mass of the strong class, giving a triangle. Thus there are at most two strong classes. If there are two, assign the low vertex their common neighbouring label. Every incompatible core class is then completely avoided. If there is only one strong class i, assign label i+1. The only incompatible core class it can see is i−2, with neighbour mass at most t. If there are no strong classes, leave the vertex unlabelled. Its total degree is at most 5t+q in normalized units.

## Ten half selections and their edge costs

Write x_i for the resulting five class masses, including assigned low vertices, and write Z≤q for the total unlabelled mass. Include every unlabelled vertex in all ten selections. For each unordered nonconsecutive pair a,b choose both classes in full. For each of the two possibilities choose one extra class adjacent to exactly one of a,b (excluding their common neighbour), and take the remaining mass 1/2−Z−x_a−x_b there. The ten choices receive equal probability. With U=x_a+x_b in the full pair, the mean edge cost on the completed five-cycle template is

    mean[U(1/2−Z−U)/2] = 1/50 − 7Z/50 + 3Z²/25 − Var(U)/2,

since mean U=2(1−Z)/5. The partial inclusion fraction lies between l=(1/10−q)/(1/5+q) and h=(1/2−2p)/p. To see the lower bound, let w denote the mass of labelled low vertices in the partial class. The two full core classes together are independent, so their mass is at most 2/5. Thus U+Z≤2/5+z−w and the remaining mass is at least 1/10−q+w. Each core class has mass at most 2/5−p=1/5+q by pairing it with a nonconsecutive core class. Hence the partial fraction is at least (1/10−q+w)/(1/5+q+w)≥l. The upper bound follows from U≥2p and partial capacity at least p. All 49 choices give 0<l≤h<1.

Write π_ab for the expected product of the two inclusion fractions at any labels a,b. For each template edge exactly two of the ten choices include both endpoints, one full and the other partial, hence π_ab≥l/5. For distinct nonconsecutive labels, two choices select both in full and two select one partially, giving π_ab≤I=(1+h)/5. For a repeated label, four choices select it in full and two partially, so π_aa≤S=(2+h²)/5 and S/2≤I.

## Paying for edges inconsistent with the template

For a labelled low vertex u and a core class L_c permitted by its assigned label, denote the missing neighbour mass there by d_uc. Let D be their sum integrated over low vertices. These missing edges reduce the expected cost by at least (l/5)D. No edges inside the core violate the cycle labelling. If labels a,b of an actual edge are incompatible, let k be the number of common permitted core classes. This number is one for distinct nonconsecutive labels and two for identical labels.

For an edge between two labelled low vertices u,v, triangle-freeness makes their neighbourhoods in any such class disjoint, so d_uc+d_vc≥p. Bound its inclusion product by π_ab Σ_c(d_uc+d_vc)/(kp). Summing over the opposite endpoint costs at most (qI/p)D, since π_ab/k≤I.

For a labelled low vertex u with a core neighbour v in an incompatible class b, the strong-class argument gives at most one such class b. Its label differs from u's label and the pair has just one common permitted class c. Since v misses at most t there, d_uc≥p−t. The total mass of these neighbours v is at most t, so their contribution after summing over u is at most t I D/(p−t). The rational parameters give

    q I/p + t I/(p−t) < l/5.

Each labelled vertex has expected inclusion at most K=(2+h)/5, since it appears fully in four trials and partially in two. As K≥1/2, the expected cost of edges touching unlabelled vertices is at most K times their degree sum. An edge with both endpoints unlabelled is counted twice in that sum. Thus the cost is at most K Z (5t+q), and

    K(5t+q) < 7/50 − 3q/25.

The saving 7Z/50−3Z²/25 covers this cost. The missing edges therefore pay for all edges inconsistent with the template. Some fractional half on the original graph has cost at most 1/50. Moving occupancy between two partial vertices makes cost affine or concave in the transferred mass and permits rounding to floor(n/2) vertices at no extra cost. [Exact constants and trial incidence counts](check_dense_pentagon.py)
