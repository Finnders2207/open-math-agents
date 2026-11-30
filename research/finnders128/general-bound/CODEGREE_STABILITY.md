# Sparse halves from concentration of codegrees at nonadjacent vertices

There is an absolute ε>0 with the following property. Suppose G is triangle-free on n vertices. Choose x,y,z independently and uniformly. Write d(x)=|N(x)|/n, c(x,y)=|N(x)∩N(y)|/n and l(x,y)=|N(x)△N(y)|/n. Form the nonnegative statistic

    D(G) = E[ 1_{xy,xz both nonedges} l(x,y) l(x,z) (c(x,y)−c(x,z))² ].

If D(G)≤ε, some floor(n/2) vertices span at most n²/50 edges. Neither regular degrees nor a prescribed common codegree are required. The factors l allow twins, vertices with identical neighbourhoods, to have an exceptional codegree. The comparison at x allows the typical value to depend on x.

There is also stability. For triangle-free graphs with D→0 and normalized minimum fractional half cost β≥1/50−o(1), the edit distance to the nearer balanced pentagon or Petersen blow-up is o(n²), allowing rounded class sizes. In particular at normalized average degree tending to 3/10 only the Petersen alternative remains. Here β uses unordered edges and fractions of total mass exactly one half. Rounding a fractional half to the floor-sized set does not increase cost.

## Passing to a limit

Use graphon compactness in the cut metric to take a limit W on an atomless standard probability space. Triangle-freeness gives W(x,y)c(x,y)=0 almost everywhere, where d(x)=∫W(x,z)dz and c(x,y)=∫W(x,z)W(y,z)dz. Set l=d(x)+d(y)−2c. It is nonnegative: the integrand is u(1−v)+v(1−u). Equality forces the two rows to agree almost everywhere and take only zero-one values.

In D replace nonedge indicators by (1−W(x,y))(1−W(x,z)). The resulting expression is continuous in cut distance. Indeed expand the polynomial, giving each degree or codegree factor its own integration vertex. Each term is a simple graph homomorphism density on at most seven vertices; all edges to an auxiliary vertex have distinct named endpoints. This also handles repeated vertices in the finite independent sampling. Fractional half cost is cut-continuous by evaluating the kernel on a half-sized set squared in a common atomless representation, then taking infima. Thus it suffices to classify triangle-free kernels with D=0 and β≥1/50. [Graphon compactness and counting](https://arxiv.org/abs/math/0702004)

## Local codegrees give a common value

For each x put a weight (1−W(x,y))l(x,y) on comparison vertices y. The vanishing statistic says that under this weight the variance of c(x,y) is zero for almost every x. Let m(x) be its weighted mean when the weight has positive integral, and zero otherwise. Whenever W(x,y)<1 and l(x,y)>0, we have c(x,y)=m(x)=m(y) almost everywhere on that region. If l(x,y)=0, the two binary rows are identical and give the same weighted mean with the same convention, so m(x)=m(y) there too.

If m is not constant almost everywhere, cut its values at a threshold leaving positive mass on both sides. The kernel equals one almost everywhere between the sides. Triangle-freeness forces both sides to be independent, giving a complete bipartite kernel and β=0. Hence assume m=μ almost everywhere. If μ>0, W is zero-one almost everywhere. Indeed a pair with 0<W(x,y)<1 has c(x,y)=0 by triangle-freeness; it cannot have l=0 unless both rows have degree zero, a null exception on edges. But then c=μ on the pair, a contradiction.

If μ=0, almost every pair with c(x,y)>0 consists of identical binary rows: triangle-freeness makes W(x,y)=0 there and l must vanish. Almost every nonzero-degree x satisfies ∫c(x,y)dy=∫W(x,z)d(z)dz>0 by Fubini. Its binary twin class therefore has positive mass. There are at most countably many such classes, and the remaining rows have degree zero. Between classes the adjacency is constant by symmetry. Every class has at most one neighbour class: two classes sharing a positive-mass neighbour would have positive codegree and would coincide. This is a disjoint union of complete bipartite components and isolates, hence has an independent half.

## Commuting the adjacency operator with its square

Now W is binary and μ>0. Let T be its integral operator and J the constant-one kernel. Let E(x,y) indicate identical rows in L², and let w(x)=∫E(x,y)dy, the mass of x's twin class. Identical nonzero rows are nonadjacent for almost every such pair since their codegree is positive. Zero rows are nonadjacent as well. With K the operator having kernel (d(x)−μ)E(x,y), we have

    T² = μ(J−T) + K.

This follows by checking adjacent pairs (codegree zero), distinct nonadjacent rows (codegree μ), and identical rows (codegree d(x)). Symmetry makes W constant along a positive-mass twin class in either coordinate, up to null sets. Fubini then gives kernels (TK)(x,y)=W(x,y)h(y) and (KT)(x,y)=h(x)W(x,y), with h(x)=w(x)(d(x)−μ). Null-mass classes contribute zero to either integral. Commuting T with T² now gives

    μ(d(x)−d(y)) + W(x,y)(h(y)−h(x)) = 0   almost everywhere.

Consequently nonedges have equal endpoint degrees. If d is nonconstant, a threshold separating degree values again gives a complete bipartite graph. Otherwise d is constant. If d≤μ, then every positive codegree is d and forces identical binary rows, so the disjoint-bipartite argument applies. The only remaining possibility is 0<μ<d.

For distinct rows their squared L² distance is either 2d or 2(d−μ), almost surely. This implies that the row distribution is purely atomic: cover separable L² by countably many balls of diameter less than √(2(d−μ)); independent draws from the same ball agree almost surely, making the conditional distribution in each ball of positive probability a point mass. We thus obtain countably many positive-mass twin classes. Distinct nonadjacent classes have a common neighbour class because μ>0, so the graph on classes is connected. Along each edge the operator identity gives h(x)=h(y). Since d−μ>0, the class masses are equal everywhere. They sum to one and are positive, so there are finitely many. The graph is a uniform blow-up of a finite triangle-free strongly regular graph: every class has the same number of neighbours and every distinct nonadjacent pair has the same number of common neighbours.

## Equality and finite graphs

Razborov's proof for triangle-free strongly regular graphs gives strict cost below 1/50 except at the pentagon and Petersen graph. We spell out the strictness. Use q,c,k,N as in his Section 4.4, with c the ordinary common-neighbour count. Beyond complete bipartite graphs and the pentagon, q≥1, 1≤c≤q(q+1), k=(q+1)c+q², and N=1+k(k−1+c)/c. For q≥4 the ordered density is at most 29/196 by the monotonicity proved there, so a uniform fractional half costs at most 29/1568<1/50. For q=3, each of the twelve possible values of c gives strict cost by his regular-graph inequality (12); the largest is 11/560. For q=2, c=1 has density 7/50, c=3,5 are excluded by the parameter conditions, and the Gewirtz, M22 and Higman–Sims cases have explicit strict halves in that paper. For q=1 the graphs are Petersen and Clebsch. In Clebsch the two neighbourhoods of an edge, omitting its endpoints, give eight vertices spanning four edges out of the normalization 16². [Razborov, Section 4.4](https://arxiv.org/pdf/2104.09406) · [Exact parameter and finite checks](check_codegree_stability.py)

Both remaining uniform templates have β=1/50. In Petersen every independent four-set is a star of pairs on a five-element set, and adding a fifth pair introduces at least two edges. A five-set with at most one edge would contain such a four-set. In the pentagon fill two fibres and half a third after pairwise rounding on the five equal fibres. If the two full fibres are adjacent the cost already exceeds 1/50; if independent, at least one meets the third, and one such adjacency attains the bound.

Cut convergence to either of these finite zero-one templates implies edit distance o(n²) from nearly balanced blow-ups. Each rectangle's L¹ discrepancy is its absolute signed integral because the template is constant zero or one there. Vertex cells split by an alignment can be assigned independent labels in proportion to their intersection masses, giving o(n²) expected discrepancies and class sizes within o(n) of the target with high probability. Moving o(n) vertices balances the sizes. At the pentagon the unordered edge density tends to 1/5; near Petersen the edit-distance stability theorem applies directly. Theorems 1.2 and 6.3 of Norin and Yepremyan supply an exact sparse half in both situations. A sequence of counterexamples with D→0 would yield one of these limits and hence a contradiction. Constant bounded orders cause no exception, since a counterexample has fractional cost strictly greater than 1/50, preserved by balanced blow-up. [Norin and Yepremyan](https://arxiv.org/abs/1311.5818)

For a regular graph of positive normalized degree d<1/2 the conclusion also gives a moment constraint. Let M₂=t(C₄) and M₃=t(K₂,₃), the means of c² and c³. For a counterexample, the nonnegative expression

    dM₂−M₃−(d³−M₂)²/[d(1−2d)]

is bounded below by some absolute positive constant. Indeed this expression is the minimum over m of E[1_{xy nonedge}(d−c(x,y))(c(x,y)−m)²]. Expand the square using E c=d² and c=0 on edges. Its quadratic coefficient is d(1−2d)>0. The inequality (a−b)²≤2(a−m)²+2(b−m)², l≤1 and l=2(d−c) give D at most eight times this minimum. This condition uses only two common-neighbour moments in addition to the degree. A separate five-vertex criterion using the five-cycle as well holds without any degree restriction. [Five-vertex gap and pentagon consequence](FIVE_VERTEX_CODEGREE_GAP.md)
