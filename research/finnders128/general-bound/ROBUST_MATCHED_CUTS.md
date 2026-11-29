# An explicit crossing-density threshold for sparse halves

Let X,Y be nonempty parts of a finite triangle-free graph. If at least **49.999%** of all possible crossing edges are present and each induced part has a matching covering at least **99.999%** of its vertices, a set of floor(n/2) vertices spans fewer than n²/50 edges. Fractional matchings with the same average coverage also suffice. With perfect fractional matchings the weaker crossing-density threshold **0.4999799** gives the stronger edge bound **0.01998 n²**. All estimates are uniform in the part sizes. This makes the tolerance for matchings in the [earlier cut theorem](MATCHED_CUTS.md) explicit.

## Completing pairs

First suppose the parts have fractional perfect matchings. We use probability measures within each part, with global masses x and b=1−x, where Y is the larger part. More generally the proof permits finite weighted vertex sets, provided there is a distribution on internal edges in each part such that a uniformly chosen endpoint has the prescribed vertex distribution. For an ordinary finite graph choose each edge proportionally to its fractional matching weight.

Replace each part by the space of pairs consisting of the sampled edge and one of its two endpoints. Call the other choice on the same edge its mate. Project to the chosen endpoint when testing original adjacency. A pair of sampled edges from opposite parts has four possible crossing entries. The original entries form a partial matching by triangle-freeness. Complete it to any two-edge perfect matching within that block. Let S be the resulting crossing sign matrix, +1 for a completed edge and −1 otherwise. Its sign reverses under either mate operation. Its rows and columns have mean zero. Only crossing edges were added. Every half profile on the lifted space bounds the original optimum from above by averaging its selection over copies of each original vertex. Edge costs in the original graph factor over independently sampled copies before this averaging.

Let e=1/2−u, where u is the original crossing density. For a lifted vertex i write e_i for the proportion of new crossing entries incident to it. On either side the mean of e_i is e. Each original independent set has mass at most half of its part, since a sampled internal edge can have at most one endpoint in that set. In particular each internal degree d_i in the part's own probability units is at most 1/2. For original adjacent vertices i,j of the same part let h_ij be the probability over one opposite-side root that their completed signs agree. Their original crossing neighborhoods are disjoint. Each completed neighborhood has mass 1/2, so h_ij is twice the mass of their intersection and h_ij≤2(e_i+e_j). Writing A for the original internal adjacency on either side gives

    E_ij A_ij h_ij ≤ 4 E_i d_i e_i ≤ 2e.                       (1)

The completed crossing signs will determine our choices. All internal edges are counted using the original adjacency.

## One half entirely in Y

Write p=E_ij A_ij in Y. Take a random X root and let R be its completed neighborhood in Y. Retain all of Y outside R and omit a fraction t=(b−x)/b of R. This leaves a half. For any internal Y-edge the probability both endpoints belong to R is h_ij/2. Both endpoints have marginal 1/2. Expanding the retained product and using (1), the normalized minimum half cost β satisfies

    β ≤ xb p/2 + (b−x)²e/2.                                    (2)

## Choosing signs in Y from k sampled rows

Take k≥2 independent X roots. For each Y vertex record its k crossing signs and group the records up to simultaneous sign reversal. Let v_g be the mass of each group, τ_i its orientation at vertex i relative to a representative, and Q=Σv_g². The two orientations have equal mass because of the mate operation. Choose independent fair signs ε_g for the groups and put o_i=τ_i ε_g. Selecting o_i=+1 takes exactly half of Y.

For fixed roots let D be the ordered mass of internal Y-edges whose records fail to be opposite. By a union bound and (1), E D≤2ke. The total ordered mass of all opposite-record pairs is Q/2. Hence p≤D+Q/2. Also the expected internal cost of this selection in global units is at most b² E D/4≤b²ke/2, since for a bad edge the probability of selecting both endpoints is at most 1/2.

For an X vertex w put C_wg=E[S_wi τ_i | i in g] and B_w=E_i S_wi o_i. Conditional on the sampled rows, B_w=Σ_g ε_g v_g C_wg. Write H_w=Σ_g v_g²(1−C_wg²). The sharp real Khinchin inequality gives E_ε|B_w|≥sqrt((Q−H_w)/2). [Szarek, Studia Mathematica 58 (1976)](https://www.impan.pl/en/publishing-house/journals-and-series/studia-mathematica/all/58/2/101277/on-the-best-constants-in-the-khinchin-inequality)

To bound H_w, take two independent Y columns whose correlation across X is ρ and put z=(1+ρ)/2. Their sampled records agree with probability zᵏ and are opposite with probability (1−z)ᵏ. In the pair expansion of H_w the contribution averaged over w and the sampled rows is therefore 2[(1−z)zᵏ+z(1−z)ᵏ]. Indeed the signed product S_wi S_wj is multiplied by +1 for agreeing records and −1 for opposite records, and unrelated records contribute zero. The maximum of (1−z)z^(k−1) on [0,1] is c_k=(1−1/k)^(k−1)/k. The displayed contribution is at most 2c_k by applying this maximum and its reflection with coefficients z and 1−z. Thus E H_w≤2c_k.

For y≥0 and p>0, sqrt(y)≥sqrt(p)−(p−y)_+/sqrt(p). With y=(Q−H_w)/2 we have (p−y)_+≤D+H_w/2. It follows that

    E|B_w| ≥ sqrt(p)−(2ke+c_k)/sqrt(p).                         (3)

## Selecting the X half with controlled internal cost

Fix a width λ>0. Choose a common threshold U uniformly in [0,λ], an independent uniform Y root j and an independent fair sign ξ. Give w in X sign s_w=−sign(B_w) if |B_w|≥U, and otherwise s_w=ξ S_wj. The event U=0 has probability zero. Mate signs are opposite, so s_w=+1 selects half of X. The completed crossing cost is xb[1+E_w s_w B_w]/8: this follows by expanding (1+S_wi)(1+s_w)(1+o_i)/8 using zero row and column means and equal orientation masses. Averaging over U and ξ gives

    E s_w B_w = −E[|B_w| min(1,|B_w|/λ)] ≤ −E|B_w|+λ/4.

For an internal X-edge ww', |B_w+B_w'|≤2h_ww'. If the two fields have opposite signs, their deterministic choices are opposite whenever both exceed the threshold. The interval where only one exceeds it has length at most |B_w+B_w'|. If the signs coincide, the entire threshold interval where either choice is deterministic has length at most max(|B_w|,|B_w'|)≤|B_w+B_w'|. These arguments include zero fields. When both choices use the fallback, the probability of equal signs is h_ww'. Thus the probability of equal output signs is at most (1+2/λ)h_ww'. Simultaneously negating every ε_g and ξ reverses both output signs without changing their joint law. The probability of selecting both endpoints is half the probability of equal signs. Equation (1) now bounds the expected internal X cost by x²(1+2/λ)e/2.

Combining this with the Y cost and (3) gives the second bound

    β ≤ xb[1−sqrt(p)+(2ke+c_k)/sqrt(p)+λ/4]/8
        + e[b²k+x²(1+2/λ)]/2.                                  (4)

## Constants and unmatched vertices

Use T=0.01998, E=0.0000201, k=72, and λ=0.03. Suppose e≤E and β>T. Equation (2) implies p>8T−4E, since xb≤1/4 and (b−x)²≤1. In (4) lower-bound sqrt(p) by 39969/100000. The resulting right side, with e replaced by E, is a concave quadratic in x. Completing its square bounds it strictly below T. The companion [rational check](check_matched_robust.py) verifies the square-root comparison and the discriminant with exact fractions.

Finally let the matchings in the original parts have incident weights at most one and average incident weights at least 1−s, where s=1/100000. Retain at each vertex the fraction of its original mass equal to its incident weight. In either remaining part, after normalization, sampling an edge proportionally to its matching weight and then a fair endpoint gives precisely the remaining vertex distribution. The retained fraction m of all possible crossing pairs is at least (1−s)². At most 1−m of the original crossing edge mass was lost in within-part product units. If the original crossing density is at least 1/2−s, the remaining crossing deficit is at most [s+(1−m)/2]/m≤E. Relabel the parts by their remaining sizes before applying (2) and (4).

At most a fraction s of global vertex mass was removed. A half of the remainder costs at most T in original global units. Refill at most s/2 of mass, paying at most s/4 since the selected neighbor mass never exceeds 1/2. The final cost is at most 0.0199825, strictly below 1/50. A mass transfer between two fractional coordinates of an unweighted graph has concave quadratic edge cost, so repeated endpoint rounding and dropping a last fraction gives the required floor-sized set.

## Detecting near-perfect matchings from independent sets

There is also an explicit criterion which requires only crossing density and the two independence numbers. Suppose s,t≥0, every independent set in either part occupies at most a 1/2+s fraction of that part, and u≥1/2−t. Each part has a fractional matching leaving at most 4s+2t of its vertex fraction uncovered. In particular the half bound applies whenever t≤1/100000 and 4s+2t≤1/100000. One example is s=t=1/600000.

To prove this, fix a part P with normalized counting measure. For v in P write r_v for its neighbor fraction in the other part. Its mean is u and r_v≤1/2+s by independence there. Hence E(1/2−r)_+≤t+s. For any independent U in P let N be its open neighborhood within P and L=P outside U and N. Add to U those vertices of L adjacent to a uniform opposite root. The resulting set is independent. Its expected mass is at least |U|+|L|/2−(t+s), where masses are fractions of P. Comparing with 1/2+s gives |U|−|N|≤4s+2t.

In the bipartite graph consisting of a left and right copy of P, join two copies whenever their originals are adjacent in P. For an arbitrary left set A, the independent set U=A outside N(A) has N(U) contained in N(A) outside A. Therefore |A|−|N(A)|≤|U|−|N(U)|. The deficiency form of Hall's theorem gives a matching of size at least (1−4s−2t)|P| in vertex-count units. Give each directed matched pair weight 1/2 on the corresponding original edge, adding the two contributions if both directions occur. Each original incident weight is at most one, and the average is the covered left fraction. This proves the criterion.
