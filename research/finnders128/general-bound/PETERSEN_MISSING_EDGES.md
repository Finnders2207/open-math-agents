# Sparse halves from a nearly complete Petersen pattern

Partition a triangle-free graph on n vertices into ten equal classes, indexed by the two-element subsets of a five-element set. Count the missing edges between classes with disjoint indices, counting every pair of vertices once. If at most n²/30000 such edges are missing, some floor(n/2) vertices span at most n²/50 edges. The hypothesis places no upper bound on the number of edges between intersecting classes or within a class. Equality for the minimum fractional half forces the graph to be a balanced blow-up of Petersen, possibly with a different partition from the one supplied.

There is a separate vertex version. If an induced balanced Petersen blow-up contains at least 24n/25 vertices, the remaining vertices can have arbitrary neighbours subject only to triangle-freeness, and the same conclusion and equality classification hold.

Norin and Yepremyan prove an existential edit-distance neighbourhood of Petersen in their Theorem 6.3. Their proof of Lemma 6.1 uses twenty halves on Petersen extended by five independent star centres. We use their ordered-pair indexing, select just one star centre in each half, and quantify the savings on missing edges. [Norin and Yepremyan, Sections 4 and 6](https://arxiv.org/pdf/1311.5818)

## A distribution on twenty halves

Normalize the vertex mass to one and count unordered edge mass. Work with ten pair labels of capacities x_ab and five additional independent labels of capacities y_i, which we call spokes. Two pair labels are adjacent if disjoint. Spoke i sees the pairs containing i. Write Y=Σy_i and X=1−Y. For distinct symbols i,j put A_ij equal to the sum of the three pair masses avoiding both i and j. Take all three, take the whole spoke i, and take equal masses (1/2−A_ij−y_i)/3 from each of the three labels containing j and avoiding i. All other occupancies are zero. Suppose these twenty selections are feasible. Their costs on the completed template are

    C_ij = A_ij(1/2−A_ij−y_i)/3.

Indeed the selected six pair labels induce a three-edge matching and none meets spoke i. Average over the twenty ordered pairs. Let B_ij=(y_i+y_j)/2, let Var be variance over these choices, and let V_y be the variance of the five spoke masses under the uniform distribution on symbols. Then

    mean C = 1/50 − Y/100 − Y²/100 + V_y/32 − Var(A+B/2)/3
           ≤ 1/50 − Y/100 − Y²/200 − Var(A+B/2)/3.                (1)

Each pair label occurs in three of the ten unordered triples of labels, so mean A=3X/10. By symmetry mean(A y_i)=mean(AB). Completing the variance square gives the displayed identity, using Var(B)=3V_y/8 and V_y≤4Y²/25.

Here are bounds on the inclusion fractions that will be used below. Suppose x_ab≥p>1/12 and write e=1−10p. The fraction on a partially used label lies between

    l=(1/2−3p)/(3(p+e)) and h=(1/2−3p)/(3p).

To check the lower bound, write the capacity of that label as p+t. The three full pair labels and the full spoke use at most 3p+e−t. The lower estimate for the fraction is decreasing in t since 1/2−3p−e>p. Use t≤e. The upper bound follows from A≥3p. Here h<1 and l>0, proving feasibility. With p=1/12 the same argument gives non-strict feasibility.

Let π_ab be the expected product of inclusion fractions at labels a,b, also when a=b. For two disjoint pair labels the only possible full spoke index i is their omitted fifth symbol. Each of the four choices of j then makes one endpoint full and the other partial. Thus π_ab≥l/5 on allowed Petersen edges. Two intersecting distinct pairs can be selected for two choices of i. For each such i, the four choices of j give both full, two mixed, or both partial. For one repeated pair label there are three choices of i, with two full and two partial positions each. Consequently the upper bounds on these two types of forbidden edges are respectively

    I=(1+h)²/10,       S=3(1+h²)/10.

Any edge incident with a spoke is selected with expected product at most 1/5. Formula (1) in particular proves the sparse-half bound for all weightings on the fifteen labels with minimum pair capacity at least 1/12, without any hypotheses on the five individual spoke weights.

## Missing rectangles in an equal partition

Call a vertex light if it lacks at most τn neighbours in total across its three permitted classes in the original partition, where τ=1/200. Let the other vertices be heavy and let H be their mass. The sum of the missing degrees counts each missing edge twice. Within any one class this sum counts each missing edge at most once. Therefore

    H ≤ 1/75,     mass of each light class L_c ≥ p=7/75.

Two light vertices in incompatible classes cannot be adjacent: they have a common permitted class, and their missing degrees together are too small to eliminate every common neighbour there. This also holds if their indices coincide.

For a heavy vertex call a light class strong if more than τn of its vertices are neighbours. Its strong pair labels are pairwise intersecting. Otherwise a neighbour in one strong class, being light, sees a neighbour of the heavy vertex in a disjoint strong class, making a triangle. A pairwise intersecting family of pairs either shares a symbol or consists of the three pairs on a triple of symbols. Assign the vertex to a witnessing spoke in the first case (arbitrarily if there are no strong labels). In the second case assign it the pair complementary to the triple. It now sees at most τn vertices of each incompatible light class. The light vertices keep their original labels.

Apply (1) with these new capacities. In this case l=11/24, h=11/14. Actual edges outside the template that touch a spoke contribute at most (6τ+H)Y/5 to the expected cost: each spoke vertex can see at most six incompatible light classes weakly, and has at most Hn other heavy vertices available. This is strictly below Y/100 for Y>0, leaving a margin of at least Y/750.

It remains to pay for forbidden edges between vertices assigned pair labels. For a heavy pair-labelled vertex u and a disjoint core label c write d_uc for the normalized number of its missing neighbours in L_c. Write D for the sum of these quantities with the vertex mass included. Every one of these missing edges saves expected cost at least l/5. For a forbidden pair of pair labels a,b let k be the number of common permitted core labels. It is one for distinct intersecting labels and three for coincident labels. For an actual edge uv between them and any such c, triangle-freeness forces their neighbourhoods in L_c to be disjoint.

* If both endpoints are heavy, d_uc+d_vc≥p. Charge the expected cost of the edge across the k common labels in proportion to these upper bounds: its cost is at most π_ab Σ_c(d_uc+d_vc)/(kp), before multiplying by both vertex masses. For a fixed u,c the other endpoint has mass at most H in total, and π_ab/k≤I (also S/3≤I). The total cost of this kind is at most (H I/p)D.
* If only u is heavy, the light endpoint originally missed at most τ in L_c, so d_uc≥p−τ for each of these common labels. Split the edge's cost equally among those labels. For fixed u,c, the incompatible light labels sharing c with a consist of a itself and the two other pairs in the three-symbol complement of c. At most τ mass in each is adjacent to u. The charge is therefore at most τ(2I+S/3)d_uc/(p−τ), including the case of zero actual charge.

Together the debits per unit D are at most

    H I/p + τ(2I+S/3)/(p−τ) ≤ 8254/90895 < l/5.

The margin is at least 1873/2181480 per unit D. All other missing edges save nonnegative cost. Equation (1) proves the bound. Pairwise transfers round any fractional half to an ordinary floor-sized half without increasing its edge count.

If equality holds, the strict savings force Y=D=0 and Var(A)=0. The forbidden pair edges have zero total cost bound, and in fact are absent since every forbidden edge involving a heavy pair vertex would force some deficit. Every missing edge in a permitted rectangle would still give a strict saving. Finally constant A_ij forces constant pair weights: summing in j shows each symbol has the same incident pair mass d_i, and A_ij=X−d_i−d_j+x_ij then gives the claim. Conversely, the uniform Petersen template attains 1/50 by rounding to five of its ten equal labels, whose minimum edge count is two.

## Up to four percent arbitrary exterior vertices

Now start with a complete balanced Petersen core with ten classes of equal mass p=(1−q)/10, where q≤1/25 is the exterior mass. An exterior vertex can see only pairwise intersecting core labels, since disjoint classes are completely joined. Assign it a pair or spoke as before using every nonempty core neighbourhood. There are no forbidden edges touching a core vertex. The argument also applies if some permitted core edges are missing, provided those exterior neighbourhood labels are pairwise intersecting and the core has no forbidden edges.

Actual forbidden edges touching a spoke now cost at most qY/5. For pair-pair forbidden edges the preceding crude estimate can be sharpened by taking account of the exterior mass at each of their labels. In the rest of this calculation use **one core class as the mass unit**. The total exterior mass is at most e₀=5/12. Write t_a for the exterior mass assigned pair label a in these units. For label a the partial fraction lies between

    l_a=(L+t_a/3)/(1+t_a)  and  h_a=K/(1+t_a),
    L=(2−e₀/2)/3=43/72,        K=(2+e₀/2)/3=53/72.

Indeed the remaining mass before the three partial fills is at most 2+e₀/2 and at least 2−e₀/2+t_a. The formulas also ensure feasibility. For disjoint a,c we save at least (l_a+l_c)/10 per missing edge. For distinct intersecting a,b the upper bound is (1+h_a)(1+h_b)/10, and for a repeated label it is 3(1+h_a²)/10.

Fix an exterior vertex assigned label a and a core label c disjoint from a. Denote by b,d the two other pairs of symbols disjoint from c. After sharing each forbidden edge among its common classes as above (each now has mass one), its total charge coefficient on this vertex's missing neighbours in c is at most one tenth of

    t_a(1+h_a²) + (1+h_a)[t_b(1+h_b)+t_d(1+h_d)].

This is strictly less than l_a+l_c. For detail put g=t_b+t_d, G(g)=g(1+K/(1+g/2)). Concavity of t/(1+t) bounds the square bracket by G(g). Also g≤e₀−t_a−t_c and G′(g)≥m=1+K/(1+e₀/2)². Bound h_a by K and l_i below by L−(L−1/3)t_i. Subtracting l_a+l_c gives an upper bound with constant (1+K)G(e₀)−2L=−571/18792. The coefficient of t_a is 1+K²−(1+K)m+L−1/3<0, and that of t_c is still smaller. This proves the strict charge comparison. Restore the original units: changing all masses by a common factor multiplies both the missing-edge savings and the forbidden-edge costs by its square.

The spoke margin is strict when Y>0 because q/5≤1/125<1/100. The same argument as in the edit theorem gives the sparse half and its equality classification. [Arithmetic and incidence checks](check_petersen_missing_edges.py)

## Allowing an arbitrary central class in Clebsch

Assign mass r to the sixteenth Clebsch label, the centre adjacent to all five spokes and no pair label. The ten individual pair masses may now vary, subject to x_ab≥1/12. Then

    β ≤ 1/50 − 7r/150 − Y/100 − Y²/200 − Var(A+B/2)/3.

Equality at 1/50 again forces the uniform Petersen weighting. This is a full-dimensional sufficient condition. More generally one can allow x_ab≥1/14 provided 6 min(x_ab)+r≥1/2, with the bound (3) below.

Take the entire centre in every trial and reduce the three partial fills by r/3 each. Their residual mass R=1/2−r−A−y_i is nonnegative because the other seven pair classes have total mass at least 1/2. It fits into the three partial positions in equal shares since r+6 min(x_ab)≥1/2. The expected cost acquires the term rY/5 from the centre-spoke edges. Repeating the square completion with mean A=3(1−r−Y)/10 gives

    β ≤ 1/50 − 9r/100 − Y/100 + 7r²/100 + 13rY/50
             − Y²/200 − Var(A+B/2)/3.                              (3)

Under the 1/12 lower bound r+Y≤1/6, so 7r/100+13Y/50≤13/300, giving the first displayed estimate. Even in the larger 1/14 region r+Y≤2/7 and 7r/100+13Y/50≤13/175<9/100. The bound is strict as soon as r+Y>0, and otherwise the equality argument for A applies.
