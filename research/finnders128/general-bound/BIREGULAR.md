# The sharp sparse-half bound with one internally regular side

Let a triangle-free graph have a partition into nonempty parts X and Y, with |X|≤|Y|. Assume every vertex has exactly half of the opposite part as neighbors, and that G[Y] is regular. Then the graph has a set of floor(n/2) vertices spanning at most **n²/50** edges. Internal degrees in X are unrestricted. This is an elementary family theorem with the exact conjectured constant.

Write x=|X|/n, b=1−x. Both part sizes are even. Fractional selections of the required total mass can be rounded by the two-coordinate argument in RESULT.md. All costs below are divided by n².

Two adjacent vertices of Y have disjoint neighborhoods in X. Each sees half of X, so these neighborhoods are complements. Group Y vertices by their X-neighborhood. Internal edges of Y can only join opposite types. Write p=deg_Y/|Y|. If p≤4/25, choosing the same fraction n/(2|Y|) of every Y vertex costs p/8≤1/50. Otherwise every type and its opposite have equal size: each vertex has the same positive internal degree, and counting edges between the two types on either side gives equality. Each type contains at least p|Y| vertices, so the number m of opposite pairs is at most three. Let v_i be the fraction of Y in pair i, in total one. A choice of one entire side from each pair is independent and has mass b/2.

**One anchor.** Choose a pair j of maximum mass, and let X' be the neighborhood in X of one representative. X' is independent and has mass x/2. Select the cheaper side of every Y pair by its cost in edges to X'. Pair j contributes zero. The two sides of each other pair have equal weight and complementary neighborhoods in X. The cheaper side costs at most xb v_i/8. Thus the half costs at most xb(1−max v_i)/8. For m≤2, or max v_i≥1/2, this is at most 1/64. For x≤2/5 and m=3 it is at most xb/12≤1/50. Assume henceforth m=3 and 2/5<x≤1/2.

**Classifying X.** Label the two sides of the three Y pairs by opposite signs. Every X vertex is adjacent to exactly one side of each pair. Its three signs specify its entire neighborhood in Y. Edges within X can only join opposite signatures, since adjacent vertices have disjoint neighborhoods in Y of the same half size. Normalize X masses to sum to one. Because each Y vertex sees exactly half of X, the weighted mean of each sign coordinate over X vanishes.

Use the four even-parity sign vectors as representatives r of the four antipodal pairs. Let h_r be the difference between the weights of the two signatures r and −r. Then Σ h_r r=0. The four columns of the three-by-four sign matrix are the vertices of a regular tetrahedron centered at zero. Equivalently its rows are orthogonal and their common nullspace is spanned by (1,1,1,1). Thus every difference has a common value. Reverse all representatives if needed so the common value h is nonnegative. Write b_r+h for the heavy weight and b_r for the light weight, allowing zero. Put B=Σ b_r=1/2−2h. The union of the heavy signatures is independent and has global mass α=x(1/2+2h).

If α≥2/5, take all of that independent set and complete it by choosing one side from every Y pair uniformly, scaling the chosen Y vertices by the common factor (1/2−α)/(b/2). This factor belongs to [0,1] since x/2≤α≤1/2. Each X vertex has half of Y as neighbors, so the expected cost is α(1/2−α)/2≤1/50.

**Balancing the last case.** Suppose α<2/5, so h<1/(5x)−1/4. Choose a pair r of X signatures and orient the three Y pairs so the light signature of r sees zero selected Y vertices. The heavy signatures in the other three pairs differ from this light signature in one coordinate each. The differing coordinates run through 1,2,3 exactly once. Keep this light signature and those three heavy signatures in X. No two kept signatures are opposites, so the selection in X is independent. Its total mass relative to X is B+3h=1/2+h. Discard mass h from the heavy signature whose differing coordinate corresponds to the largest v_i; that signature has mass at least h. The remaining X selection has mass x/2 and the selected Y sides have mass b/2.

For each j≠r write i(r,j) for the coordinate where the heavy signature of j differs from the light signature of r. The crossing cost of this half is

    (xb/2) [ Σ_{j≠r} b_j v_{i(r,j)} + h(1−max v_i) ].

For a fixed j, the three r distinct from j use each coordinate once. Averaging over the four r therefore bounds the cost for some choice by

    xb [ B/8 + h(1−max v_i)/2 ] ≤ xb [1/16 + h/12].

Substituting the upper bound on h gives (1−x)(x/24+1/60). At x=2/5 this equals 1/50, and its derivative is 1/40−x/12<0 throughout the remaining interval. This proves the theorem.
