# Sparse halves from codegrees in a three-coloring

Let β be the minimum edge mass of a half-profile in a finite triangle-free graph on n vertices, with unordered edges measured in units of n². Ordered density is d=2e(G)/n². Every fractional upper bound here gives a set of floor(n/2) vertices with at most the same cost. Moving weight between two fractional coordinates while keeping their sum fixed gives a concave quadratic in the moved weight. Choosing a minimizing endpoint leaves at most one fractional coordinate, which can be rounded down.

* If a proper three-coloring has constant degrees on each side of each color pair, then β≤39/2000 at every density. Class sizes and the three pair densities can differ.
* If all classes have equal size and all three pairs have the same constant relative degree x, then β<0.018901.
* For every proper three-coloring, β≤1/50 when d≤0.24002.

## A root and its codegrees

Write a,b,c for the class masses and x,y,z for the densities of AB, AC and BC in their own units. Use conditional probability measure on each class. For now allow [0,1]-valued edge weights and assume each pair has constant degree on both sides. Let P map functions on B to A by integration against the AB weights. Define Q from C to B and R from A to C in the same way. Write P₀,Q₀,R₀ for the operators after subtracting the constant kernels x,y,z. These and their adjoints annihilate the constants. If τ is the normalized triangle density across ABC, then tr(P₀Q₀R₀)=τ−xyz. Since squared weights are at most weights, the squared Hilbert–Schmidt norm of Q₀ is at most z(1−z). Matrix Cauchy–Schwarz gives

    ‖R₀P₀‖² ≥ (xyz−τ)²/[z(1−z)].

All norms below are Hilbert–Schmidt norms. Choose a uniform root v in A and select each vertex in B and C fractionally according to its adjacency weight to v. The total selected mass is m=bx+cy. Its degree into a vertex u of A is the weighted codegree ℓᵥ(u); its conditional mean over u is μ=bx²+cy² for every v. The centered codegree kernel is bP₀P₀*+cR₀*R₀. If V denotes the mean over v of the conditional variance in u, expanding its squared norm and using ‖bP₀P₀*−cR₀*R₀‖²≥0 gives

    V ≥ 4bc ‖R₀P₀‖².

When m≤1/2≤m+a, fill A with profile s−λ(ℓᵥ−μ), where s=(1/2−m)/a and λ=min(s/(m−μ),(1−s)/μ). The inequalities 0≤ℓᵥ≤m make this feasible. Constant-codegree endpoints can use the uniform fill. Average over v. The BC cost is bcτ and the cost incident to A is (1/2−m)μ−aλV. In particular for a triangle-free graph and 0<z<1 the resulting upper bound is

    (1/2−m)μ − 4bc x²y² z/(1−z) · min((1/2−m)/(m−μ),(a+m−1/2)/μ).

If m≥1/2 the root supports an independent half in the triangle-free case. If a pair is empty the entire graph is bipartite. Otherwise the neighbors of a root in B and C have zero cross edges. Biregularity of BC gives |N_B|≤1−|N_C| in the conditional units, by counting all BC edges incident to N_B. Each support has conditional mass at least its weighted degree. Thus x+y≤1, and the other two analogous inequalities also hold.

### Equal classes

Suppose a=b=c=1/3 and all three pair densities equal x. Then x≤1/2. For x≤1/4 the [three-color half bound](THREE_COLOR_PROPORTIONS.md) gives β≤x/18. Otherwise measure the codegree in class units (three times its global value). The mean is 2x², the range lies in [0,2x], and s=3/2−2x. As s≥1−x the admissible slope is λ=(1−s)/(2x²). We obtain, also for positive triangle density when x is in this range,

    9β ≤ 2sx² − λ · 4(x³−τ)²/[x(1−x)] + τ.

At τ=0 this reduces to β≤x²(1−2x)/[3(1−x)]. Its maximum is attained at (7−√17)/8 and is below 0.018901.

### Unequal classes

Order a≥b≥c. If a≥0.405, apply [independent-set completion](INDEPENDENT_COMPLETION.md) to a maximum independent set of mass at least a, using monotonicity on [0.405,1/2]. This gives β≤0.0192375, or an independent half. Otherwise 1/3≤a≤0.405 and (1−a)/2≤b≤a. In particular b>1/4. If β>T, taking all of A and enough of B uniformly to complete a half gives x>T/[a(1/2−a)]. The same lower bound holds for y, and z>T/[b(1/2−b)]. These tests are feasible because every pair of classes has mass at least 1−a>1/2.

The [integer interval checker](check_tripartite_biregular.py) covers these five parameters at scale 10⁹, and allows overlapping closed boxes at bisections. It intersects the order, pair-test and neighborhood constraints. For each root it uses lower bounds for V and upper bounds for μ and m−μ. The latter uses t(1−t)=1/4−(t−1/2)². Both inequalities after clearing the two denominators of the minimum must hold for the whole box. Products round outward. Running `python3 check_tripartite_biregular.py 39/2000` exhausts 635,975 terminal boxes, with maximum depth 34.

## A quantitative stability argument without biregularity

Set T=1/50, ε=1/50000, and suppose β>T with d≤6/25+ε. Independent-set completion forces each class mass into (1/5,2/5). For a pair with masses u≥v, the full-u trial gives pair edge mass at least Tv/(1/2−u). With m=u+v and δ=u−v,

    v/(1/2−u) − m/(1−m) = (2m−1)δ/[(1−m)(1−m−δ)] ≥ 5δ/4.

Indeed m>3/5. Summing the three pairs, convexity gives Σm/(1−m)≥6. The total E=d/2 satisfies E/T≤6+25ε. Since the three differences δ sum to twice the class-size range, the range is at most 10ε. For three masses of sum one, their total variation θ from the balanced vector is at most two thirds of the range. In particular θ≤20ε/3 and each class mass lies in [0.333,0.334].

For the ordered choice of classes i,j write xᵢⱼ for the normalized pair density, hᵢ=aᵢ(1/2−aᵢ), and Dᵢⱼ=hᵢxᵢⱼ−T≥0 for the slack of the full-i trial. A direct sum gives

    Σᵢ≠ⱼ aⱼ Dᵢⱼ/(1−aᵢ−aⱼ) = E − T Σₚₐᵢᵣₛ m/(1−m) ≤ ε/2.

The coefficient of each slack exceeds 0.99, hence ΣD≤0.51ε. In class j let t denote the conditional degree into i, with mean xᵢⱼ. The uniform selected fraction q=(1/2−aᵢ)/aⱼ lies between 0.49 and 0.51. Replace it by q−min(q,1−q)(sign(t−xᵢⱼ)−mean sign)/2. Its mean is q, its values stay in [0,1], and the improvement is aᵢaⱼmin(q,1−q) times mean |t−xᵢⱼ| divided by two. The improvement cannot exceed Dᵢⱼ. Thus the six directional mean deviations sum to at most 37ΣD≤19ε.

Set x₀=9/25, so x₀/18=T. On the stated size interval, 1/hᵢ<18.1 and |hᵢ−1/18|≤0.17|aᵢ−1/3|. Hence |xᵢⱼ−x₀|≤18.1Dᵢⱼ+1.108|aᵢ−1/3|. Sum over a cyclic orientation of the three pairs to get Σₚₐᵢᵣₛ|xᵢⱼ−x₀|≤18.1·0.51ε+1.108·2θ≤25ε. Adding the mean deviations in both directions, the total directional degree error from x₀ is at most 69ε.

Edit each pair matrix, keeping entries in [0,1], to have every normalized row and column mean equal to x₀. Within each class the vertices have equal conditional weights. To correct rows, add or remove weight monotonically in each row until its mean equals x₀. This costs precisely the mean row error in normalized L¹. The remaining mean column error is bounded by the sum of the original row and column errors. Pair a surplus column with a deficient column. In each row the amount transferable from the former to the latter is at least the positive part of the difference of their entries. Its row average is at least the difference between the two column means, so transfers can fix at least one column at a time. The L¹ cost of all transfers equals the post-row-correction mean absolute column error. Start with whichever of rows and columns has lower initial error. The total edit cost is at most 3/2 times the sum of both directional errors. Across the three pairs the sum of normalized edits is therefore at most L=104ε.

Temporarily make the three classes equally massive, with the conditional measures unchanged. The edited graph has triangle density τ≤L, by telescoping the triple product from the original triangle-free weights. Since L<x₀³, use the positive-triangle bound above with τ replaced by L. Switching back to the original edges costs at most L/9. Restoring the original class masses changes the cost of a fixed profile by at most θ, since the product-measure total variation is at most 2θ and the symmetric cost includes a factor 1/2. Its selected mass changes by at most θ. Restoring mass 1/2 therefore increases cost by at most another θ, since weighted degree is at most one. Put s=3/2−2x₀ and λ=(1−s)/(2x₀²). The resulting original half has cost at most

    [2s x₀² − 4λ(x₀³−L)²/(x₀(1−x₀)) + 2L]/9 + 40ε/3
      = 26164721/1312200000 < 1/50.

This contradicts the hypothesis and proves the density ceiling 0.24002 for arbitrary proper three-colorings.
