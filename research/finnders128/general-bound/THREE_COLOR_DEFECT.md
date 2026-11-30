# Sparse halves in approximate three-colorings

Let G be a triangle-free graph on n vertices, with ordered density d=2e(G)/n². Given any partition into three classes, let w be the number of edges internal to those classes divided by n². In each row of the table G has a set of floor(n/2) vertices spanning at most n²/50 edges.

| Maximum d | Maximum w | Sufficient proportion in an induced three-colorable subgraph |
|---|---|---|
| 0.2415 | 0 | 1 |
| 0.2408 | 0.0001 | 0.99925 |
| 0.2405 | 0.000125 | 0.9990625 |
| 0.2400 | 0.0002 | 0.9985 |

For the last column, a counterexample would have maximum degree less than 2n/5 by [independent-set completion](INDEPENDENT_COMPLETION.md), since every neighborhood is independent. Assign each vertex outside the three-colored core an independent uniform color. Each edge with an outside endpoint becomes monochromatic with probability 1/3. An omitted proportion r therefore gives some partition with w≤2r/15. This includes a fourth color of size at most rn and allows arbitrary edges within the omitted set.

## Bounds under the contrary hypothesis

Delete the monochromatic edges to form H, now properly three-colored and still triangle-free. Write wᵢ for the internal edge mass of class i in G, so w=Σwᵢ. Use T=1/50 and E=e(G)/n². If G has no desired half, every fractional half in G costs more than T. Consequently every fractional half in H costs more than B=T−w. Fractional rounding transfers mass between two coordinates to a minimizing endpoint of a concave quadratic and drops the final fractional vertex if needed. In G every degree is below M=2/5 by independent-set completion. The maximum independent mass in H is below U₀=2/5+20w/3, since U₀(1/2−U₀)/2≤B over the range in the table. All three class masses are therefore below U₀ and above 1−2U₀.

For each class pair write m for its combined mass. Each pair can supply a half. If classes of masses u≥v have combined mass m, the full-u trial in H forces that pair's edge mass to exceed Bv/(1/2−u). Convexity gives Σ m/(1−m)≥6. If the class masses are at most U<1/2, write C=(1−2U)/U². Then v/(1/2−u)−m/(1−m)≥C(u−v), by the exact identity in [the three-color stability proof](TRIPARTITE_MOMENTS.md). Summing gives E−w−6B≥2BC(max aᵢ−min aᵢ). Every class differs from 1/3 by at most two thirds of this range. This tightens lower and upper mass bounds l,U iteratively from U₀.

For the sharper degree estimate, write xᵢⱼ for normalized pair density and put Dᵢⱼ=aᵢ(1/2−aᵢ)xᵢⱼ−T+wᵢ+wⱼ. These are nonnegative by the full-i trial in G, since this trial charges at most wᵢ+wⱼ internal edges. Direct summation with k distinct from i,j gives

    Σᵢ≠ⱼ (aⱼ/aₖ)Dᵢⱼ = E−w−T Σₚₐᵢᵣₛ m/(1−m) + Σᵢ≠ⱼ (aⱼ/aₖ)(wᵢ+wⱼ) ≤ S,
    S = E−6T + [min(4U/l, 2(1−l)/l)−1]w.

For the last sum, each wᵢ appears four times with coefficients at most U/l. Alternatively, group by unordered pairs: their coefficients are (aᵢ+aⱼ)/aₖ≤(1−l)/l and each wᵢ occurs twice. Write ηᵢⱼ for the mean absolute deviation of relative degrees of vertices in i into j from xᵢⱼ. For q=(1/2−aⱼ)/aᵢ we have

    ηᵢⱼ ≤ 2Dⱼᵢ/[aᵢaⱼ min(q,1−q)].

Indeed fill i opposite the full class j with fraction q−min(q,1−q)(sign(degree−mean)−mean sign)/2. The saving on crossing edges over a uniform fill is aᵢaⱼ min(q,1−q)ηᵢⱼ/2. Internal edges in this modified trial cost at most wᵢ+wⱼ, which is already included in its slack.

## Profiles of variable mass

Let f be any profile in [0,1], p its mass, F its edge cost, u=p−1/2, and u₋=max(−u,0). If every half in G costs more than T, then

    T < F − 4Tu + (2E−8T)u₋ − 4Tu².                     (1)

For u≥0, scale f to mass 1/2 to get F>T(1+2u)². For u=−t<0, its complement has cost F′>T(1+2t)². Add fraction z=2t/(1+2t) of the complement profile to f. Expanding the quadratic gives cost (1−z)F+zE−z(1−z)F′>T. Substitution yields F>T−(2E−4T)t+4Tt². The computation allows fractional profiles even when their supports overlap.

## A rooted trial with irregular degrees

Call the root class A, of mass a, and the others B₁,C, of masses b,c. Write x,y,z for their AB₁,AC,B₁C relative pair densities. Use P:B₁→A, Q:C→B₁, R:A→C for their adjacency matrices as conditional integral operators. Π is the orthogonal projection on mean-zero functions of A. Select the entire H-neighborhood of a uniform root v in A. It has mass mᵥ and is independent even in G because it is contained in the original root neighborhood. Write ℓᵥ(u) for its degree into u in A, measured in global units. Set

    m=bx+cy,   μ=bx²+cy²,   s=(1/2−m)/a.

Take any λ≥0 satisfying λ(M−μ)≤s and λμ≤1−s. The profile on A is s+λμ−λℓᵥ. It lies in [0,1] because 0≤ℓᵥ≤M. Denote its combined mass deviation from half by uᵥ and its crossing-edge cost by Fᵥ. In G the profile costs at most Fᵥ+w_A, since only the root class can contribute internal edges. The mean codegree is μ+δ where δ=b Var_B₁(d_A)+c Var_C(d_A). For a [0,1]-valued variable X, Var(X)≤mean|X−mean X|/2, by weighting the positive and negative deviations with X. Thus δ≤(bη_B₁A+cη_CA)/2, and the mean of uᵥ is −aλδ.

The kernel of the codegrees on A is K=bPP*+cR*R. Its mean squared entries exceed or equal (μ+δ)²+‖ΠKΠ‖² by orthogonal projection. Expanding the mean graph cost therefore gives

    mean Fᵥ ≤ (1/2−m)μ + a(s−λμ)δ − aλ‖ΠKΠ‖².

As in the biregular proof, ‖ΠKΠ‖²≥4bc‖RΠP‖², by taking the squared norm of the difference of the two positive summands. All matrix norms here are Hilbert–Schmidt. Write t_B,t_C for the degrees into A of vertices in B₁,C and g,h for the degrees from A into B₁,C. Triangle-freeness gives the identity

    tr[(Q−z)RΠP] = −∫ Q t_B t_C − z Cov_A(g,h),

where Q−z means subtracting the constant kernel. Since t_B t_C≥xy−y(x−t_B)₊−x(y−t_C)₊, the integral is at least xyz−(yη_B₁A+xη_CA)/2. Also Cov_A(g,h)≥−min(η_AB₁,η_AC)/2 by subtracting the mean of either variable and using the other in [0,1]. Applying Cauchy–Schwarz with ‖Q−z‖²≤z(1−z), and (L−e)₊²≥L²−2Le for L,e≥0, gives

    ‖ΠKΠ‖² ≥ V − [4bc xy/(1−z)] [yη_B₁A+xη_CA+(z/2)(η_AB₁+η_AC)],
    V = 4bc x²y²z/(1−z).

Finally assume aλ max(x,y)≤1. Writing d_B₁(v) for the conditional degree into B₁, the mean over u of ℓᵥ(u)−μ is

    b[x(d_B₁(v)−x)+P(t_B−x)(v)] + c[y(d_C(v)−y)+R*(t_C−y)(v)].

In −uᵥ the coefficients of the two root degree deviations are −b(1−aλx), −c(1−aλy). The remaining terms involve aλ times the conditional operators in this display. Since the kernels lie in [0,1], their positive-part means are bounded by the mean of the positive part of the input. Hence

    mean (−uᵥ)₊ ≤ [b(1−aλx)η_AB₁+c(1−aλy)η_AC+aλ(bη_B₁A+cη_CA)]/2.

Apply (1) and discard the nonpositive square term. The bound for this root class is the nominal cost (1/2−m)μ−aλV plus four coefficients times the corresponding η. Put P₀=4aλbc xy/(1−z) and L=2E−8T≥0. The uniform half trial in G gives E/4>T under failure. The coefficients for η_AB₁ and η_B₁A respectively are

    P₀z/2 + Lb(1−aλx)/2,
    P₀y + ab[(s−λμ+4Tλ)₊+Lλ]/2.

The other two coefficients interchange (b,x) and (c,y). Average over the three choices of root class with equal probabilities. For a direction i→j the two coefficients that occur sum to Kᵢⱼ. The sum of all six error terms, before division by three, is bounded by

    S maxᵢ≠ⱼ [2aₖ Kᵢⱼ/(aᵢ² aⱼ min(q,1−q))].

This follows by inserting the bound for ηᵢⱼ and using the weighted sum for Dⱼᵢ. Adding this error bound and Σw_A=w to the sum of the three nominal costs must give a result strictly greater than 3T under failure.

## Replaying the parameter bounds

The [integer checker](check_three_color_defect.py) takes maximum ordered density and maximum internal edge mass. It uses the density and defect ceilings to bound B from below and S and 2E from above. It encloses five parameters, comprising the two largest masses and three pair densities. It clips densities using aᵢ(1/2−aᵢ)xᵢⱼ≥T−w, Dᵢⱼ≤Saₖ/aⱼ, and the total edge budget. In each closed box it chooses a common feasible slope for each root class. It bounds the three nominal costs and the six error coefficients with integer arithmetic rounded outward at scale 10⁹. To tighten the error sum, it also encloses each share (aᵢ/aₖ)Dⱼᵢ using its pair density, the class-size interval, and 0≤wᵢ+wⱼ≤w. It reserves each share’s lower bound and spends the remaining S on the largest coefficients first up to the individual upper bounds. This bounds every feasible allocation of the six slacks. A box is discharged when their combined bound is at most 3T after adding w, and overlapping bisections cover every other case.

```
python3 check_three_color_defect.py .2415 0
python3 check_three_color_defect.py .2408 .0001
python3 check_three_color_defect.py .2405 .000125
python3 check_three_color_defect.py .24 .0002
```

The [finite audit](check_irregular_codegrees.py) independently compares the rooted upper estimate with direct codegree sums on irregular subgraphs of the Petersen graph. It tests proper and improper colorings and checks (1) on 1,920 rational profiles.

## An all-density consequence of small degree deviations

Suppose the coloring is proper and the six directional mean absolute deviations ηᵢⱼ defined above sum to at most 1/1000. Then G has a sparse half at every density. This condition allows exceptional vertices and three different pair densities.

Suppose otherwise. All class sizes are less than 2/5. The full-i trial forces xᵢⱼ>T/[aᵢ(1/2−aᵢ)]≥8/25 for each pair. Consider a root in A with neighborhoods U in B₁ and V in C, measured within their respective classes. All BC edges from U end outside V. Writing z for the BC pair density, the mass of those edges is at least z|U|−η_B₁C/2, while all edges into the complement of V have mass at most z(1−|V|)+η_CB₁/2. Averaging over the root gives x+y≤1+(η_B₁C+η_CB₁)/(2z)≤1+1/640. The other two pair sums obey the same constraint.

Multiply all edge weights by γ=640/641. The scaled pair densities now obey the exact three inequalities used in the [biregular interval certificate](TRIPARTITE_MOMENTS.md), and each lies between 0.319 and 0.681. The sum of the directional deviations is at most γ/1000. Edit each scaled pair to be biregular at its own scaled density by correcting rows and then transferring mass between columns, starting with the less costly direction as in the same proof. The sum of normalized L¹ edits across the three pairs is at most 3γ/2000. Each pair keeps its total weight, so total positive edit mass is at most 3γ/4000, as is total negative edit mass.

Call the resulting graph W. Its normalized triangle density τ is at most (3γ/4000)(1+2·0.681)/3. To see this, start at W and undo edits one pair at a time, undoing the pair with the least negative edit mass last. For either of the first two undo operations, at least one of the *other* pairs is still biregular. Thus the integral of the product of those two other weights over their common vertex is at most 0.681 for each fixed pair of endpoints. For the last undo operation that integral is at most one. Only decreases in weight on undo can decrease the triangle density, and in each pair these have the same mass as its positive edits. The final scaled original graph has triangle density zero, giving the stated bound. When transferring any half from W to the scaled original graph its cost increases by at most (2/5)²·3γ/4000.

Use the numerical parameters of W in the 39/2000 interval certificate. A single pair trial at or below 39/2000 has exactly the certified cost also in W. Otherwise the certificate gives a root trial of nominal triangle-free cost at most 39/2000. Its actual cost in W is at most the nominal cost plus 0.57τ. Indeed, use x,y,z now for the scaled densities. The rooted moment formula adds bcτ and replaces (xyz)² by (xyz−τ)² in its variance term. The cost increase is at most [bc+8aλbc xy/(1−z)]τ. The feasible slope λ=min(s/(m−μ),(1−s)/μ) satisfies λ≤1/m, by averaging its two constraints. Since x,y≤1−z, one has xy/(1−z)≤min(x,y)≤m/(b+c). Thus the coefficient of τ is at most

    bc[1+8a/(1−a)] ≤ (1+6a−7a²)/4 ≤ 0.57   for 0≤a≤0.4.

If the root neighborhood profile has mass at least half, thinning it uniformly costs at most bcτ. Dividing the transferred cost by γ gives, under the contrary hypothesis, an original half of cost at most

    (39/2000)/γ + [0.57(1+2·0.681)/3 + (2/5)²]·3/4000
      = 0.01998705375 < 1/50.

This contradiction establishes the all-density assertion. The displayed value is the bound for the branch in which the initial full-color trials exceed 1/50.

## An unrestricted flag inequality

Inequality (1) applies to any graph and any profile. For a rational h>0, the bound (1/2−p)₊≤(p−1/2−h)²/(4h) gives the following necessary inequality whenever every half exceeds T and 2E≤d:

    2F−8Tp² + [(d−8T)/(2h)](p−1/2−h)² ≥ 0.

Here d≥8T, as follows from the uniform half trial. Condition on any ordered set of root vertices and choose a profile depending on each fresh vertex’s adjacency to those roots. Two independent fresh vertices estimate the expression exactly: multiply their profile values for p², multiply their centered values for the last square, and include their adjacency for 2F. The `mass_profile` rule uses the same normalization as the proof. The direct ordered-sample calculation is in `check_three_neighborhoods.py`.
