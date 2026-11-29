# Sparse halves by omitting a neighborhood

The complementary-half argument in [VARIANCE.md](VARIANCE.md) sharpens the all-graph constant below to **0.024995**.

Every triangle-free graph on n vertices has a set of `floor(n/2)` vertices spanning at most **0.025026 n²** edges. If the graph has a cut with at most **n²/25** edges inside its two sides together, the bound improves to **3n²/125 = 0.024 n²**. The conjecture asks for **0.02 n²**.

Here and below each edge is counted once. Write β for the minimum fractional half cost divided by n². A profile assigns each vertex a number between zero and one with sum n/2. The cost is the sum of the products at the ends of each edge. Transferring mass between two fractional coordinates gives a concave quadratic, so one endpoint costs at most the starting profile. Iterating leaves at most one fractional vertex. Dropping it gives the asserted floor-sized set. The empty graph of order zero is immediate.

## A neighborhood-removal lemma

Give the vertices of a triangle-free graph positive weights summing to one. Let μ be its edge mass, p=2μ its mean weighted degree, and a∈[0,1/2] the mass to omit. Put c=1−a. If

    p ≥ 4a(1−a)/(4−5a),

there is a retained profile of mass c with edge mass at most (1−2a)μ. This linear dependence on a is sharp for regular graphs whose independent sets can hold mass a. In such a graph omitting mass a can remove at most pa edges in the weighted normalization, and an independent omission attains this.

Choose a vertex v with its given probability weight. Write d for the mass of N(v) and t for the edge mass incident to N(v). Triangle-freeness makes N(v) independent, so t is the sum of weighted degrees in N(v), using vertex weights. Double counting gives E[d]=p and E[t]=E[d²].

For d≥a, omit fraction a/d of every vertex in N(v). The retained cost is μ−at/d. For d<a, retain fraction c/(1−d) of every vertex outside N(v) and zero inside. The retained cost is c²(μ−t)/(1−d)². Both profiles have exactly the requested mass.

Take a>0 and suppose both rules, in their respective ranges, always give cost greater than U=μ−pa. For d≥a this implies t<pd. For d<a it implies

    t < pd + [p/(2c²)](a−d)[a+(1−2a)d]
      ≤ pd + (pa/c)(a−d)
      ≤ pd + 4(p−a)(a−d)
      ≤ pd + (p−d)².

The first upper bound uses d≤a≤1/2. The hypothesis gives the next inequality. The last follows from (p−d)²=[(p−a)+(a−d)]². Both cases give t<pd+(p−d)². The expectations on the two sides are equal, a contradiction. For a=0 take every vertex.

## Two sides of a cut

Choose a cut X,Y with |Y|≥|X| and at most I n² internal edges. Set c=n/(2|Y|), x=|X|/n=1−1/(2c), and j=e(Y)/n². Normalized within Y, the edge mass is μ=4c²j. A profile of mass c in Y, extended by zero on X, is a half of G. The uniform profile gives β≤μ/4.

For x≥1/3, delete the edges in X and apply the independent-set completion bound to the modified graph. Restoring these edges costs at most I−j. Thus β≤f(x)+I−j, where

    f(x) = x(1/2−x)/2 + max(0,3/4−2x)²/2.

This is Argudo's cut reduction and independent-set estimate extending Razborov's Section 4.5. The smaller-bound calculation below only uses the formula on [1/3,1/2], where it is decreasing. Sarid also studied neighborhood perturbations on the larger cut side. The two removal profiles above use the identity E[t]=E[d²] and require no flag certificate for the larger side. [Argudo's proof, Sections 2–3](https://raw.githubusercontent.com/pma1999/erdos-128-sparse-halves/main/outputs/cut-independent.tex) · [Razborov](https://arxiv.org/abs/2104.09406) · [Sarid](https://raw.githubusercontent.com/aimir/erdos-128-sparse-halves/main/sparse_halves_simple.tex)

## The constants

| Cut budget I | Certified half bound T |
|---|---|
| 2/47 | 0.025026 |
| 1/25 | 0.024 exactly |
| 1601/40000 | 0.024010001 |

Balogh, Clemen and Lidický supply I=2/47 for every triangle-free graph. Their sufficiently-large-order result transfers to all finite graphs by equal blow-up, since minimum internal cut size scales by the square of the blow-up factor. To see the lower bound for this scaling, the cost of a cut of the blow-up is affine separately in the fractions of each twin class on one side. Minimizing therefore allows each class to be placed wholly on one side. Their stronger cut estimate gives I=1/25 in the strict edge-density tails 2e(G)/n²<0.2486 and >0.3197, by the same transfer. [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179)

The third line is an implication for graphs satisfying its stated cut budget. Ferudun's unrefereed Theorem 3.2 claims a middle-density estimate which, together with the tails, would supply that budget for all graphs. The upstream computer certificate has not been independently verified here. [Ferudun, Theorem 3.2](https://arxiv.org/html/2606.28041v1)

To verify the table, suppose β>T. Then μ>4T. For c≥33/40 we have a=1−c≤7/40. The cutoff 4a(1−a)/(4−5a)=a+a²/(4−5a) increases, and 8T already exceeds the cutoff at 7/40. The lemma inside Y gives β≤(2c−1)j. Combining this with β≤f(x)+I−j gives

    β ≤ x[I+f(x)] = H(x),     H(x)=Ix+x²/4−x³/2.

Here x≥13/33>3/8. Since H''(x)=1/2−3x≤−1/2 on [1/3,1/2], H(x)≤H(z)+H'(z)² throughout this interval for any z in it. Take z=101/250 for I=2/47 and z=2/5 for the other budgets. The three inequalities follow by rational arithmetic. For I=1/25 one can see sharpness of this scalar estimate directly from 3/125−H(x)=(x−2/5)²(x/2+3/20).

For 1/2≤c≤33/40 we use the same two neighborhood profiles with target cost 4c²T inside Y. Their failure would imply, for every root,

    t < μ−4T(1−d)²                 if d<1−c,
    t < Kd,   K=(μ−4c²T)/(1−c)     if d≥1−c.

It suffices to dominate both right sides, for every real d, by d²+λ(d−2μ) with a common slope λ. Taking expectations would then give E[t]<E[d²]. Completing the squares gives the sufficient conditions

    μ−4T+2λμ+(8T−λ)²/[4(1+4T)] ≤ 0,
    2λμ+(K−λ)²/4 ≤ 0.

The bundled certificates are rational covers of c and μ. On a size interval [l,r], put J=I, decreased to min(I,I+f(1−1/(2l))−T) when l≥3/4. Failure implies 4T<μ≤4r²J. An empty range is discharged immediately. Otherwise each supplied λ≤0 bounds both expressions on its closed μ interval. In the second expression replace K by the upper bound (μ−4l²T)/(1−r). Positivity follows from μ≥4T. The first expression is affine in μ and the second is convex, so testing the two endpoints suffices. The outer partition starts at [1/2,3/4] and [3/4,33/40]. Each internal node bisects its parent. No floating-point optimization enters this verification.

Run `python3 check.py` in this directory. The rational replay checks 41, 62 and 62 slope certificates for the three budgets respectively (in the script's order, the 1601/40000 budget comes second). The accompanying generator can regenerate the cover. The analytic graph reduction above is a written proof.
