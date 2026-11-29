# Independent neighborhoods from both sides give 0.02487

Every n-vertex triangle-free graph has a set of floor(n/2) vertices spanning at most **2487 n²/100000** edges. The proof uses the published Balogh–Clemen–Lidický cut theorem. For the sharp conjecture the coefficient would have to reach 0.02. [Max Cuts in Triangle-free Graphs](https://arxiv.org/abs/2103.14179)

Use the notation and normalization of [VARIANCE.md](VARIANCE.md). In particular I=2/47, R=3197/10000, c=n/(2|Y|), a=1−c, b=|Y|/n and M=2c−1=x/b. Put T=2487/100000. Graphs above density R already have the 0.024 bound in [RESULT.md](RESULT.md). Suppose β>T. The small-c part of the certificate applies the two Y-only profiles from RESULT.md on [1/2,4/5]. It also applies them at larger c whenever p≤4a(1−a)/(4−5a), by adding this upper bound on p to the interval proof. Thus we may use the exact linear removal lemma on Y. It gives j>T/(2c−1); independent completion gives j≤I+f(x)−T. The case c=1 is immediate from the two sides of the cut. Hence 4/5≤c<1 and p>a.

The Y-root complementary profile in VARIANCE.md bounds β by

    B + b²(aZ/p + D V).

Here V is the variance of the normalized Y-degree, Z is its covariance with the degree into X measured in the same units, and D is as in that proof. B may be any upper bound on q+a times the crossing edge mass. The variance bound in VARIANCE.md applies without change. Only its proof from the Y-only profiles is used.

Now choose a uniform root in X and let S be its neighborhood in Y. Write s for the relative mass of S inside Y and t for its incident edge mass inside Y, normalized by |Y|². S is independent. If s≥c there is an independent half. If a≤s<c, choose one of two profiles, always taking all of X. With probability s select a/s of S in Y, and otherwise select a/(1−s) of Y outside S. Every profile has the correct total mass, and every Y vertex has marginal a. The expected internal cost in Y is a²(μ−t)/(1−s), where μ=j/b². Thus the improvement over uniform weighting on Y is b²a²(t−μs)/(1−s); the expectation of the crossing cost is unchanged.

If s<a, write t=E[d·1_S] with the expectation over Y. Cauchy–Schwarz gives t≤ps+sqrt(Vs(1−s)). Consequently (t−μs)/(1−s)≤H₀=μa/c+sqrt(Va/c). The same inequality includes s=0.

Write u=E_X[s], L=xb, so the crossing edge mass is Lu. Counting incidences of a Y vertex with the X roots gives

    u=E_Y[ψ]/M,       E_X[t]=(pE_Y[ψ]+Z)/M.

The two constraints q+j≤I and q+j+Lu≤R/2 bound the baseline q+aLu by

    B(u)=min(I−j+aLu, R/2−j−cLu).

If all profiles fail, averaging the ratio inequalities above with weights 1−s gives

    μu+Z/M ≤ (1−u)max(H₀,h(u)),
    h(u)=(B(u)+a²j−T)/(a²b²).

But the Y-root complementary profile requires Z>p(T−B(u)−b²DV)/(ab²). These inequalities together yield two scalar comparisons to check. The first tests h(u) and the second tests H₀. Subtract the latter lower bound on Z/M and μu from the appropriate right side in each case. If both differences are nonpositive we have a contradiction.

## Why only one crossing density needs to be tested

Set u₀=(R/2−I)/L and C=B(u₀)=cI−j+aR/2. The two branches of B meet at u₀. The difference for H₀ has slope μ−H₀ below u₀ and negative slope above u₀. The certificate checks H₀≤μ. For h(u), multiply the difference by a²b². It becomes

    (B(u)−T)(1−u+ap/M)+a²j(1−2u)+apb²DV/M.

Its derivative below u₀ is at least aL(1−u₀)−(C−T)−2a²j, checked nonnegative. Above u₀ the derivative is negative wherever B(u)+a²j>T, since the slope of B there is −cL. This necessary inequality holds at the actual u by the uniform profile. If u≥u₀ it also holds between u₀ and u, since B decreases. Both differences are therefore bounded by their values at u₀. The indicated monotonicity checks are only needed in rectangles which survive the elementary eliminations first.

## Reproduction

Run `python3 check_opposite.py` beside `root-2487.json`. The checker uses only rational arithmetic. The first three trees cover the two Y-only size ranges and the capped p range. The last tree bisects [4/5,1] in c. On each size interval [l,r] the admissible j values lie between T/(2r−1) and min(I,I+f(1−1/(2l))−T). Each nonempty interval is partitioned into the specified number of equal pieces. The checker bounds the variance as in VARIANCE.md, checks the monotonicity above, and verifies the two inequalities at u₀, rearranging the square root with a nonnegative margin before squaring. It checks 24 size intervals and 19 slopes in the Y-only part, followed by 291 size intervals and 4,240 rectangles. The proof is a written graph argument with machine-checked rational inequalities.
