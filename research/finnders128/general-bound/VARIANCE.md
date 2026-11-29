# A complementary half gives the all-graph bound 4999/200000

Every triangle-free graph on n vertices contains a set of floor(n/2) vertices spanning at most **0.024995 n²** edges. The input on maximum cuts is the theorem of Balogh, Clemen and Lidický. The neighborhood and rounding arguments, and the independent-set completion reference, are in [RESULT.md](RESULT.md). The companion [COMPLETION.md](COMPLETION.md) also derives a stronger version of the completion inequality used here. [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179)

Write T=4999/200000, I=2/47 and R=3197/10000. If 2e(G)/n²>R, the 0.024 result from RESULT.md applies. Otherwise choose a cut as in that note, with smaller side X, larger side Y, and internal edge masses q and j in units of n². Use b=|Y|/n, c=1/(2b), a=1−c, x=1−b. Suppose β>T. The certificate of the first two neighborhood profiles eliminates c≤33/40. Consider c>33/40. A cut with c=1 has β≤min(q,j)≤I/2<T. Thus take a>0.

In the rest of this proof expectations average uniformly over Y. Put μ=j/b², p=2μ, and let d(y) and ψ(y) be the degrees of y into Y and X, both divided by |Y|. Thus 0≤ψ≤M=2c−1. Put V=Var(d), W=Var(ψ), and Z=Cov(d,ψ). With a profile equal to one on X and z on Y its half constraint is E[z]=a. Its cost in units of n² is

    q+b²(E[ψz]+Q(z)),

where Q sums z(y)z(y') over Y-edges divided by |Y|². Write C=cI−j+aR/2. The total crossing edge mass is b²E[ψ], so q+b²aE[ψ]≤C. The uniform choice z=a gives β≤C+a²j.

**Degree variance forced by failure of the Y-only profiles.** Write t(y) for the normalized mass of edges incident to N(y) in Y. From RESULT.md, E[t]=E[d²], p>8T, and β≤(2c−1)j. Thus j>T/(2c−1) and

    δ=(μ−4c²T)/a−p = 4c²((2c−1)j−T)/a > 0.

For d≥a the failure inequality is t<(p+δ)d. For d<a use the second profile. Its right side μ−4T(1−d)² is exactly

    pd + p(a−d)(a+(1−2a)d)/(2c²) + δa(1−d)²/c².

Here (a−d)≤(p−d)²/[4(p−a)], by the square inequality used in RESULT.md, with p>a. Also a(1−d)²/c²−d=(a−d)(1−ad)/c². Thus, in both degree ranges,

    t < (p+δ)d + [pa/(4c(p−a)) + δ/(4c²(p−a))](p−d)².

Taking expectations bounds V by pδ divided by one minus the coefficient in brackets whenever that denominator is positive.

**A half concentrated on independent neighborhoods.** Select a root y with probability proportional to d(y). If d≥a, take z=a/d on its neighborhood and zero elsewhere. For 0<d<a, start with the same formal assignment, cap its neighborhood entries at one, and spread the remaining mass a−d uniformly over the complement of the neighborhood. Vertices of degree zero have zero probability as roots.

Before that repair the expected linear cost on Y was (a/p)E[dψ]=aE[ψ]+aZ/p, by exchanging the two sums. After repair its increase per root is at most (a−d) min(M,E[ψ]/c): the mean field on the receiving complement is at most E[ψ]/(1−d). The formal assignment and its capped neighborhood have zero internal cost. Adding mass a−d to the capped assignment creates at most a(a−d) internal edge mass, since the resulting total mass is a. Finally,

    d(a−d) ≤ a²(p−d)²/[4p(p−a)]    for 0≤d<a<p.

Clearing denominators reduces this to [(2p−a)d−ap]²≥0. Averaging with the root selection probabilities therefore gives

    β ≤ C + b²[aZ/p + D V],
    D = (a+min(M,E[ψ]/c)) a²/[4p²(p−a)].

**Controlling the covariance.** If Z≤0 the V term alone suffices. Otherwise choose 0<k≤1 so z=a−k(ψ−E[ψ]) lies in [0,1]. The mean is a. The linear term drops by kW. The internal cost becomes

    a²μ−akZ+k²Q(ψ−E[ψ]) ≤ a²μ+k²W/2.

The inequality uses 2uv≤u²+v² on each edge and d≤1. Consequently W≤(C+a²j−T)/[b²(k−k²/2)]. By Cauchy–Schwarz, Z≤sqrt(VW). The bound is also sufficient when Z≤0 by replacing its covariance contribution by zero.

**Rational verification.** The constant profile and q≤I−j imply E[ψ]>(T−I+j−a²j)/(b²a). Also E[ψ]≤(R/2−j)/b². These estimates allow a certified choice of k and D. The independent completion bound and the linear removal lemma restrict j to

    T/(2c−1) < j < I + f(1−1/(2c)) − T,    j≤I.

The file covariance-4999-200000.json partitions c by bisection, then j into equal closed intervals. On each rectangle [l,r]×[j₀,j₁], the checker uses endpoints to upper-bound C, δ, V, W and D, lower-bound p, and verify C+b²[D V + (a/p)sqrt(VW)]≤T by squaring a nonnegative quantity. For example C≤lI−j₀+(1−l)R/2 since I<R/2. It chooses k with k(M−E[ψ])≤a and kM≤1−a throughout the rectangle. Every positive denominator and the sign before squaring are checked. Empty intervals and the constant-profile case are handled directly.

Run `python3 check_variance.py` with assertions enabled. The small-c portion contains 96 size intervals and 108 slope certificates. The remaining portion contains 512 size intervals and 5986 nonempty rectangles. The proof uses rational arithmetic throughout. This result leaves a gap of 0.004995 n² above the conjectured constant.
