# A half with at most 1239n²/50000 edges in every triangle-free graph

Every finite triangle-free graph on n vertices has a set of floor(n/2) vertices spanning at most 1239n²/50000 = 0.02478n² edges. The improvement from 397/16000 is 13/400000.

Let X,Y be two nonempty sides of a cut in a triangle-free graph, with masses x<b and x+b=1. Normalize within each side separately. Put c=1/(2b), a=1−c, M=x/b, and let q and j be the internal X and Y edge masses divided by n². For a vertex i in Y let d_i be its Y-degree divided by |Y|, and let ψ_i be its X-degree divided by |Y|. Thus s_i=ψ_i/M is its fraction of neighbors in X. Write p=E d, u=E s, V=Var(d), W=Var(ψ) and Z=Cov(d,ψ), with Y uniform. The crossing edge mass is C=xb u.

Suppose every X vertex misses at least an a fraction of Y, and let r≤1 be any upper bound on a divided by that missed fraction. If u<1, the minimum fractional half cost β satisfies

    β ≤ q + aC + b²a [r p(1−2u)/2 + r²V/(4M)]/(1−u).

In particular a cut with a small variance inside Y and crossing density close to 1/2 permits the whole smaller side to be kept with little additional cost beyond its mean crossing contribution.

For v in X let F_v consist of its nonneighbors in Y and f_v be their fraction of Y. Choose v with probability proportional to f_v, take all of X and fraction a/f_v on F_v. The half has mass x+ba=1/2. In units of b² the expected linear cost inside the fill against X is

    a E[ψ(1−s)]/(1−u) = a[M u−W/(M(1−u))].

The internal cost in the fill is at most ar/(1−u) times the mean internal edge mass of F_v in units of |Y|². For an internal Y-edge ik, its two X-neighborhoods are disjoint. Thus a uniform root misses both with probability 1−s_i−s_k. Averaging over edges gives the mean internal mass p(1−2u)/2−Z/M. This quantity is nonnegative even when the separate terms have opposite signs. Adding the two bounds leaves a term −(W+rZ)/M. The variance of ψ+(r/2)d is nonnegative, so this term is at most r²V/(4M). This proves the displayed inequality.

For a maximum cut in a hypothetical counterexample to 31/1250, the [previous variance and degree bounds](GENERAL_248125.md) give V and a cap D on the global maximum degree. Throughout a parameter box one may use r=a_max/(1−D/b_min) when it is at most one. All vertices in X indeed miss at least a 1−D/b_min fraction of Y. In the calculation u varies in an interval [u_lo,u_hi] and the variance is bounded by V_max. When u_hi<1, upper-bound the bracket by r max(p_min(1−2u_lo),p_max(1−2u_lo))/2+r² V_max/(4M_min). Replace that bound by its positive part and use the upper endpoints for b²a/(1−u). The minimum of the existing cut-budget and total-density estimates for q+aC supplies the additive base. Every numerical comparison in a replay uses rational bounds.

## Information retained from a failed half

The sharper numerical rule keeps the variance W and covariance Z themselves. Suppose β>T and let B be an upper bound on q+aC on the current box. The preceding calculation, before completing the square, forces

    W+rZ < M[(B−T)(1−u)/(b²a) + r p(1−2u)/2].

Let H be an interval upper bound for the right-hand side. Since W≥0 and Z²≤V_max W, one must have Z²+rV_max Z≤V_max H. Put s=rV_max/2. A negative value of s²+V_max H rules the box out. Otherwise we obtain

    Z ≥ −s−sqrt(s²+V_max H),        W ≤ H−rZ.

Combine with the previous lower bound on Z and upper bound on W. Cauchy–Schwarz either excludes the box or bounds the error in the neighborhood repair using the smaller W. All the earlier projected four-walk and second-cut estimates continue to apply with these restrictions. This uses an upper rate r throughout: the coefficient of the rate before expansion is an average of nonnegative within-F edge counts.

For a universal target 31/1250 take the two cut-budget and density-ceiling pairs from [the earlier unrestricted proof](GENERAL_248125.md). The lower-density range uses I=2/47, R=(3197/10000−s²/2)/(1−s²) with s=29/1000. The next range uses I=(1/25)/(1−s)², R=3197/10000. Above that ceiling the existing 3/125 estimate suffices. Use the independence tangent cap D=9/16−8T and a maximum cut. The [exact checker](check_signed_fill.py) replays both full density covers. At T=31/1250 the first range uses 59 earlier-rule rectangles and 175 refined rectangles, and the second 29 and 78, in addition to size, slope and empty-interval checks. The [separate counting audit](check_cut_fill_identity.py) compares the formula to direct expected edge counts on 5,645 eligible cuts of small labeled triangle-free graphs.

With T=1239/50000, the same argument gives the stronger coefficient in the title. The independent tangent cap is D=9/16−8T at this target. The lower-density certificate verifies 74 earlier-rule and 273 refined rectangles, together with 52 size tests, 49 slope tests and 13 empty intervals. The upper-density certificate verifies 42 earlier-rule and 112 refined rectangles, with 30 size tests, 26 slope tests and seven empty intervals. Run `python3 check_signed_fill.py` to replay both ranges at 1239/50000. To replay the first target separately, run `python3 check_signed_fill.py 0 31/1250` and `python3 check_signed_fill.py 1 31/1250`. No floating-point decision enters these replays. The high-density cut input is Balogh, Clemen and Lidický's Theorem 2. [Primary source](https://arxiv.org/abs/2103.14179)
