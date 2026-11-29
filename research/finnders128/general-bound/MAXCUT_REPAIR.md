# Using local maximality of a cut in the neighborhood repair

Every triangle-free n-vertex graph has a floor(n/2)-vertex set spanning at most **4973 n²/200000 = 0.024865 n²** edges. The target in the general conjecture is 0.02 n². This refines the [opposite-neighborhood proof](OPPOSITE.md) using the same two published cuts of Balogh, Clemen and Lidický. [Primary source](https://arxiv.org/abs/2103.14179)

Choose a maximum cut satisfying the indicated upper bound on the internal edges. We use the notation of [the variance argument](VARIANCE.md). For each y in the larger part Y, let d(y) be its internal degree divided by |Y|, and ψ(y) its crossing degree divided by |Y|. Moving y across the cut cannot improve it, hence ψ(y)≥d(y).

Consider the root selected proportional to d in the X-full profile. Only roots with 0<d<a need repair. Put c=1−a, p=E[d], μ=p/2, and S=N_Y(y). Write U=E[ψ 1_S] and t=E[d 1_S] with uniform measure on Y. The independent set S has mass d. Let g=(a−d)/(1−d). Replace the formal profile a/d on S by one on S and g outside. In units of |Y|² the **exact** change in the sum of the crossing and internal costs is

    g [ Eψ − U/d + t + g(μ−t) ].

Indeed, the crossing change is g(Eψ−U)−(a−d)U/d; the new internal cost is g t+g²(μ−t), and the old internal cost was zero. Since U≥t, d≤1 and g≤a, the change is at most (a−d)(Eψ+aμ)/c. Averaging with root weights d/p and using d(a−d)≤a²(p−d)²/[4p(p−a)] yields the sharpened variance penalty

    D = [(Eψ+aμ)/c] a²/[4p²(p−a)].

In the rectangle check use Eψ≤min{2c−1,(R/2−j)/b²} with b=|Y|/n; thus the bound on D is independent of the crossing density variable u. All previous monotonicity arguments remain valid.

One may also exclude a rectangle by controlling the covariance directly. With W=Var(ψ) and Z=Cov(d,ψ), if Z≥0 the tilt z=a−λ(ψ−Eψ) of [VARIANCE.md](VARIANCE.md) gives W≤(C+a²j−T)/[b²λ(1−λ/2)] whenever λ is feasible and β>T. Here C bounds the common baseline q+a times the crossing edge mass. On a size interval [l,r] we choose λ=(1−r)/(2r−1); since l≥4/5 it is positive, at most one, and the profile lies in [0,1] (λ(2c−1)≤1−r≤a and 2a≤1). If the needed lower bound on Z is nonnegative, Cauchy–Schwarz and the variance upper bound already contradict it on some rectangles. When Z<0 the X-full estimate is still stronger. The rest use the two opposing neighborhood families as before.

Run [check_maxcut.py](check_maxcut.py) beside [maxcut-4973.json](maxcut-4973.json). Against the written inequalities, the rational-only checker verifies 25 small size intervals and 22 slopes, then 870 large size intervals and 93,099 rectangles. The zero term in the independent-completion endpoint is explicitly represented as a rational before division.
