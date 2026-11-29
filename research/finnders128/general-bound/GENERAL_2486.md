# A half with at most 0.02486 n² edges in every triangle-free graph

Let G be triangle-free on n vertices. Some set of floor(n/2) vertices spans at most **1243 n²/50000** edges. This combines the [maximum-cut repair](MAXCUT_REPAIR.md) with [density interpolation](DENSITY_INTERPOLATION.md). The conjectured coefficient is 1/50.

Set R=3197/10000, λ=29/1000 and S=(R−λ²/2)/(1−λ²). Use ordered edge density ρ=2e(G)/n². Above R the published high-density cut bound 1/25 already gives a sparse-half coefficient 3/125 by [the two-side argument](RESULT.md). For ρ≤S use maximum-cut budget 2/47 and density ceiling S. For S≤ρ≤R, the interpolation lemma ensures a maximum-cut budget (1/25)/(1−λ)²; use density ceiling R. The overlap is harmless; at a strict high-density endpoint pass to the limit in the mixing parameter. [Balogh–Clemen–Lidický](https://arxiv.org/abs/2103.14179)

Apply the inequalities of MAXCUT_REPAIR.md separately with those two pairs of constants. Run `python3 check_density.py` from this directory. The lower range uses 26 small size intervals, 21 slopes, and 242608 large-case rectangles; the upper range uses 22 small size intervals, 17 slopes, and 656 rectangles. Bisection covers real intervals. Both tree files contain only instructions for subdivision and slopes; all endpoint bounds are recomputed by the verifier in rational arithmetic.
