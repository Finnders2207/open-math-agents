# Sparse halves when the independence ratio is at least 17/50

Every finite triangle-free graph on n vertices with an independent set of size at least 17n/50 has a set of floor(n/2) vertices spanning at most 31n²/1250 edges. The independent set may be much larger than any single neighborhood.

Let ρ=2e/n², let α be the independence ratio, and let I be the minimum number of edges internal to a cut, divided by n². Take a maximum independent set A. Give the original graph mass 1−s, and give a new independent class of twins mass s. Join each twin to exactly the vertices of A. The augmented graph is triangle-free and has ordered density

    (1−s)²ρ + 2s(1−s)α.

Each cut has internal edge mass at least (1−s)² I from the old vertices alone. For rational s the construction is an ordinary blow-up. In minimizing cut cost one can assign each original twin class to a single side because the objective is affine in its split when other classes are fixed. If the augmented density reaches R=3197/10000, the high-density maximum-cut theorem gives I≤1/[25(1−s)²]. Uniform blow-ups remove asymptotic size assumptions. At the threshold use the strict version by continuity, increasing s slightly: at the transition density the density derivative is positive for both choices of α below. [Balogh, Clemen and Lidický, Theorem 2](https://arxiv.org/abs/2103.14179)

Set s=27/1000. For α≥7/20 put f=7/20. For 17/50≤α≤7/20 put f=17/50 and bound the maximum normalized degree by 7/20 because every neighborhood is independent. In either case let U=(R−2s(1−s)f)/(1−s)². At ρ≤U use the universal cut budget 2/47. For U≤ρ≤R use the budget just proved. Above R the existing high-density sparse-half bound 3/125 suffices. In each of the first two ranges apply the [four-walk and recoloring argument](GENERAL_248125.md) with the indicated density ceiling, budget and degree cap. The universal cap from the independence tangent applies in both cases.

Run `python3 check_independent_248.py` with assertions enabled. The four trees respectively use 563+223, 59+37, 1439+652 and 59+37 earlier and refined rectangle tests, besides exact size, slope and empty-interval tests. The [replay](check_independent_248.py) and [refined inequalities](split_trace.py) use rational arithmetic with outward square-root bounds. Pairwise rounding of a fractional half gives the asserted integer size.
