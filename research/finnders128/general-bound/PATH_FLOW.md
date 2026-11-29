# Half profiles with errors measured in mean, below half crossing density

This estimate applies to general cuts in triangle-free graphs. In particular, the conjectured sparse half exists if a cut satisfies all of the following: the smaller part X has between 39.3% and 39.6% of the vertices, the crossing density u lies in [0.491,0.492], the two sides together span at most (2/47)n² edges, the larger part Y has internal ordered density at least 0.207 and standard deviation of its relative internal degrees at most 0.003, and in each side the mean absolute deviation of relative crossing degrees from **u** is at most 0.001. Individual crossing degrees may deviate arbitrarily. The verified bound on this region is 0.019937 n².

Write x=|X|/n, b=1−x, I=(e(X)+e(Y))/n². Use uniform probability on each side. Let A be the crossing adjacency, r_i,s_j its row and column means, η_r,η_s their respective mean absolute deviations from u, and H=A−u. Suppose 0<u≤1/2 and put λ=1/[2(1−u)]. For independent uniform roots a∈X,y∈Y take the profiles 1/2±λ H(i,y) in X and 1/2±λ H(a,j) in Y. Choose their relative signs for the cheaper crossing cost and average the two simultaneous flips. The total mass error is symmetric under that flip. Its mean absolute value is at most λ(xη_s+bη_r); a deficit up to a final half costs at most half the missing mass, and excess can be discarded. Thus the expected correction costs at most λ(xη_s+bη_r)/4.

Write F(y,j)=E_i H(i,y)H(i,j), K(a,y)=E_{i,j}H(i,y)A(i,j)H(a,j). The crossing cost after the sign choice and flip averaging is xb[u/4−λ² E|K|]. We have

    E|K| ≥ 2E F² − [2u(1−u)+|1−2u|]η_rη_s.

Indeed E[K H(a,y)]=E F²+u E_y[(s_y−u) E_j F(y,j)]. The last inner mean has absolute value at most (1−u)η_r. Also E K=E_{i,j}[(r_i−u)A(i,j)(s_j−u)] has absolute value at most η_rη_s. Now E|K|≥E[K(2A(a,y)−1)].

Let d_i be the relative internal degree in Y, p=E d and σ²=Var(d). Put e=min(η_s/2,σ sqrt((1−u)η_s)). Then |E[d(s−u)]|≤e, by centering d and Cauchy–Schwarz or by 0≤d≤1. The analogous X-side absolute covariance is at most η_r/2. For an internal Y-edge ij there are no shared X neighbors, giving F(i,j)=−u²−u[(s_i−u)+(s_j−u)]. On flipping both profiles the expected internal costs are therefore at most

    I(1/4−λ²u²) + λ²u[x²η_r/2+b²e].

The contribution of ordered Y-edges to E F² is at least p[max(0,u²−2ue/p)]² by Jensen.

## A two-step path measure with controlled edge marginals

Use Y adjacency B_ij. On ordered length-two walks ijl place density B_ij B_jl / max(d_i,d_j,d_l) with respect to three independent uniform Y vertices, taking zero on a vanishing denominator. Its (i,l) marginal is at most one since the common-neighbor mass is at most min(d_i,d_l). Both edge marginals are bounded by their edge indicators, since the denominator is at least d_j. In particular each of the three single-vertex marginals is bounded by its internal degree.

The total path mass P is at least p−2σ. To see this, first use denominator d_j alone, giving mass p. Changing to the maximum loses at most the integral against the initial measure of (d_i−d_j)_+/d_i+(d_l−d_j)_+/d_l. For the first loss integrate out l. On an edge,

    (d_i−d_j)_+/d_i ≤ (d_i−p)_+/d_i + (p−d_j)_+/p.

For d_i≥p this follows by decomposing at p, and for d_i≤p use d_j/d_i≥d_j/p. Integrating against the edge indicator bounds the loss by E(d−p)_+ + E(p−d)_+ = E|d−p|≤σ. The second loss is identical.

On such a walk the endpoint crossing neighborhoods lie in the complement of the middle crossing neighborhood. Thus F(i,l)≥(1−u)(s_i+s_l)+s_j−1+u². The integral of (u−s)_+ at any walk position is bounded by E[d(u−s)_+]≤pη_s/2+σ sqrt(uη_s/2), again by Cauchy–Schwarz. With P₀=p−2σ>0 set

    E₀ = 3u−1−u² − (3−2u)[pη_s/2+σ sqrt(uη_s/2)]/P₀.

The endpoint pair of a walk is a nonedge by triangle-freeness. The endpoint marginal cap and Jensen therefore give the additional, disjoint lower bound P₀[max(0,E₀)]² for E F². Together these formulas require only the two mean crossing errors, the larger-side internal mean and its variance. [check_path_flow.py](check_path_flow.py) substitutes outward rational bounds on the ten density intervals for the displayed application. In bounding E₀ the ratio p/(p−2σ) decreases with p. The finite fractional half can be rounded in the usual way.
