# A maximum-cut recoloring bound for sparse halves

Every triangle-free graph on n vertices has a set of floor(n/2) vertices spanning at most **4971 n²/200000 = 0.024855 n²** edges. The improvement over our previous 0.02486 comes from a random competing cut. An internal edge forces its endpoints to have disjoint neighborhoods on the other side. Two successive internal edges can therefore force similar crossing neighborhoods. Both effects enter the same cut inequality.

Write β for the minimum fractional half cost, normalized by n². Rounding along two coordinates gives the floor-sized version. Use the [density ranges](GENERAL_2486.md) from the cut theorem of Balogh, Clemen and Lidický. Above ordered density 0.3197 we already have 0.024. Our [degree bound](DEGREE_SHAPE.md) also gives 0.02483 if the maximum degree is at least 7n/20. Below we assume the maximum degree is at most Dn, D=7/20. [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179)

## A competing cut from two roots

Fix a maximum cut X,Y, with fractions x and b of the vertices and x≤b. Put L=xb and M=x/b. Use q and j for the internal edge counts in X and Y respectively, divided by n². Write A for the crossing adjacency and S=2A−1. All expectations use independent uniform vertices in the indicated parts unless an index is repeated. Let r_v be the fraction of Y adjacent to v in X, and s_i the fraction of X adjacent to i in Y. Both means equal u. Within Y write d_i for the internal degree divided by |Y|, p=E d=2j/b², ψ_i=M s_i, V=Var(d), W=Var(ψ), Z=Cov(d,ψ). Within X write d'_v for the internal degree divided by |X|.

Choose independent uniform v in X and z in Y. Color each h in X by S_hz and each i in Y by S_vi, choosing the relative sign of the two colorings to minimize internal crossing edges. With K_vz=E_hi A_hi S_hz S_vi, their expected cost is L(u−E|K|)/2. Each old internal Y-edge ik is separated with probability s_i+s_k by triangle-freeness. The same computation in X gives the following inequality by maximality of the original cut.

    x² E[d' r] + b²(pu+Z/M) ≤ L(u−E|K|)/2.                   (1)

To bound the X term, every row neighborhood R is independent in Y. Hence E[d 1_R]≤p/2 and E[d 1_R]≥pr−sqrt(Vr(1−r)). In particular r≤r*=1/2+sqrt(V)/(2p) for p>0. Local maximality gives xd'≤D/2. Subtract x² E[d'(1/2−r)] from q to see that the X term in (1) is at least max(0,q−xD(r*−u)/2), since (1/2−r)_+≤r*−r.

Put F_ik=E_h S_hi S_hk and m_i=2s_i−1. Expanding A=(S+1)/2 gives

    E|K| ≥ E[S_vz K_vz] = (E F_ik² + E F_ik m_k)/2.

The second term in absolute value is at most E|2r−1| sqrt(E m²). Indeed average over i first and apply Cauchy–Schwarz to the k average for each row. Since E|2r−1|=1−2u+4E(r−1/2)_+, this bound is at most

    (1−2u+2 sqrt(V)/p) sqrt((1−2u)²+4W/M²).                    (2)

## Correlations along internal edges and two-step walks

Let H be the Y adjacency matrix, and let B=E_ik H_ik(1−s_i−s_k)=p(1−2u)−2Z/M. On an internal edge, g_ik=1−s_i−s_k is nonnegative and equals the probability that its two crossing signs agree. Thus F_ik²≥1−4g_ik. On a walk i,h,k the probability that its endpoint signs disagree is at most g_ih+g_hk, giving F_ik²≥1−4(g_ih+g_hk).

Define C_ik=E_h H_ih H_hk and P_ik=E_h H_ih H_hk/d_h, with a zero summand at degree zero. The walk endpoints span no edge. E P=p, and averaging each of the two edge errors under this walk measure gives B exactly, by canceling d_h against the degree sum at one endpoint. Hence E[P F²]≥p−8B. Clipping the endpoint density P to one loses at most

    E(P−1)_+ ≤ E(C/p−1)_+ + E[d(p−d)_+]/p.

To see the second term, integrate the positive part of the change from weight 1/p to 1/d_h over both endpoints. Suppose p>a, where a=1−1/(2b), and t_i=E_k H_ik d_k≤(p+δ)d_i when d_i≥a. These are the [Y-profile inequalities](VARIANCE.md) in the remaining range. Since C_ik≤d_i, for d_i>p we have (C_ik−p)_+≤C_ik(1−p/d_i). Averaging over k gives (1−p/d_i)t_i≤(p+δ)(d_i−p). Rows with d_i≤p cost zero. Each of E(d−p)_+ and E(p−d)_+ is at most sqrt(V)/2. Together these estimates bound the clipping loss by sqrt(V)(1+δ/(2p)). Adding the direct-edge estimate to the walk estimate on nonedges now gives

    E F² ≥ 2p−12B−sqrt(V)(1+δ/(2p)).                          (3)

## Combining cut and half inequalities

Set c=1/(2b) and T=4971/200000. A cut budget I and density ceiling R give the upper bound min(I−j+aLu, R/2−j−cLu) for the baseline Q=q+aLu. In particular Q≤cI−j+aR/2. Suppose β>T. As in the [opposing-neighborhood proof](OPPOSITE.md), the small-size and small-degree certificates leave p>a, j>T/(2c−1) and 4/5≤c<1. With δ=4c²((2c−1)j−T)/a the [variance](VARIANCE.md) and [repair](MAXCUT_REPAIR.md) estimates give, when the denominator is positive,

    V ≤ pδ/[1−pa/(4c(p−a))−δ/(4c²(p−a))],
    T < Q+b²(aZ/p+D₀V),
    D₀ = [(Eψ+ap/2)/c] a²/[4p²(p−a)].

The uniform Y profile with all of X gives T<Q+a²j. To improve the bound on W, take the Y profile a−k(ψ−Eψ), keeping all of X. Choose k≤1 so k(M−Eψ)≤a and kEψ≤c. The normalized internal Y adjacency operator has norm at most 1/2. Indeed the row means of its square are t_i≤p/2 since every neighborhood is independent, and p/2≤1/4 by Mantel's theorem. The square is symmetric with nonnegative entries, so its operator norm is bounded by the maximum row sum in probability normalization. The internal quadratic edge cost of a centered field is therefore at most one quarter of its variance. Expanding the profile and using β>T gives

    k(1−k/4)W < (Q+a²j−T)/b² − akZ.                           (4)

These bounds enclose Z from below and W from above, with Z≤sqrt(VW). They also give Q>T−b²(D₀V+(a/p)sqrt(VW)), which narrows u before checking (1). Equations (2) and (3) supply the lower bound on E|K|. All uses of (1) for exclusion require a strict violation.

Run `python3 check_recut.py`. The two JSON files specify only subdivisions and the earlier small-profile slopes. The verifier recomputes all endpoint bounds using standard-library fractions. Square roots are rounded upwards to a multiple of 10⁻⁹ by integer comparison. The lower-density range uses 1,607 previous-rule rectangles and 516 rectangles with the new exclusion routine. The upper range uses 174 and 10 respectively. Both checks quantify over real intervals. The conjecture asks for n²/50.
