# An unrestricted sparse-half bound from four-walks rooted inside a maximum cut

Every triangle-free graph on n vertices has a floor-sized half spanning at most **1241 n²/50000 = 0.02482 n²** edges. We combine the [previous cut recoloring](RECUT_HALVES.md) with two bounds on the same fourth moment. If the moment is small, two orthogonal matrices force strong crossing-neighborhood correlations. If it is large, an internal edge has enough edges between its two neighborhoods to supply a sparse half directly.

Use the previous notation. X,Y are the smaller and larger sides of a maximum cut, with masses x,b; L=xb and M=x/b. Write q,j for original edge masses inside X,Y and ρ for the ordered edge density. H is adjacency within Y, A crossing adjacency, S=2A−1 and F=S* S, all acting with normalized uniform measures on their respective sets. Here * is the adjoint. Put p=E d for the mean internal Y-degree, V for its variance, u for the crossing density and B=E_ik H_ik(1−s_i−s_k) with s_i the relative X-degree. Assume β>T=1241/50000. The maximum normalized degree is at most D=3/8: otherwise a neighborhood gives independence ratio at least 3/8 and Razborov's bound gives β≤3/128, or an independent half already exists. [Razborov, Theorem 3.6](https://arxiv.org/abs/2104.09406)

## Two orthogonal tests of the crossing Gram matrix

Use the Hilbert–Schmidt inner product. Then Tr F=1, F is positive semidefinite, and ⟨F,H⟩=−p+2B by triangle-freeness on each Y-edge. Cauchy–Schwarz on S and SH yields ⟨F,H²⟩≥⟨F,H⟩². Matrices H and H² have disjoint supports since the endpoints of an edge have no common neighbor. Put a₀=(p−2B)_+ and H₄=Tr H⁴. Projection onto these two orthogonal matrices gives

    Tr F² ≥ a₀²/p + a₀⁴/H₄.

The cover only uses this with p>0. We have H₄≤p³+(2p+ν)V, where ν=min(1/2,√(p/2)). In fact (H²)_ik≤d_i, so H₄≤⟨d,Hd⟩, and centering d at p gives the bound since the operator norm of H is at most ν. Also H₄≤p²/2 from the same norm bound and Tr H²=p.

## A four-walk upper bound from halves rooted on Y-edges

For any edge ik, N(i),N(k) are disjoint and independent. Let C_ik be their crossing edge mass in units of n². A half can take one full neighborhood and a fraction t of the remainder outside both. The other takes the other full neighborhood and the complementary fraction 1−t of that remainder. Mix the two with probabilities 1−t and t. Their mean cost is t(1−t)(ρ/2−C_ik)≤(ρ/2−C_ik)/4. Hence β>T requires C_ik<ρ/2−4T on every edge. This is the edge-root construction in [Razborov, Proposition 1.1](https://arxiv.org/abs/2104.09406). A neighborhood of mass at least one half already settles the graph.

Average H_ik C_ik over independent Y vertices. Its three contributions from the middle edge of the four-walk are b²H₄, 2L E_v ||H A_v||², and x² U, where A_v is the crossing neighborhood indicator of an X vertex and

    U = E_vwik H'_vw H_ik A_vi A_wk

with H' the internal X adjacency. The function HA_v vanishes on A_v. Set t_v=E_i d_i A_vi. Cauchy–Schwarz over the joint complement of the row neighborhoods gives E_v ||HA_v||²≥(E t_v)²/(1−u). Here E t_v=pu+Z/M, as in the previous proof.

On any pair of internal edges vw,ik the two-by-two crossing matrix is a matching. Its two diagonal products together are at least its sum of entries minus one. Integration gives 2U≥4 E_v d'_v t_v−p E_v d'_v. Since an independent set meets at most one endpoint of every Y-edge, p/2−t_v≥0. Its mean is B/2, and local maximality gives xd'_v≤D/2. Consequently x²U≥max(0,pq−xDB/2). We have proved

    b²H₄ < p(ρ/2−4T) − 2L(pu+Z/M)²/(1−u) − max(0,pq−xDB/2).

Both estimates of H₄ enter the orthogonal projection bound. The resulting lower bound on Tr F² enters the same competing-cut and cut-imbalance tests as before.

## Exact verification

Run the [interval checker](check_trace.py) with assertions enabled. It uses the two trace-1241-50000 JSON files and the earlier maximum-cut checker. Besides intervals of crossing density it subdivides the possible smaller-side internal mass q, applying its lower and upper endpoints to the corresponding formulas. The lower-density check has 1,819 earlier-rule and 1,229 new-rule rectangles. The upper-density check has 174 and 124. The small-profile and empty intervals are checked separately. The [counting audit](test_trace_counts.py) computes the four-walk contributions and both projection inequalities directly on all 11,640 nonempty ordered cuts of labeled triangle-free graphs on five vertices.

The density ranges and large-density input are the same as in the [unrestricted cut estimate](GENERAL_2486.md), using [Balogh, Clemen and Lidický, Theorem 2](https://arxiv.org/abs/2103.14179).
