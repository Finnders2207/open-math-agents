# Sparse halves from three random neighborhoods and a hyperplane

Every triangle-free graph of ordered density ρ=2e(G)/n²≤367/2000 = 0.1835 contains floor(n/2) vertices spanning at most n²/50 edges. The range extends to 0.185 when the variance of the normalized degrees deg(v)/n is at most 1/4000, and to 0.1868 for regular graphs. Below 0.183 the [hyperplane proof](ANGULAR_HALF.md) suffices on its own.

Write d_v=deg(v)/n, V=Var(d_v) for a uniform vertex, and J for the total internal edges of a cut divided by n². When some d_v≥1/2 its neighborhood contains an independent half. Assume all degrees are smaller. Put T=1/50. The two complementary profiles in the hyperplane proof show that failure forces every cut with larger side of mass 1/2+h to satisfy

    J > 2T − (ρ−8T)h + 8Th² ≥ 2T − (ρ−8T)²/(32T) =: L(ρ).

We give two cuts whose mean costs respond in opposite directions to the degree variance.

## Three roots

Fix acceptance rates x_v≤d_v. Choose a uniform root and mark every vertex v adjacent to it with probability x_v/d_v, using zero when d_v=0. Repeat independently three times. The cut separates vertices receiving any mark from the remaining vertices. For an edge uv, its ends cannot both be marked in the same round. Their respective mark probabilities are x=x_u and y=x_v. Consequently the probability they receive the same final color is

    1−(1−x)³−(1−y)³+2(1−x−y)³ ≤ 1+f(x)+f(y),
    f(t)=(1−2t)³−(1−t)³=−3t+9t²−7t³.

The inequality is convexity of the cube on nonnegative arguments. Summing over edges gives E J ≤ ρ/2 + E_v d_v f(x_v).

First take x_v=d_v. The polynomial g(t)=t f(t) has g''(t)=−6+54t−84t²≤3. Taylor's inequality gives

    E J ≤ O(ρ) + 3V/2,       O(ρ)=ρ/2+g(ρ).

For 0.183≤ρ≤0.1868, O(ρ)≤L(ρ). Through 0.185 even O(ρ)+3/8000≤L(ρ), which proves the regular and small-variance assertions.

For the arbitrary-degree result take C=0.227 and x_v=min(d_v,C). Throughout 0.183≤ρ≤0.1835 we have for all 0≤d≤1/2

    d f(min(d,C)) ≤ g(ρ)+g'(ρ)(d−ρ)+A(d−ρ)²,   A=7/10.

For d≤C the quadratic Taylor remainder divided by (d−ρ)² is −3+9(d+2ρ)−7(d²+2dρ+3ρ²). It increases in both variables on this rectangle and its upper corner gives the bound. For d≥C subtract d f(C) from the right side. Its minimum over all real d is ρ(f(ρ)−f(C))−(g'(ρ)−f(C))²/(4A), which is positive on the stated interval. Thus E J ≤ O(ρ)+AV.

## The variance term from the hyperplane

On an edge uv the normalized neighborhood vectors in the [hyperplane proof](ANGULAR_HALF.md) have inner product −q_uv, where q_uv²=d_u d_v/[(1−d_u)(1−d_v)]. Put q=ρ/(1−ρ) and Φ(t)=t log(t/(1−t)). Since Φ''(t)=1/[t(1−t)²]≥27/4, averaging its Taylor lower bound gives

    E_edge log q_uv = E_v Φ(d_v)/ρ ≥ log q + 27 V/(8ρ).

The increasing convex function z↦arcsin(exp z) has derivative q/sqrt(1−q²) at log q. Its tangent, the hyperplane separation probability, and the preceding inequality give

    E J ≤ ρ/4−ρ arcsin(q)/(2π)−27q V/(16π sqrt(1−q²))
        ≤ H(ρ)−BV,

where B=(7/44)(27/8)(183/817) and H(ρ)=ρ/4−(7ρ/44)(q+q³/6+3q⁵/40). These relaxations use π<22/7 and the positive arcsine series. The density interval guarantees q≥183/817.

Mix the hyperplane cut with probability A/(A+B) and the three-root cut otherwise. The variance terms cancel. The remaining upper bound [A H(ρ)+B O(ρ)]/(A+B) is below L(ρ) throughout [0.183,0.1835], contradicting failure. The [exact rational checker](check_three_roots.py) verifies the displayed one-variable comparisons by enclosing all positive and negative terms at the endpoints of closed intervals. It also checks the same-color probability against direct enumeration of the outcomes of three marks.
