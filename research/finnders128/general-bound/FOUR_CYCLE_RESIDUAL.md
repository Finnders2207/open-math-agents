# A positive correction to the nonedge codegree bound

Let G be a finite triangle-free graph. Put ρ=2e(G)/n² and let H be its number of labeled closed walks of length four divided by n⁴, including repeated vertices. For 0<ρ<1/2,

    H ≥ ρ⁴/(1−ρ) + ρ⁷(1−2ρ)²/[16(1−ρ)⁴].

The elementary first term follows by averaging common-neighbor counts on nonadjacent ordered pairs. The additional term is positive at every density strictly between zero and one half. A stronger, degree-dependent inequality below includes the actual density of induced four-vertex paths. The correction also gives an unconditional upper bound on the minimum fractional half cost β,

    β ≤ ρ/8 − ρ³/[4(1−ρ)] − ρ⁶(1−2ρ)²/[64(1−ρ)⁴].

Here β is in units of n² and counts unordered edges. Specific density regimes admit stronger estimates from other methods. The four-cycle density under Razborov's unlabeled induced sampling convention is 3H. His Theorem 3.1 gives a different bound, tight at the Clebsch graph. [Razborov, Proposition 1.1 and Theorem 3.1](https://arxiv.org/pdf/2104.09406)

## Projecting onto one neighborhood

Use the ordinary Euclidean trace and Hilbert–Schmidt inner product on n-by-n real matrices. Let A be the adjacency matrix divided by n, let J be the all-ones matrix divided by n, and d the vector of degrees divided by n. Averages of vertex functions below use uniform measure. Define

    M = mean d²,      c = M/(1−ρ),      R = A² − c(J−A),
    V = ‖R‖²_HS = H−M²/(1−ρ).

Indeed Tr(A⁴)=H, Tr(A³)=0, Tr(JA²)=M and ‖J−A‖²_HS=1−ρ. The quantity V measures how far the codegrees on nonedges, including diagonal pairs, are from their common average.

Choose a root v with probability d(v)/(nρ). Let P be orthogonal projection onto the vectors supported on N(v) and having coordinate sum zero. Put B=AP. Since N(v) is independent, PAP=0. Also JP=0. Thus

    B*B=P R P,          cB = RP−AB.

Pair the second identity with B. Hilbert–Schmidt Cauchy–Schwarz and cyclicity of trace give

    c ‖B‖²_HS ≤ ‖RP‖_HS ‖B‖_HS + √ρ ‖PRP‖_HS.

For the last term, |Tr(A BB*)|≤‖A‖_HS ‖BB*‖_HS, and ‖BB*‖_HS=‖B*B‖_HS. If Δ=max d, put K=min(1,Δ²/ρ). The mean projection satisfies E P≤K·Id in the positive semidefinite order. Indeed each P is bounded by the diagonal projection onto N(v). The probability that a fixed u lies in N(v) is (Ad)(u)/ρ≤Δ²/ρ. It follows that E‖RP‖²_HS≤KV and the same holds for PRP. Write τ=E‖B‖²_HS. Cauchy–Schwarz after averaging now gives

    c τ ≤ √(K V) (√τ + √ρ).                                    (1)

The trace τ can be computed without projections. On N(v), P subtracts the projection onto the constant vector there. The trace of A² on its diagonal projection is (Ad)(v), whereas the trace removed by centering is the mean over x of codeg(x,v)²/d(v), with common-neighbor counts divided by n. Averaging with the stated root probabilities gives

    τ = [mean_v d(v)(Ad)(v) − H]/ρ.

The numerator counts the normalized length-three walks which do not close to length four. In a triangle-free graph these are the strong four-vertex paths in the sense that all path edges are present and both nonconsecutive diagonals and the endpoint edge are absent. Thus (1) is a relation among walk counts, degrees and the codegree variance. For a d-regular graph, one may replace √ρ in the last factor of (1) by √(ρ(1−ρ)): B is orthogonal to constants in its range, so replace A by A−ρJ in Tr(A BB*).

## The density-only correction

The normalized path count mean d·Ad is at least ρ³. For a uniformly sampled oriented edge xy, convexity of t log t gives E log(d(x)d(y))≥2log ρ. Hence E[d(x)d(y)]≥ρ², proving the bound after multiplication by ρ. Consequently τ≥(ρ³−H)/ρ. Also M≥ρ² and 0≤τ≤ρ since P is a projection.

Put H₀=ρ⁴/(1−ρ) and g=ρ³−H₀=ρ³(1−2ρ)/(1−ρ)>0. If H<H₀+g/2 then τ≥g/(2ρ). Equation (1), using K≤1, bounds V below by c²τ²/(4ρ). Since H−H₀≥V and c≥ρ²/(1−ρ), substitution gives precisely the stated correction. If H≥H₀+g/2 the conclusion follows directly, since the ratio of the displayed correction to g/2 is ρ⁴(1−2ρ)/[8(1−ρ)³]≤1. For instance use ρ≤1/2 in each factor to see this. This proves the first assertion.

For the sparse-half corollary, for an edge xy the two disjoint independent neighborhoods have intervening unordered edge mass j(x,y). Mixing the complementary halves that contain one neighborhood and avoid the other gives β≤(ρ/2−j(x,y))/4, unless an independent half already suffices. Averaging over oriented edges gives E j=H/ρ, hence the asserted bound. This last construction is Razborov's Proposition 1.1 in the present normalization.

The [rational check](check_four_cycle_residual.py) tested (1), including its regular specialization, and the density-only inequality on all 12,172 unlabeled triangle-free ten-vertex graphs. Run `nauty-geng -tq 10 | python3 check_four_cycle_residual.py`. The algebraic proof applies at every order.
