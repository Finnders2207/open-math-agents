# Three consecutive fibers of a least order-six character

Let Γ be any finite abelian group and S an inverse-closed connection set defining a simple triangle-free Cayley graph. If a character χ of order six attains the least adjacency eigenvalue, then **three consecutive χ-fibers span at most |Γ|²/50 edges**. There is no restriction on the exponent of Γ. Together with the results for characters of orders [two and four](DYADIC_HALVES.md) and [three](EXPONENT_SIX.md), this eliminates four possible character orders for an abelian Cayley counterexample to Erdős #128.

Write the fibers as F₀,…,F₅, with χ equal to exp(2πi j/6) on Fⱼ. Set h=|Γ|/6 and denote the six step densities |S∩Fⱼ|/h by a,b,w,c,w,b. In units of h the least eigenvalue is ℓ=a+b−w−c. The degree plus this eigenvalue is 2a+3b+w in the same units. Thus 2a+3b+w≤21/25 by the triangle-free signless Laplacian bound. Counting unordered edges inside F₀∪F₁∪F₂ gives cost Ch², where C=3a/2+2b+w≤63/100+(w−b)/4. It suffices to prove C≤18/25 when w−b>9/25. [Cai, Chen and Zhang, Theorem 1](https://arxiv.org/abs/2610.14503)

## A small quotient of the even fibers

Put K=F₀ and E=F₀∪F₂∪F₄. Let B=S∩F₂ and H be the stabilizer of B+B under translation by K. In E/H its sumset consists of whole H-cosets and avoids the negatives of the occupied B-cosets by triangle-freeness. Write M=|K/H| and r for the number occupied. Kneser's theorem yields 2r−1≤M−r. Also r≥wM>9M/25. Hence M<25/2 and 3r=M+1, giving M∈{2,5,8,11}. [Kneser's addition theorem](https://arxiv.org/abs/1303.3539)

Write L=K/H. Since 3 is coprime to M, E/H splits as Z₃×L with F₂/H over coordinate 1. Indeed, for any lift y of 1, the equation 3z=3y has a solution z in L, so y−z is a lift of order three. Let U⊂L be the occupied positions of B. Then |U|=r, |U+U|=2r−1, its stabilizer in L is trivial, and (U+U)∩(−U) is empty. The total unfilled mass across these positions, in units of |H|, is r−wM<(M+1)/3−9M/25<1/2. Consequently every occupied coset is more than half full. The difference between any two such slices fills their entire difference coset, so S∩F₀ avoids every position in U−U.

If a=0 and M≥5, then C<3w−18/25≤3r/M−18/25≤12/25. If a=b=0, then C=w≤r/M≤1/2. For the remaining case a=0, b>0, M=2, we have L=Z₂ and U={1}. The nontrivial sign of L, lifted to E and extended by zero on Γ∖E, has Rayleigh quotient −2w in units of h. Hence ℓ≤−2w, giving b+w≤c. A fixed step in F₁ translates B disjointly from S∩F₃, so c≤1−w. Thus C=2b+w=(b+2w)+(b−w)<16/25.

## Rational Rayleigh tests for a>0

A step in S∩F₀ translates S∩F₃ disjointly from itself, so c≤1/2. Write p_g and q_g for the relative step densities at (0,g) and (1,g) of E/H, each in [0,1]. Their means over L are a and w. For any nonzero real f on Z₃×L put
          
    R(i,g) = Σ_z f(z) f(z+(i,g)) / Σ_z f(z)²,
    W = (Σ_g p_g R(0,g) + 2 Σ_g q_g R(1,g)) / M.

Lift f to E and set it to zero on Γ∖E. Its Rayleigh quotient divided by h is W, giving ℓ≤W. For 0≤t≤2, combine t(ℓ−W)≤0, (2−t)(b−w)≤−(2−t)9/25, and tc≤t/2. On adding the density terms that remain in C, and using the known supports and the bound one on every density, one obtains

    C ≤ t/2 − (2−t)9/25
         + (1/M) Σ_{g outside U−U} max(0,3/2−t+tR(0,g))
         + (1/M) Σ_{g in U} max(0,3+2tR(1,g)).

The table gives the largest certified right side in each group, after choosing f and t for each U. These counts enumerate actual subsets in fixed group coordinates.

| L | Admissible U | Largest bound |
|---|---:|---:|
| Z₂ | 1 | 57/100 |
| Z₅ | 2 | 323/450 |
| Z₂³ | 0 | — |
| Z₂×Z₄ | 4 | 981/1520 |
| Z₈ | 4 | 27/40 |
| Z₁₁ | 5 | 127197/198440 |

Every entry is at most 18/25. The [standalone verifier](check_order_six_character.py) enumerates all r-subsets and tests the displayed sumset conditions directly. Its test vectors have integer entries. For each character written as exp(2πi s/D), with D the exponent of Z₃×L and 0≤s<D, take f=D−4 min(s,D−s). The checker tries t∈{3/4,1,3/2} and computes the entire bound with fractions. This finishes the proof for all six-fiber group sizes.
