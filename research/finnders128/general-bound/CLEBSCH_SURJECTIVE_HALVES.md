# A minimum-degree result for graphs mapping onto Clebsch

A triangle-free graph of minimum degree at least 3n/10 which admits a vertex-surjective homomorphism onto the sixteen vertices of the Clebsch graph has a sparse half. Edges between allowed pairs of classes may be missing, and the sixteen class sizes may differ. This treats an irregular region of the [single-template reduction](REGULAR_NO_SIX_PATH.md).

Let w be the vector of class masses, and complete the permitted pairs. Write A for the ordinary Clebsch adjacency matrix, dᵥ=(Aw)ᵥ, and ρ=Σwᵥdᵥ. Every class contains a vertex, hence dᵥ≥a=3/10 from the original minimum degree. If any dᵥ>2/5 the union of its neighbouring classes is independent and has mass greater than 2/5. Razborov's independence bound then supplies a sparse half. Assume dᵥ≤2/5 throughout. [Razborov, Theorem 3.6](https://arxiv.org/pdf/2104.09406)

Use the even five-bit model of Clebsch. The degree is five, and distinct nonadjacent vertices have two common neighbours. Consequently A²=3I−2A+2J and A⁻¹=(A+2I−2J/5)/3. Set u=Aw−a1, with S=Σu=5−16a=1/5. Each coordinate lies between zero and 1/10. Inverting gives

    wᵥ = a/5 − 2S/15 + [2uᵥ + Σ_{y adjacent to v} uᵧ]/3
       ≤ a/5 + S/5 + uᵥ/3 ≤ 2/15.

Thus ρ=a+Σwᵥuᵥ≤49/150. Let sᵢ(v) be the sign of coordinate i and μᵢ=Σwᵥsᵢ(v). These five sign vectors are −3 eigenvectors and have zero unweighted sum, so μᵢ=−Σuᵥsᵢ(v)/3. In particular L=Σ|μᵢ|≤1/3. Put T=Σμᵢ².

The centered signs gᵢ=(sᵢ−μᵢ)/(1+|μᵢ|) are balanced and bounded by one. The two complementary profiles (1±gᵢ)/2 have mean mass one half and average cost (ρ+⟨gᵢ,Agᵢ⟩w)/8, where the quadratic form uses w at both endpoints. Mix the five tests with probabilities proportional to (1+|μᵢ|)²; their denominator is D=5+2L+T. Every Clebsch edge changes four signs and preserves one, so Σsᵢ(v)sᵢ(y)=−3 on edges. Also Σᵢ μᵢ Σᵥ wᵥ dᵥ sᵢ(v)≥aT−(ρ−a)L. Expanding gives

    8β D ≤ 2ρ + 2(2ρ−a)L + 2(ρ−a)T.

Subtract (4/25)D. The coefficient of T is negative. Using ρ≤49/150 and L≤1/3 bounds the difference by 2(49/150)−4/5+[4(49/150)−2a−8/25]/3=−4/225. This yields the claimed half in the completed graph and hence in its original subgraph. Surjectivity is used to get all sixteen capacity lower bounds.

## A complementary condition with no lower degree requirement

If each of the sixteen Clebsch neighbourhoods has total label mass at most 1/3, then β≤5/256<1/50. This permits zero class masses and arbitrary omissions of edges. In particular any counterexample on the remaining weighted template must have some neighbourhood of mass strictly between 1/3 and 2/5, since a neighbourhood of mass at least 2/5 gives a sparse half by the independence theorem.

To see this, complete the allowed edges and put b=1/3, v=b1−Aw≥0. Then Σv=16b−5=1/3 and

    2vᵤ+(Av)ᵤ ≤ 3b/5 + (2/5)Σv = 1/3

by the inverse formula and nonnegativity of wᵤ. Thus every vᵤ≤1/6. We have μᵢ=Σvᵤsᵢ(u)/3. Fix a choice of the five signs attaining L=Σ|μᵢ|. If the chosen sign pattern is among the sixteen label patterns, its dot product with itself is five, and all other label patterns have dot product at most one. Hence 3L≤Σv+4 max v≤1. If it is outside the sixteen label patterns, every dot product is at most three, so again L≤1/3.

This time Σᵢ μᵢ Σᵤ wᵤdᵤsᵢ(u)≥bT−(b−ρ)L. Expanding the same five balanced sign tests gives 8βD≤2ρ+2bL+2(ρ−b)T≤2b(1+L). By Cauchy–Schwarz, D≥5+2L+L²/5. The ratio (1+L)/(5+2L+L²/5) increases on [0,1/3]. Substitution at 1/3 gives 8β≤5/32, as claimed.

## Choosing the cheaper orientation of each cut

Write Dᵢ=Σᵥwᵥdᵥsᵢ(v), and εᵢ=Dᵢ−ρμᵢ. For arbitrary class weights and any omissions of edges, choosing the cheaper of the two complementary halves for each i gives the stronger inequality

    4β(5+2L+T) ≤ ρ(1+L) − Σᵢ |εᵢ|.                         (1)

For omitted edges, dᵥ in this formula is the actual mean degree in class v in units of n, with zero-mass classes immaterial. To verify (1), the cheaper orientation improves the numerator of the averaged 8β bound by 2|Σwᵥdᵥgᵢ(v)| before multiplication by (1+|μᵢ|)². Summing, using the edgewise sign dot product −3 and substituting Dᵢ=ρμᵢ+εᵢ, gives

    8β(5+2L+T) ≤ 2ρ(1+L) − 2Σᵢ [μᵢεᵢ+(1+|μᵢ|)|εᵢ|].

The bracket is at least |εᵢ|. Two consequences concern the completed template, where all allowed edges are present. Any half found there works after edge omissions.

**Small sum of squared class proportions.** If Σᵥwᵥ²≤2/25, then β<1/50. This includes uniform weight on any thirteen or more labels. In the even five-bit model, the constant character has adjacency eigenvalue 5, the five coordinate characters sᵢ have eigenvalue −3, and the ten pair products sᵢsⱼ have eigenvalue 1, since on an edge exactly one coordinate is preserved. These sixteen characters are mutually orthogonal and all have squared norm sixteen. Parseval's identity therefore gives

    ρ = 1/4 + Σᵥ wᵥ² − T/4.

Under the stated condition, ρ≤33/100−T/4. By (1) it suffices to verify (33/100−T/4)(1+L)<(2/25)(5+2L+T). The right minus the left increases with T, so substitute T=L²/5 and multiply by 500. The difference is 35−85L+33L²+25L³. For L≥0, convexity at 7/10 gives 25L³≥(147/4)L−343/20. The resulting quadratic 33L²−(193/4)L+357/20 is positive everywhere by its negative discriminant. This proves strictness.

**Larger maximum neighbourhood range.** If b=maxᵥ(Aw)ᵥ≤125/372, then β≤1/50. The case b≤1/3 was proved above. For b≥1/3 set v=b1−Aw and S=16b−5≥b. The inverse formula gives max v≤3b/10+S/5. As in the sign-pattern argument above, 3L≤max(3S,S+4 max v)≤3S. Apply (1) with ρ≤b and T≥L²/5. The function (1+L)/(5+L)² increases until L=3 and the proposed range has S<3. Hence

    β ≤ 5b(1+S)/(4(5+S)²) = 5(16b−4)/(1024b) ≤ 1/50.

Thus a violating weighting must simultaneously have Σwᵥ²>2/25, some capacity degree below 3/10, and another strictly between 125/372 and 2/5.
