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
