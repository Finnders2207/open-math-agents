# Erdős’s sparse-half bound for abelian Cayley graphs of exponent dividing eight

**Theorem.** Let Γ be a finite abelian group with 8g=0 for every g. Let S=−S exclude zero and satisfy (S+S)∩S=∅. The Cayley graph on Γ with connection set S has a set of ⌊|Γ|/2⌋ vertices spanning at most |Γ|²/50 edges.

This is the triangle-free sparse-half conjecture for the stated family. The argument uses the signless Laplacian bound of Cai, Chen and Zhang, Kneser's addition theorem, induction on the order of Γ and a small collection of exact finite certificates. [Cai, Chen and Zhang, Theorem 1](https://arxiv.org/abs/2610.14503), [DeVos's proof of Kneser's theorem](https://arxiv.org/abs/1303.3539)

## Setup

Use induction on n=|Γ|. The trivial group and the empty graph are immediate. All other groups have even order. A character attaining the least adjacency eigenvalue has order 2, 4 or 8. At orders 2 and 4 the eigenvalue is rational and rounding that character gives a balanced sign eigenvector, hence a half of cost at most 7n²/400. The proof and normalization are in [Dyadic halves](DYADIC_HALVES.md).

At order eight write Fᵢ for the fibers of the character, K=F₀, h=|K|=n/8, and xᵢ=|S∩Fᵢ|/h=x₋ᵢ. Split Γ=Z₈×K using a lift of a generator. Set w=x₃, y=x₁ and z=x₀+x₂. Let β be the minimum half cost divided by n². The four consecutive fibers 0,1,2,3 span Ch² edges, where C=2z+3y+w. The signless Laplacian bound applied to this character is

    2z + (2+√2)y + (2−√2)w ≤ 28/25.                           (1)

In particular C≤28/25+(√2−1)(w−y). The dyadic proof already settles w−y≤4(1+√2)/25 or w>1/2. Assume henceforth that 3/8<w−y and  w≤1/2.

Let B be the set of kernel coordinates of S∩F₃. The sets B−B and −(B+B) respectively avoid the kernel coordinates of S∩F₀ and S∩F₂. For each nonempty forbidden slice j=0,2, let M be the index in K of the stabilizer of the corresponding sum or difference set. The [small-period proof](EIGHT_FIBER_PERIOD.md) settles M=2 and M=4. Index one would leave no forbidden elements. Otherwise M≥8; let r be the number of its stabilizer cosets met by B. Kneser's theorem and the coset capacity give

    w ≤ r/M,    xⱼ ≤ 1−(2r−1)/M,    w+xⱼ ≤ 1−(r−1)/M ≤ 5/8.    (2)

The last inequality uses r>3M/8 and 8 dividing M. It holds also for an empty slice since w≤1/2.

If z+2w≤39/32, multiply (1) by 3/(2+√2) and add 2(√2−1)/(2+√2) times this last bound. The left side is C, and the right side is strictly less than 32/25, proving the theorem. We can therefore assume z+2w>39/32. Subtracting (2) for the other slice gives

    w+x₀>19/32,       w+x₂>19/32.                               (3)

Both forbidden slices are nonempty.

## A half from a smaller subgroup

Suppose w≤13/32. Retain the three full fibers 1,2,3 from the consecutive-fiber half. Its fourth fiber, F₀, is a half of the subgroup T=F₀∪F₄. The graph induced on T is a triangle-free Cayley graph of smaller order and exponent dividing eight. By induction a half of T spans at most (2h)²/50 edges. Replace F₀ with a uniform translate inside T of that half. The new set has exactly 4h vertices. Every vertex of T has inclusion probability 1/2, and the total edges from F₀ and F₄ to fibers 1,2,3 are equal: the same three slice sizes occur in reverse order. Thus the external cost is preserved in expectation. The cost internal to the original F₀ was x₀h²/2. Some translate therefore satisfies

    64β ≤ C−x₀/2+2/25
        < 6/5−19/64+(√2−1/2)13/32 < 32/25.

Here we used (1), y≥0 and (3). This proves the induction step throughout this range.

## The remaining indices

Let w>13/32. For M≥32 we would have r−1≥13M/32, so (2) contradicts (3). Thus the two stabilizer indices are each 8 or 16. If w>7/16, the same argument excludes M=16 since w+xⱼ≤9/16. For 13/32<w≤7/16, index eight would give r≥4 and xⱼ≤1/8, also contradicting (3). The two indices are consequently equal.

**Index sixteen.** Take H=stab(B−B) and R the image of B in K/H. We have |R|=7: the lower bound follows from w>13/32, and eight occupied cosets would leave x₀≤1/16, contrary to (3). The seven occupied classes each contain more than half a class, since the total occupancy exceeds 6.5 classes. Therefore B+B and B−B are both unions of entire H-cosets. The stabilizers of both have the same index, so both are H. Each projected sumset R+R and R−R has size at least 13 by Kneser. Each has size at most 13 because its forbidden slice contains more than 2.5 classes' worth, by (3) and w≤7/16. No such seven-element R exists. Translating R to contain zero, the [finite checker](check_eight_endpoints.py) exhausts the 5,005 possible subsets in each of the four abelian groups of order sixteen and exponent dividing eight. None has |R+R|=|R−R|=13.

**Index eight.** Take H=stab(B−B). Now w>7/16 and R meets exactly four classes. All four contain more than half a class, so both projected sumsets are aperiodic and both have size seven, by the same argument. Write u for the unique missing element of R−R and v for the negative of the unique missing element of R+R. The quotient Γ/H has 64 classes, labeled (i,b)∈Z₈×(K/H). The required occupied classes in fibers 0, ±2 and ±3 are precisely

    (0,u), (2,v), (−2,−v), (3,R), (−3,−R).

Every such class contains more than half its capacity. This follows for the single classes at 0 and ±2 from (3), which gives x₀,x₂>3/32, and for ±3 from w>7/16. The sum of every two of these occupied classes is entirely forbidden to S. The remaining possible classes lie at ±1 or 4. For any required step class g and any class p, the step densities in p and p+g sum to at most one in units of subcell capacity: fix one actual step in g and use triangle-freeness. In addition y≤1/8, and x₄≤1/2 since an actual step in F₀ translates S∩F₄ off itself.

For each possible R these linear inequalities certify a half. The [verifier](check_eight_quotient.py) enumerates the three abelian kernels of order eight and all four-subsets with both projected sumsets of size seven. Translation-equivalent choices are identified by changing coordinates (i,b)↦(i,b+ic); multiplication by 3 is invertible in the kernel. The twelve resulting cases are covered by the [rational certificates](eight-quotient-certificates.json). Each certificate gives actual 32-class halves, mixture probabilities, and nonnegative multipliers for the inequalities above. For each half and each allowed step the verifier counts sign-preserving translations directly on the 64 classes. The weighted constraints dominate those counts coordinate by coordinate. Dividing their total bound by 64²·4 gives β because each subcell has n/64 vertices, and in a balanced half of a regular graph the two sides span equal numbers of edges. The largest of the twelve bounds is 19/1024 < 1/50. This completes the induction.

## Reproduction

Run these commands in the directory containing this note. The verifiers use Python's standard library.

    python3 check_dyadic_halves.py
    python3 check_eight_period.py
    python3 check_eight_endpoints.py
    python3 check_eight_quotient.py

## A consequence for a nonabelian presentation

Let G be a finite group that factors as AB, where A and B are abelian subgroups of exponents dividing eight. If an inverse-closed connection set S is invariant under conjugation by B, its triangle-free Cayley graph also satisfies the theorem. In particular this covers normal Cayley graphs of such groups, including finite abelian-by-cyclic groups of exponent dividing eight: take A to be the abelian normal subgroup and B the cyclic group generated by a lift of a quotient generator.

Indeed, in the convention that x is joined to xs for s∈S, all left translations from A and all right translations from B preserve adjacency. These actions commute and each is abelian, so together they generate an abelian permutation group of exponent dividing eight. It is transitive because AB=G. An element fixing the identity vertex fixes every vertex by commutativity and transitivity, hence this permutation group acts regularly. The graph is thus a Cayley graph of the abelian permutation group to which the theorem applies. Neither a splitting of the original group nor any normality of A is needed for this argument.
