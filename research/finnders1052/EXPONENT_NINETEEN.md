# Excluding exponent nineteen for a unique repeated odd prime

The finite search excludes every unitary perfect number of the form

    n = 2^m · 3^19 · product(p for p in P),

where P is any set of distinct primes greater than three. The cardinality of P and the sizes of its elements are unrestricted. The result is a computational exclusion based on the supplied native searches and the earlier finite-exponent and residue proofs. A unitary perfect number has sum of its unitary divisors equal to 2n. The new exclusion concerns one value of the exponent of three in that problem.

The defining identity is (2^m+1)(3^19+1)∏(p+1)=2^(m+1)3^19∏p. Thus each prime greater than three on the left belongs to P and occurs there just once across all factors. Factoring 3^19+1=4·2851·101917 and following the prime divisors of p+1 forces P to contain 5,7,11,13,23,31,131,389,2851,101917. The finite checks and the Lean residue theorem Finite1052.split19 in the prerequisite archives give m≥128, and for even m either m is 4 modulo 8 or 128 divides m.

* When m is 4 modulo 8, 17 divides 2^m+1. Starting with that extra root, the exceptional-even search closes all 32 masks on 47,53,71,107,127. This part was already established in the exponent-thirteen package.
* If 128 divides m, write m=2^k u with k≥7 and u odd. The Fermat factor 2^(2^k)+1 is 2 modulo 3, so some prime R dividing it is 2 modulo 3. The multiplicative order of 2 modulo R is 2^(k+1). Hence R is 1 modulo 256. The only primes below 6008 with both residues are 257 and 3329, with orders 16 and 1664, respectively. Neither can be R. Also R+1 cannot equal 2·3^j for j≤19, since that would require 3^j=1 modulo 128. Since R+1 is 2 modulo 256 and is divisible by 3, its successor consumes a factor of three as well as an odd factor other than three. These are the high-exponent search constraints.
* If m is odd, 2^m+1 itself consumes at least one factor of three. At every consistent node the remaining ledger j of factors of three is therefore positive, all missing simple-prime successors together may use at most j−1 threes, and at most j−1 endpoints can have an odd part which is purely a power of three. The high-exponent search also covers this case. Its no-root zero-ledger return cannot remove a true node, reserving a ledger unit when the Fermat root is missing is sound, and rejecting a next successor that would use all j threes cannot remove a true extension. The other path and abundance estimates are common to both cases. The native search and its earlier written justification are included.

## Exhaustion of the branches

Partition by presence in P of 17,47,53,71,107,127, in that order. Sixty-one of the 64 masks close directly. Masks 110101 and 111001 are subdivided by 67 and 191, and 111101 by 101 and 191. In the residual eight-bit mask 11100111 split again by presence of 211,281,317,383,401. In its five-bit child 00010 partition by the first member of 431,563,647,751,761,863 that belongs to P, or by the absence of all six. Every such set P occurs in exactly one leaf of this partition.

The resulting 110 high-or-odd leaves close after a total of 13,606,486,181 native states, counting the short direct arithmetic exclusions as zero. The largest lower endpoint recorded is 509006751902891197288572711143. The 32 exceptional-even leaves account for 604,627,923 further states. Across the two disjoint regimes the total is 14,211,114,104 states. The final 751 leaf alone closed after 2,723,042,335 states. An independent odd-mode Python implementation also exhausted the 50 shorter original masks in 5,761 states. The remaining large searches rely on the native implementation. The audit verifies terminal transcripts, the disjoint coverage and short arithmetic exclusions. It does not independently recompute every native state or formally certify the large enumerations.

Fresh builds of both native programs reproduced the exact state counts and maximum lower endpoints for 19fermat/11110, high19/101110, last19/00000 and tail19/647, together accounting for 3,496,973 states.
