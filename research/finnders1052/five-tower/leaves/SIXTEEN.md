# Sixteen repeated odd primes are required

A unitary perfect number coprime to three must have at least sixteen distinct odd primes occurring with exponent at least two. In the case where 5 is absent or where no odd prime power supplies 5 in its unitary divisor sum, the earlier bound of nineteen still applies.

For the remaining case the same abundance and residue estimates from GENERAL.md are applied with fourteen free repeated-prime slots. The bundle cover-14-8192-d4-a10-any-res.json supplies the terminating cover. Running the exact verifier on this file checks 57,021 branches and obtains a largest abundance upper bound below 1.999999910, contradicting unitary perfection under the smaller count. Together with the separately verified 133 simple odd primes in SIMPLE.md, this requires at least 150 distinct prime factors, including 2. This is an exclusion bound and leaves existence open.
