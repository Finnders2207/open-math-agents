# A distinct prime for each factor of five in the binary exponent

Write $v_p(n)$ for the exponent of $p$ in $n$. Assume $n$ is unitary perfect, $3\nmid n$, and $v_2(n)=2\cdot5^j u$ with $u$ odd. Then there are at least $j$ **distinct** odd primes $q\ne5$ with all of these properties.

* $q\equiv2\pmod3$ and $q^2\mid n$.
* Either $q\mid u$, or some odd prime $p\ne q$ dividing $n$ contributes an **odd** power of $q$ through $1+p^{v_p(n)}$.

For $u=1$ every one of the $j$ primes needs an odd supplying component. The theorem counts the primes receiving a contribution. A single component may supply more than one of them. This theorem applies whether or not an odd component supplies 5.

When 5 is supplied solely by the binary component, the separate Lean theorem `FiveTower.repeated_count` gives

$$
v_5(n)\leq \#\{q\text{ odd prime}: q^2\mid n,\ q\equiv 2\pmod 3\}.
$$

## Proof

Set $x_i=4^{5^i}$. Each $x_i$ is even and congruent to 4 modulo 15. Passing from $x$ to $x^5$ gives

$$
 x^5+1=(x+1)\,5Y,\qquad Y=(x^4-x^3+x^2-x+1)/5.
$$

For $x=15t+4$, set $b=3t+1$. Direct expansion gives

$$
Y=1+b(40+525t+2250t^2+3375t^3)
=41+645t+3825t^2+10125t^3+10125t^4.
$$

Consequently $Y$ is 2 modulo 3, is 1 modulo 5, and is coprime to $x+1=5b$. At least one prime $q\equiv2\pmod3$ has odd valuation in $Y$, since otherwise $Y$ would be 1 modulo 3. This $q$ is fresh and occurs to odd multiplicity in $x^5+1$. Every previously obtained odd prime other than 5 keeps its valuation under the fifth power, by lifting the exponent. Starting at $x_0+1=5$ therefore yields at least $j$ distinct non-five primes with odd valuation in $x_j+1$.

The full binary component is $x_j^u+1$. Since $u$ is odd, every chosen $q$ divides this component and hence $n$. All such $q$ have even valuation in $n$, as $3\nmid n$ excludes an odd exponent for $q\equiv2\pmod3$. If $q\nmid u$, lifting the exponent preserves its odd valuation from $x_j+1$. The identity $2n=\prod_{p\mid n}(1+p^{v_p(n)})$ then requires an odd contribution from at least one other component. The $q$-component itself is 1 modulo $q$.

If 5 only comes from the binary component, take $j=v_5(v_2(n))$. Lifting the exponent gives $v_5(n)=j+1$. Counting the $j$ non-five primes together with 5 gives the displayed lower bound, since 5 also has an even exponent in this branch.

`FiveTower.lean` contains the proofs of `layers`, `repeated_count`, and `source_targets`. The signatures use the weaker assumption that the exponents of the primes congruent to 2 modulo 3 are even. The file imports the upstream reduction `OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1` and the multiplicity lemmas from the pinned Mathlib. The finite nineteen-prime bound for the binary-only branch and its replay instructions are in [leaves/README.md](leaves/README.md).
