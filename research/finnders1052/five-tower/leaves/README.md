# At least nineteen repeated odd primes when only the binary component supplies five

Let $n>0$ satisfy the unitary perfect identity

$$
  2n=\prod_{p\mid n}(1+p^{v_p(n)}).
$$

Write $a=v_2(n)$. Assume $3\nmid n$, $a\ge125$, $a\equiv2\pmod4$, $25\mid n$, and $5\nmid 1+p^{v_p(n)}$ for every odd prime divisor $p$ of $n$. Then at least **nineteen distinct odd primes** have squares dividing $n$. The finite inequalities in this proof can be checked with rational arithmetic. The conclusion concerns this branch of Erdős problem 1052. Finiteness in the full problem remains open here.

## Two compulsory primes

Let $S$ be the repeated odd primes and $T=S\setminus\{5\}$. The identity gives $25\mid 2^a+1$, because the other factors are coprime to 5. The powers of 2 modulo 25 have period 20 and attain $-1$ at exponent 10. Thus $a\equiv10\pmod{20}$. Since $41\mid2^{10}+1$, we get $41\mid n$. Every odd prime $p\equiv2\pmod3$ dividing $n$ has even exponent, since an odd exponent would make its component divisible by 3. In particular $41\in T$, and each simple odd prime is 1 modulo 3. These elementary implications also have a [Lean proof in the event submission](https://github.com/lefttosolve2/open-math-agents/pull/67174).

## Compressing simple primes into paths

Call an odd prime *simple* when it divides $n$ exactly once. For each simple $r$ whose successor $r+1$ has any simple prime divisor, draw an arrow from $r$ to the least such divisor $p$. The arrows decrease strictly because $r+1$ is even. Each $p$ receives at most one arrow. Two distinct components divisible by $p$ would give $p^2\mid 2n$. The graph is therefore a disjoint union of finite paths, including isolated vertices. A terminal prime $q$ has $q+1=2^s u$, where $s\ge1$ and every prime dividing $u$ belongs to $T$. Indeed any odd divisor of $q+1$ divides $n$, and 5 cannot divide any odd component.

Write $f(p)=1+1/p$ and $W(p)=(p+1)/(p-1)$. If $r\to p$, then $r\ge2p-1$, so $f(p)W(r)\le W(p)$. Induction bounds the product of the $f$'s on a path ending at $p$ by $W(p)$. We improve this bound for small terminals by looking at most four edges upwards. Fix a set $U\subseteq T$ containing 41, and set $B_0(p)=W(p)$. To calculate $B_{d+1}(p)$, any possible incoming vertex has the form $r=2kp-1$. For $k\le13$ retain $r$ if all of the following hold.

* $k\equiv1\pmod3$, since both simple primes are 1 modulo 3.
* $5\nmid k$ and $p\nmid k$, since $5\nmid r+1$ and $p^2\nmid r+1$.
* $r\notin U$, and no prime from 5 through 97 is a proper divisor of $r$.

Take the maximum of $B_d(r)$ over the retained vertices and $W(28p-1)$. The latter covers $k\ge14$ by monotonicity and also exceeds 1, covering a missing incoming vertex. Multiply the maximum by $f(p)$ and take the smaller of this product and $W(p)$. Both bounds hold for every actual path by induction. Treating some composites as possible vertices only increases the bound.

## Summing all possible terminals

For $u=1$, the prime terminals with $q+1<8192$ belong to $\{7,31,127\}$. This follows by checking powers of 2 through $2^{12}$, with 3 already absent. Use $B_4$ at those outside $U$. On larger Mersenne terminals the losses $\delta(q)=2/(q+1)$ sum to at most $1/2048$, by summing over all powers of 2 from $2^{13}$ onwards. Since $W(q)=1/(1-\delta(q))$ and $\prod(1-\delta_i)\ge1-\sum\delta_i$ for nonnegative losses at most 1, their combined factor is at most $2048/2047$.

For $u>1$ supported on $U$, first count all pairs $(s,u)$ giving $q\equiv1\pmod3$, even when $q$ is composite. Write $\chi(u)=1$ for residue 1 modulo 3 and $-1$ for residue 2. For fixed $u$, the loss summed over $s$ is $(1+\chi(u)/3)/u$. This follows by summing over odd $s$ when $u\equiv1$, and positive even $s$ otherwise. Summing the finite Euler products of convergent geometric series over the exponent vectors of $u$ gives

$$
 L(U)=G(U)-1+\tfrac13(H(U)-1),\qquad
 G(U)=\prod_{p\in U}\frac{p}{p-1},\quad H(U)=\prod_{p\in U}\frac{p}{p-\chi(p)}.
$$

Remove the exact losses of every counted pair with $q\le8192$ from $L(U)$, leaving $D$. Each such $q$ corresponds to a unique pair, obtained by removing the power of two from $q+1$. For the actual primes among them outside $U$, multiply by their individual factors $B_4(q)$. This gives an upper bound even if an unrecognized repeated prime is included.

The remaining terminal pairs whose $u$ has any prime factor outside $U$ have total loss at most

$$
 \tfrac43 G(U)\bigl(G(T\setminus U)-1\bigr).
$$

Indeed the reciprocal sum over the known part of $u$ is $G(U)$, the unknown part is nontrivial, and each fixed $u$ costs at most $4/(3u)$. This bound includes small terminals involving an unknown prime. If $D'$ is the sum of $D$ and this last upper bound, then the untreated terminals contribute a factor at most $1/(1-D')$ whenever $D'<1$.

## Covering arbitrary primes

Suppose $|S|\le18$. Start with $U=\{41\}$ and sixteen slots for other repeated odd primes besides 5 and 41. Test the primes $7,11,13,17,\ldots$ in order, skipping 41. At a node with $j$ slots left, let $V$ be the first $j$ eligible primes still untested. Each actual remaining prime is at least the corresponding member of $V$ in increasing order. Thus $G(T\setminus U)\le G(V)$, including when fewer than $j$ actual primes remain. The contribution of all nonsimple prime powers to the abundance ratio is at most

$$
 (1+2^{-125})(1+5^{-2})\prod_{p\in U\cup V}(1+p^{-2}).
$$

Multiply this by the explicit terminal factors and by $1/(1-D')$, using $G(V)$ above. When this rational number is strictly below 2, the entire node contradicts unitary perfection. Otherwise branch on whether the smallest untested prime belongs to $T$, using one slot in the affirmative case. Each split covers both possibilities. Closing a node includes completions by primes of arbitrary size.

The certificate contains **5,240** terminal nodes. Its greatest rational upper bound is strictly below **1.999999979**. The generator enumerates products of known primes recursively. The separate verifier sieves the successor of every candidate integer, reconstructs each branch from the root, checks the rational bound on each terminal node and compares the maximum exactly. Neither program needs a numerical tolerance. These finite calculations and the argument above give the nineteen-prime conclusion. The full path-and-cover argument has not been formalized in Lean.

Run the following in this directory using Python 3.11 or later.

```sh
python3 verify.py cover-16-8192-d4.json
python3 search.py 16 8192 4
```
