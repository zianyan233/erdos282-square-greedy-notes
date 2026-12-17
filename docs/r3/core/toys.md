# Terminal families under the numerical denominator test

Write \(r=a/b=\sum_{i=0}^k n_i^{-2}\) in lowest terms, \(N=n_k\). Throughout this note, **the relaxed test** means strict greedy inequalities at every root and \(b\le q n_0^4\). The parameter \(q\) in this test does not have to be the denominator \(b\). All constructed words are genuine terminating expansions of the indicated rational \(r\), which lies in the lower admissible interval. Realizing each as the final suffix of an expansion whose *original* input denominator is \(q\) would additionally require its prefix and the exact equation for the input. In particular there can be at most one actual terminal suffix of a given length for the fixed input \(1/2\).

## Two and three terms

For \(k=1\), take \(A+g\sqrt2=(1+\sqrt2)^e\) for odd \(e\to\infty\). Then \(A^2+1=2g^2\) and the roots \((g,gA)\) have sum \(2/A^2\). This is the proposed Pell example. A full-dimensional example in the two root variables is \((t,tv)\) for all positive integers \(t\to\infty\), \(t^{3/5}<v<t^{4/5}\). The denominator divides \(t^2 v^2\le t^4\), and the raw lattice of \((t,v)\) choices is Zariski dense in two dimensions. Both families pass the relaxed test with \(q=2\).

For \(k=2\) there is already a polynomial family
\[
 (n_0,n_1,n_2)=(w,w^2+1,w(w^2+1)),\qquad
 r=\frac{w^2+2}{w^2(w^2+1)}.
\]
The last two terms sum to \(1/(w^2(w^2+1))\). At \(w\ge4\) the remainder after the first root is less than the gap to its predecessor. At the second root, \((w^2+1)^{-2}(1+w^{-2})=1/(w^2(w^2+1))<w^{-4}\). Thus the word is strictly greedy and \(b\le2w^4\).

The following Pell family gives smaller incoming denominators. Write
\[
  X+Y\sqrt2=(1+\sqrt2)^e,\quad A+g\sqrt2=(1+\sqrt2)^{3e},
  \quad e\equiv1\pmod6.
\]
Modulo 7 the two components of \(1+\sqrt2\) are \(4,-2\) under the two square-root choices \(\pm3\), so its sixth power is 1. Thus \(X\equiv1\pmod7\). Cubing gives \(A=X(4X^2+3)\). Set
\[
 n_0=(4X^2+3)/7,\qquad n_1=g,\qquad n_2=gA.
\]
Then \(n_0\mid A\), hence \(r=(49X^2+2)/A^2\) and \(b\le A^2\sim(343/4)n_0^3\). The ratio \(n_1/n_0^{3/2}\to 7^{3/2}/(2\sqrt2)>1\) and \(n_2/n_1^2\to\sqrt2\), giving strict greediness for large \(e\). The construction below also allows a two-dimensional family at \(k=2,q=2\).

## An arbitrary number of terms

**Proposition.** For each fixed \(k\ge3\) and
\[
            0<C<\frac{1}{1-2(2/3)^{k-1}},
\]
there are infinite families passing the relaxed test with \(q=\ell\equiv3\bmod4\) prime and \(N\ge\ell^C\). Among the root variables there is a one-dimensional algebraic family and also a set whose Zariski closure has dimension \(k\). For \(k=2\), the same dimension claims hold with fixed auxiliary \(q=2\).

| \(k\) | Allowed \(C\) below the listed number | One verified finite example range in the script |
|---:|---:|---:|
| 3 | \(9\) | \(6\) |
| 4 | \(27/11\) | \(2\) |
| 5 | \(81/49\) | \(7/5\) |
| 6 | \(243/179\) | \(6/5\) |
| 7 | \(729/601\) | \(11/10\) |

**Proof.** For odd \(m\), let \(U_m(X)=\sinh(m\operatorname{arsinh} X)\), the odd polynomial of degree \(m\) with integer coefficients determined by \(U_1=X\), \(U_3=4X^3+3X\), \(U_{m+2}=(4X^2+2)U_m-U_{m-2}\). Its leading coefficient is \(2^{m-1}\) and its linear coefficient is \(m\), so it is primitive. The \(m\) distinct roots are \(\mathrm i\sin(\pi j/m)\) for \(-(m-1)/2\le j\le(m-1)/2\). Grouping them by the reduced denominator of \(j/m\) gives polynomials \(P_d\) of degree \(\varphi(d)\) for \(d\mid m\), with \(P_1=X\) and
\[
                        U_m=\prod_{d\mid m}P_d.
\]
Indeed recursive division by the previously constructed proper-divisor factors is exact over \(\mathbb Q[X]\) by the roots, then exact in \(\mathbb Z[X]\) by primitivity and Gauss's lemma. All factors are positive for \(X>0\).

Take a fixed squarefree odd \(M\) composed of the first sufficiently many odd primes. Then \(\max_{d\mid M}\varphi(d)/M=\varphi(M)/M\) can be made arbitrarily small by divergence of the prime reciprocal series. Since \(\sum_{d\mid M}\varphi(d)=M\), degrees of products of subsets of the \(P_d\) approximate any fraction of \(M\) to within that maximal error, simply by stopping partial sums. Choose such products \(V_i\) of degrees \(d_i\) for \(0\le i\le k-2\). With \(d_{k-1}=M\), we can achieve
\[
    3d_i<2d_{i+1},\qquad d_0/M\text{ as close to }(2/3)^{k-1}
                          \text{ from below as desired}.
\]
For example target the powers of a number slightly below \(2/3\), then make the approximation error small relative to every strict inequality.

Let \(X+Y\sqrt2=(1+\sqrt2)^e\), odd \(e\to\infty\), and put \(A+g\sqrt2=(1+\sqrt2)^{Me}\). Thus \(A=U_M(X)\), \(A^2+1=2g^2\). Form the roots
\[
         (v_0 V_0(X),\ldots,v_{k-2}V_{k-2}(X),g,gA).
\]
Take all \(v_i=1\) for a curve, or take arbitrary integers \(X^\sigma\le v_i\le2X^\sigma\) for a sufficiently small fixed \(\sigma>0\). All consecutive ratios \(n_{j+1}/n_j^{3/2}\to\infty\), uniformly, since \(3(d_i+\sigma)<2d_{i+1}\). This implies the strict greedy tests by summing the at most \(k\) later terms. As the last pair sums to \(2/A^2\) and every \(V_i(X)\mid A\), we have
\[
   b\le A^2\prod_i v_i^2,\quad
   b/n_0^4\ll X^{2M+2(k-1)\sigma-4d_0},
   \qquad N\asymp X^{2M}.
\]
At \(k=2\) choose \(d_0/M>1/2\), giving a negative exponent for \(b/n_0^4\). For larger \(k\), by the stated bound on \(C\) one can choose \(d_i\) then \(\sigma\) so the exponent is strictly below \(2M/C\). To choose \(\ell\) one needs only infinitely many primes \(3\bmod4\). Take any \(\theta>0\) strictly between this exponent and \(2M/C\), let such primes tend to infinity and choose odd \(e\) such that \(X^\theta\asymp\ell\). This is possible since successive odd Pell indices change \(X\) by a bounded ratio. Both relaxed requirements follow for large \(\ell\).

The first choice gives a curve, since the roots are polynomial functions on \(X^2-2Y^2=-1\) and the last root is nonconstant. In the second choice, all first \(k-1\) roots vary on grids with cardinalities tending to infinity in each coordinate. A fixed polynomial vanishing there must have all its coefficients as a polynomial in the first \(k-1\) variables zero for each sufficiently large Pell specialization. The last pair \((g,gA)\) is dense on its irreducible curve, as \(A^2+1=2g^2\) and the transformation is birational onto its image. Hence the closure is the product of \(\mathbb A^{k-1}\) and that curve, of dimension \(k\). ∎

**Limits.** This argument gives no \(q=2\) family for \(k\ge3\), no unbounded \(C\) at these lengths, and no occurrence theorem on actual prime input slices. In particular the calculated \(b\) need not divide \(\ell\) times a realizable prefix lcm squared. A condition that retains only the numerical bound on \(b\) has discarded this information.

## Exact tests

Run `python3 -B r3/core/toys.py`. The [script](toys.py) verifies the polynomial factorizations through odd index 105, the Pell and polynomial examples, strict greedy inequalities and exact prime certificates in the displayed finite ranges. For a candidate \(p=2t3^a+1\), it checks \(3^{2a}>p\), \(2^{p-1}=1\bmod p\), and \(\gcd(2^{(p-1)/3}-1,p)=1\). The order of 2 at each prime divisor would have to contain \(3^a\), so every prime divisor exceeds \(\sqrt p\), proving primality.

The [additional scan](scan.py) exhausts the 1,788,161 reduced rationals with \(4\le n_0\le12\), \(n_0^{-2}<a/b<(n_0-1)^{-2}\), and \(b\le2n_0^4\). Counts of those whose final root has index \(k=1,\ldots,7\) are respectively \(170,313,206,72,12,2,0\). For instance \(53/1924\) terminates at roots \((7,12,72,888,47544,8509527,17631739944)\). The zero at \(k=7\) only applies to this finite scan. See [the exact transcript](toys.out).
