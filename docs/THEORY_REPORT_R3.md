# Greedy squares, Round 3 | Geometry of very late stops

**OPEN_PARTIAL**

Neither an unconditional nor a conditional proof of `OMA.disproof` was obtained. The upstream assertion quantifies over each individual rational in \([0,\pi^2/6-1)\cup[1,\pi^2/6)\). Arbitrarily long finite expansions on different inputs can satisfy that assertion.

Two results change the problem left by [Round 2](THEORY_REPORT_R2.md). They are **paper deductions assuming the external [truncated height inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292)**, abbreviated TV below, with the classical geometric inputs specified in the proofs.

* **Looking backward from a moving stop**, the loss of dimension is unbounded. For every \(s\) there are \(l,A,N_*\) such that whenever the finite last root \(N>N_*\) satisfies \(N\ge q^A\), the last \(l\) roots lie in a fixed finite union of varieties of dimension at most \(l-s\). We work in fixed-margin windows, including \(I=[1/20,1/12]\). The new argument halves the degree of an algebraic approximation at each independent predecessor. The length \(l\) grows with the requested loss \(s\). [Proof of degree descent and the quantifiers](r3/height/degree.md).
* **Looking forward in the singular family**, every fixed number of steps after departure exists for all sufficiently large parameters. The corresponding tuples are Zariski generic, even under the approximation test in §4. Thus any unbounded subsequence of finite stops would satisfy
  \[
                       \frac{\log N}{\sqrt q\log q}\longrightarrow+\infty .
  \]
  Proving the proposed little-oh upper bound on any such subsequence would already give a contradiction. No upper bound of that kind was found. [Proof for all genera](r3/audit/all_genera.md).

The first theorem allows positive-dimensional terminal varieties. The second permits termination after a number of additional steps tending to infinity. The link still needed is a restriction on **which starting inputs ever reach the terminal varieties**. Sections 5 and 6 give the counting and verification status.

## 1. Audit of the Gauss argument

The [line-by-line audit](r3/audit/gauss_audit.md) passes [Gauss (1) and (4)–(5)](r2/polynomial/gauss.md), the latter giving (7) of the Round 2 report. One normalization detail deserves correction. Over a fixed number field \(K\), the weights of the finite places above \(p\) sum to \(\sum_{v\mid p} f_v/[K:\mathbb Q]\le1\), with equality away from the finitely many ramified primes. This only helps the upper bound.

For a fixed length write
\[
 r=a/b=\sum_{j=0}^k n_j^{-2},\quad L=\operatorname{lcm}(n_0,\ldots,n_k),
 \quad N=n_k,\quad W=\log N,\quad H=\log b,\quad w_j=\log n_j .
\]
The input denominator is \(q\). Typically \(r\) is the remainder on reaching the last block, so \(b\) can differ substantially from \(q\). In the fixed-margin setting
\[
      w_0\le(2/3)^k W+O_k(1),\qquad H\le\log q+4w_0+o(W).
\]
A generic sequence on a fixed irreducible closure eventually avoids each fixed proper closed subset. This is the meaning of the asymptotic height statements. Varying \(p,\ell\) varies the points. A component with dense rational points descends to \(\mathbb Q\), and finitely many resolutions and splitting data can use one fixed number field.

On a smooth projective log resolution the reduced inverse coordinate boundary has simple normal crossings. Pulling back the product ample bundle gives a big bundle. Spreading the maps out over the integers outside finitely many primes, each finite boundary contact forces a prime of \(aL\), since \(b\mid L^2\). All maximal logarithmic wedges are sections of \(K_X+D\). The common-fiber norm bound and TV give \(h_{\rm G}\le\log\operatorname{rad}(aL)+o(W)\). The same basis minor clears **all** exchanged coefficients. Thus for the basis and exchanges of Gauss, \(c=(-r,-2/n_0^2,\ldots,-2/n_k^2)\) satisfies
\[
 h(c_{B'\cup F'})\le h(c_{F'})+h_{\rm G}+O_k(1).
\]
Vanishing of individual minors or a common factor cannot increase this bound. One removes simultaneous base points and passes to smaller strata when necessary. If \(N\) is independent over its predecessors the only exchange is with the star, giving
\[
 \log\operatorname{lcm}(b,N^2)+\log r\le\log a+\log L+o(W),
 \qquad 2W\le\log\gcd(b,N^2)+\log L+o(W).
\]
The latter is exactly the desired gcd term. The factor \(2\) costs only a bounded additive constant.

### Arithmetic improvement, verified in Lean

For the full expansion put \(L_0=\operatorname{lcm}_{\rm all} n_j\). For \(p\mid L_0\) let \(e=v_p(L_0),\,f=v_p(q)\) and define
\[
 U=\prod_{f=2e}p^e,\qquad T=\prod_{p\equiv3\ (4),\, f<2e}p^e.
\]
Then
\[
       L_0^2 T\mid U\prod_{\rm all}n_j,\qquad
       T\mid\operatorname{lcm}_{j\notin D'}n_j\quad(|D'|\le2).
\]
Indeed a partial cancellation requires at least two maximal exponents, and at least three at an inert prime by reduction of the sum of unit squares. The charge includes the full power of an inert prime even when absent from \(q\). In particular \(U\mid s(q)=\prod p^{\lfloor f/2\rfloor}\), and \(t(q)=\prod_{p\equiv3\ (4),\,f\ {\rm odd}}p\mid T\). This proves the old divisibility and gives
\(\log L\le(3/2)W+\tfrac12\log(U/T)+o(W)\).
[Arithmetic details](r3/lean/findings.md) and [Lean source](proofs/TerminalLCM.lean).

### What the other external statements supply

The [strong Bombieri–Lang specification](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L406-L423) on an open pair uses integral sections over a fixed finite-type ring. The zeros of the \(n_j\) cannot all be marked at no cost, because the varying primes of the roots are inverted on the torus. Removing only poles gives a different pair whose log general type on each component has not been established. Torus structure theorems do not supply the absent integrality. Fixing a whole input and prefix already determines the remaining greedy choices. A four-term exceptional-set result gives no count while that prefix varies.

[Effective Vojta](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/EffectiveVojta.lean#L1040-L1058) deals with an encoded instance and an exceptional locus. It does not supply a common locus over increasing lengths or an input count on it. [Sharp higher abc](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/SharpHigherABC.lean#L50-L63) leaves the fixed-length exceptional relations described in [Round 2](r2/height/ATG.md). The [Schanuel and period specifications](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/382.md) also do not supply the needed bound. Algebraic independence of prime logarithms is compatible with additive identities of their exponentials. Removing the polynomial part of the inverse-square-root expansion in §4 leaves a bounded rounding error, with no negative power in the required product of fixed linear forms. The moving prime supports are another obstacle. [Detailed comparison and code inspection](r3/audit/gauss_audit.md).

## 2. Terminal varieties that really occur in the relaxed test

Here **relaxed** means actual greedy roots for \(r\) with \(b\le q n_0^4\). The auxiliary \(q\) need not equal \(b\). An occurrence as a suffix of some original \(p/q\) would also require a prefix realizing its remainder. This distinction prevents any inference about the number of inputs of denominator 2 or \(\ell\) from the examples.

* For \(k=1\), \(A^2+1=2g^2\) gives the proposed curve \((g,gA)\) with sum \(2/A^2\). The pairs \((t,tv)\), \(t^{3/5}<v<t^{4/5}\), already fill a two-dimensional closure with auxiliary \(q=2\).
* For \(k=2\), \((w,w^2+1,w(w^2+1))\) has sum \((w^2+2)/(w^2(w^2+1))\). There is a smaller-denominator Pell curve. Take \(X+Y\sqrt2=(1+\sqrt2)^e\), \(e\equiv1\bmod 6\), cube it to get \(A+g\sqrt2\), and use
  \[
   n=(4X^2+3)/7,\quad A=7Xn,\quad
   (n_0,n_1,n_2)=(n,g,gA),\qquad r=(49X^2+2)/A^2 .
  \]
  Here \(n\mid A\), \(A^2+1=2g^2\), \(b=A^2<(343/4)n^3\). This settles the question about adjoining a preceding root to the Pell pair. The [Lean family](proofs/TerminalPell.lean) proves the unbounded choice of parameters, the denominator upper bound, growth inequalities and the exact three upstream remainders. The additional gcd equality and the dimension are [paper calculations](r3/lean/findings.md).

For \(k\ge3\) split an odd Pell polynomial \(U_M(X)=\sinh(M\operatorname{arsinh}X)\) into primitive factors of degrees \(\varphi(d)\) for \(d\mid M\). Choose divisors of \(A=U_M(X)\) of degrees just below the successive reverse-growth ratios to precede \(g,gA\). Small independent integer multipliers on those divisors give a dense grid before the Pell pair. This produces a curve and a closure of dimension \(k\) whenever \(C\) is strictly below \(1/(1-2(2/3)^{k-1})\), with auxiliary inert prime \(\ell\) and \(N\ge\ell^C\). For \(k=2\) it also produces dimension 2 at auxiliary \(q=2\). [Full constructions and proofs](r3/core/toys.md).

| \(k\) | Dimensions constructed | Auxiliary denominator range | Tested \(C\) | Finite scan stops |
|---:|---|---|---|---:|
| 1 | 1, 2 | \(q=2\) | — | 170 |
| 2 | 1, 2 | \(q=2\) | — | 313 |
| 3 | 1, 3 | \(C<9\) | 6 | 206 |
| 4 | 1, 4 | \(C<27/11\) | 2 | 72 |
| 5 | 1, 5 | \(C<81/49\) | \(7/5\) | 12 |
| 6 | 1, 6 | \(C<243/179\) | \(6/5\) | 2 |
| 7 | 1, 7 | \(C<729/601\) | \(11/10\) | 0 |

The last column is a **separate scan** of 1,788,161 reduced strict inputs with \(4\le n_0\le12,\ b\le2n_0^4\). The zero in that box is no exclusion theorem. Fixed auxiliary \(q=2\) for \(k\ge3\), or arbitrarily large \(C\) there, is unresolved by these constructions. [Exact scan and Pell tests](r3/core/toys.out).

## 3. How far the dimension argument goes under TV

### 3.1 Explicit finite thresholds

First restrict the differential matroid to the roots, with \(r\) a function of them. [Compression of a free prefix](r3/core/rank.md) proves
\[
             8H-4w_0\le (1-\delta)W
                \quad\Longrightarrow\quad \dim Z\le k-1
\]
on a finite stratification, for fixed \(\delta>0\). There are \(k+1\) root coordinates. To see the second lost dimension, suppose there is a unique differential relation among them, and let \(i\) be its first nonzero index. Put \(I=[0,i)\), \(D=\log L,\ D_I=\log L_I,\ B_I=\log(b/\gcd(b,L_I^2))\). The roots of \(I\) are free over the rest. Full exchange omitting \(i\), exchange of the free columns with the star, and projection replacing the remaining suffix by its sum give respectively
\[
 D\le 2w_i+H+\log a,\quad 2D_I+B_I\le D+H,\quad
 D_I\ge 2w_i-H-B_I
\]
up to \(o(W)\). The projection works because the free roots and the nonconstant suffix sum are independent. These imply \(W\le D\le 6H+2\log a+o(W)=8H-4w_0+o(W)\), a contradiction. Full independence gives a stronger contradiction directly. The proof also gives the ordinary-differential estimate (6) there for every cut. Dropping freeness when projecting would be invalid.

A second comparison starts with \(r\) and reads the roots forward. Retain \(i\in J\) if \(n_i\) is independent over \(r\) and all its predecessors. Set
\[
 r_i=r-\sum_{j<i}n_j^{-2},\quad Q_i=r_i n_i^2,\quad
 c_i=n_i(1-Q_i^{-1}),\quad D_i=\operatorname{num}(Q_i-1)
\]
at retained indices. Here \(0<c_i<2\), since the final root cannot be retained. For \(S\subseteq J\) put \(M_S=\prod_{i\in S} n_iD_i\) and \(B=\log\operatorname{rad}(ab)\). The [simultaneous inequality](r3/height/chronological.md) is
\[
 \log \frac{M_S}{\operatorname{rad}_{\perp ab}M_S}
            +\sum_{i\in J}\log(2/c_i)\le B+o(W).
\]
The radical excludes primes of \(ab\). For one index one can exclude the primes of every earlier root too. The key form \(d\log r\wedge\bigwedge_{i\in J}dn_i\) has a triangular change to bounded real coordinates \(c_i\), and at finite places to logarithmic differentials of \(n_i\) or \(Q_i-1\). Resolving intersections with earlier zeros forces an extra vanishing when an earlier dependent root shares a prime. The input radical pays only once.

If \(x=n_{k-1}\) is retained, \(d=x/(x,N)\), \(l=N/(x,N)\), then \(D_{k-1}=d^2\). For \(R\) the product of primes of \(x\) absent from \(ab\) and all earlier roots, \(R^2\mid d^2+l^2=xd^2/c_{k-1}\). Substitution yields \(W\le3B+o(W)\). Thus below this budget both final roots are algebraic over the incoming remainder and the earlier roots. This assertion keeps \(r\) in its base. The two-dimension theorem measures dependence among the roots alone.

| Conditional conclusion for \(k+1\) roots | Sufficient left side strictly below 1 by a fixed margin | \(q=N^{o(1)}\) | \(N\ge q^{10}\) |
|---|---|---:|---:|
| Final pair algebraic over remainder and earlier roots | \(6\log q/W+18(2/3)^k\) | \(k=8\) | \(k=10\) |
| Root dimension at most \(k-1\) | \(8\log q/W+28(2/3)^k\) | \(k=9\) | \(k=13\) |

In particular the second statement applies at \(k=20,50\) in both regimes. Neither estimate gives dimension zero there.

### 3.2 Arbitrary codimension in longer windows

The [full proof](r3/height/degree.md) uses [a comparison with earlier and earlier cuts](r3/height/backwards.md). Here the notation changes to offsets \(i\le0\) from the stop, \(n_0=N\). Assume \(\log q=o(W)\). Pass diagonally to a sequence with fixed eventual algebraic identities, generic specializations, and convergent normalized logarithms of each fixed nonzero function. Let \(F\) be the resulting field of rational functions in fixed offsets, and put
\[
           r_i=\sum_{j=i}^0 n_j^{-2},\qquad K_i=\mathbb Q(r_i,n_j:j<i).
\]
Every expression involves only finitely many offsets. Call \(i\) independent if \(n_i\) is transcendental over \(K_i\).

Suppose \(y\in F\) approximates \(n_i\) with \(\log\operatorname{den}y,\log^+|y-n_i|=o(W)\) and has degree \(d\) over \(K_i\). If \(j=i-1\) is independent, there is such an approximation to \(n_j\) of degree at most \(d/2\) over \(K_j\). Here is the mechanism.

1. Put \(x=n_j,\ K=K_j,\ L=K(x,y)\), and take \(\partial=d/dx\) over \(K\). Let \(K'\) be the relative algebraic closure of \(K\) in \(L\). At every sufficiently early fixed cut \(h<j\), use the incoming \(r_h\), integral roots and the triangular change to bounded defects. The pole boundary on roots and the two marks on \(r_h\) give \(h_{K_X+D}\le8(2/3)^{-h}W+o_h(W)\). All functions and differential exponents to be tested are fixed before moving the cut. First take the sequence limit, then \(h\to-\infty\).
2. The negligible-height field \(E_L=\{f\in L:h(f)=o(W)\}\) is closed under \(\partial\). The limiting real valuation satisfies \(v(\partial f)\ge v(f)\). Taylor expansion of \(P(x+T)/P(x)\) for \(P\in K[X]\) shows that \(x\) cannot approach an algebraic constant over \(K\) to positive valuation. For \(\lambda=r_j^{-1/2}\), \(x-\lambda\) therefore has transcendental residue over the earlier algebraic residue field. But \((y/\lambda^{3/2})^2\) has residue \(1/\bar c_j\), a nonsquare in the rational function field in \(\bar c_j\). Thus \([L:K'(x)]\ge2\).
3. On the corresponding generic curve over \(K'\), construct a function \(G\notin K'\) with \(h(G)=o(W)\). In genus zero or one use a logarithmic derivative of a function supported at infinity and finite ramification. In higher genus use a relative pluricanonical section on a stable family, divided by a power of \(dx\), and take the norm. The construction uses [bigness over the moduli image](https://content.algebraicgeometry.nl/2017-1/2017-1-002.pdf#page=6). The [tensor descent calculation](r3/height/backwards.md) verifies the full \(m(e-1)\) order needed when descending a power at a ramified divisor. Ordinary regularity upstairs alone would be insufficient.
4. Differential linear disjointness over \(E_L\cap K'\) and two normalized traces give \(g_0\in E_L\) with \(\partial g_0=1\). Hence \(x-g_0\in K'\) is an approximation of degree at most \([K':K]\le d/2\). The second trace after specialization avoids any need for a rational point over the field of small constants.

Offset 0 is dependent by \(r_0 n_0^2=1\). If there were an earliest dependent offset, taking that root itself as \(y\) would force its finite degree to be at least \(2^a\) for arbitrarily long runs of independent predecessors. Thus there are infinitely many dependent offsets. A fixed collection of \(s+1\) of their equations can be written using a single earlier \(r_h\), costing just one extra generator. Diagonal avoidance of algebraic sets of codimension \(s\) now proves the finite-window statement at the beginning of this report. No exchange of a varying-length TV error with an infinite limit is used.

The [stronger dependence over all negligible-height functions](r3/height/backwards.md) holds at every offset. If the total transcendence degree over that enlarged field is one, [the generic fiber is a rational curve with at most two poles](r3/core/backward.md). Every finite window is Laurent polynomial in a common parameter after extending constants. Once two poles occur, subsequent transition maps are monomials. We do not know that the rank is one, or that all such towers are impossible.

## 4. Forward test on the singular family

Put \(T=9\cdot 2^b/4,\ q=T^2-1,\ p=(q+81)/16,\ b\ge4\). This is a reduced input in \(I\). Starting with \(T_0=T,\ T_{i+1}=2T_i^2-1\), put \(z=T_{b-1},\ n=T_b=2z^2-1\). After roots \(4,2^b\) the exact block in [Round 2](r2/polynomial/sparse.md) ends at \(n\) with incoming remainder \(1/(n^2-1)\). The next roots are \(n^2\) and \(m=n^3-(n-1)/2\). The remaining rational and its next root are
\[
 R(z)=\frac{(4n^2-3n+1)/2}{2n^4(n-1)m^2},\qquad
 x_1=\lceil R(z)^{-1/2}\rceil\sim16\sqrt2\,z^9 .
\]
The displayed fraction is reduced of degrees 4 and 22 in \(z\). The successive square excesses at \(n,n^2,m\) are \(1,n^2,n^3+(n-1)^2/4\). The small consecutive coefficients required by [the power test H](r2/height/POWER.md) are lost. At \(x_1\) the numerator is already of order \(n^2\).

**Unconditionally**, every fixed nonzero polynomial in \(z,x_1\) vanishes for only finitely many parameters. [The departure proof](r3/audit/departure.md) applies Siegel to a hypothetical curve and all its fixed Chebyshev pullbacks. The irrational leading quotient forces two conjugate poles with residue field \(\mathbb Q(\sqrt2)\). Riemann–Hurwitz on the pullbacks of unbounded degree forces all finite ramification to be simple above \(\pm1\). Hence \(z^2-1\) has square class 1 or 2 at the rational points, contradicting \(z^2-1=q S_{b-1}^2\) and \(q\equiv7\bmod8\).

**Under TV**, no fixed index admits a first algebraic approximation of subpower denominator and subpower additive error in \(z\), even on an infinite subsequence. In particular \(z,x_1,\ldots,x_t\) are generic for every fixed \(t\). An exact stop at \(x_t\) would already give the polynomial relation \(r_t x_t^2=1\) after clearing denominators. The proof is organized as follows.

* [Affine saturation](r3/audit/saturation.md) uses \(\log\operatorname{rad}(z^2-1)\le\log z+o(\log z)\). At finite places \(dz/(z^2-1)\wedge\bigwedge dx_i\) is logarithmically regular on the integral chart. In the bounded \(c_i\) coordinates its real norm is \(O(1/z)\). This exhausts the TV bound. In particular no fixed nonzero polynomial in the defects has a power-small absolute value.
* [Simple prime divisors](r3/height/fresh.md) follow by resolving a coprime pair of polynomials and marking an extra strict transform. Every fixed irreducible polynomial in the independent coordinates other than \(z\pm1\) has simple prime divisors of total logarithm \(\log |P|-o(\log z)\), avoiding any fixed coprime list. A wholly ramified divisor is impossible. A single unramified sheet suffices to evade this test. The [cubic and parity restrictions](r3/audit/constant_field.md) are intermediate tests and do not settle arbitrary covers.
* [Differential descent](r3/core/descent.md) at a minimal approximation index forces functions of height \(o(\log z)\) on finite rational lifts to be constants. The valuation argument excludes a rational successor in the last independent variable even over the algebraic closure of the earlier field.
* [The generic curve argument](r3/audit/generic_curve.md) excludes genera zero and one. In higher genus the [stable-family proof](r3/audit/all_genera.md) produces a nonzero function vanishing over infinity whose only affine poles are at finite ramification. Vertically and at the real limiting valuation it is integral by the local logarithmic derivative calculation. Simple prime contacts force a negligible denominator, contradicting the constant-field conclusion. An [alternative Wronskian proof](r3/height/wronskian.md) uses semiampleness of the Hodge line and stable reduction instead of the bigness step.

There is also a [shorter derivation using the degree descent of §3](r3/height/degree.md#two-specializations). The base factor \(dz/(z^2-1)\) supplies exactly the archimedean gain needed to cancel the finite count. The same note gives a direct check at the penultimate backward offset.

With \(r_i=a_i/b_i\) incoming at \(x_i\), the resulting fixed-index scales are
\[
 \frac{(\log x_i,\log a_i,\log b_i)}{\log z}
       =(w_i,\,2w_i-14,\,4w_i-14)+o(1),\qquad
       w_i=9(3/2)^{i-1}.
\]
Since \(\log z\sim 2^{b-1}\log(2T)\sim\sqrt q\log q/9\), any terminating subsequence has \(\liminf\log N/(\sqrt q\log q)\ge(3/2)^{i-1}\) for **each** fixed \(i\), proving divergence. One also gets a unit-numerator example of this lower-bound phenomenon. Start anew at \(1/Q_b\) with \(Q_b=n^2-1\). The same suffix starts at \(n\), and \(\log Q_b\sim4\log z\). Thus for any finite stops on this sequence, \(\log N/\log Q_b\to\infty\). The prior roots are too small to interfere with this restarted greedy tail. Neither family supplies a known nonterminating member.


## 5. Counting and the sparse interval

For inert \(\ell\), write \(E_\ell(j)\) for the number of \(p/\ell\in I\) with a finite last root in \([2^j\ell^{7/3},2^{j+1}\ell^{7/3})\). The count below these bins is \(O(\ell^{25/27})\) by [Round 1 S](PRIME_SLICE.md). [Round 2 S2](r2/slices/findings.md) gives \(o(\ell)\) through \(N\le\ell^{159/65-\epsilon}\), hence for the union of bins with \(j+1\le(22/195-\epsilon)\log_2\ell\). The unrestricted late sum remains uncontrolled relative to the target
\[
       \liminf_{\ell\to\infty,\ \ell\equiv3\ (4)}
           \frac1\ell\sum_{j\ge0}E_\ell(j)<\frac1{30}.
\]
For each fixed prime the sum is finite trivially. What is missing is a uniform saving as the prime grows. We do not have the proposed \(O(\ell^{1-\delta}(1+j)^{-1-\delta})\) estimate.

**Why the new dimension bound does not give that estimate.** Even a single free root in a fixed window can range to \(O_k(N^{(2/3)^k})\) at its earliest position, with a larger power at later positions. Taking just the predecessors after solving for \(N\) costs \(N^{2(1-(2/3)^k)+o(1)}\) by their raw ranges. More algebraic equations give finite fibers after fixing suitable independent positions on strata, but a bound \(l-s\) with unspecified \(l\) leaves both the positions and their sizes uncontrolled. An estimate using a positive power of the bin endpoint grows geometrically in \(j\). Capping that estimate by the number of numerators per prime cannot provide a strict saving in the total. In particular \(N\) being algebraic over a tuple is compatible with rapid growth, as the Pell examples show.

**Sparse interval.** Write \(p=(\ell+d)/16\), \(\ell\in(X,2X]\). [Round 2, (4)](THEORY_REPORT_R2.md) gives \(N\gg(\ell/d)^{243/64}\) simultaneously for \(1\le d\le X^{1/2000}\) outside \(O(X^{1-1/500})\) exceptional primes. It allows \(N=\infty\). This round gives an additional [unconditional power-saving exclusion](r3/audit/sparse.md) at **fixed** positive \(d\). For the first four roots \(4,n,m,h\), each fixed nonzero polynomial \(P(\ell,n,m)\) vanishes for \(O_{P,d}(X^{1-\delta})\) candidate primes. Each fixed rational formula \(h=G(\ell,n,m)\) also works on at most \(O_{G,d}(X^{1-\delta})\) primes. The proof bounds small-polynomial conditions in the integer gap \(dn^2-16\ell\) and the next rounding error by counting close pairs and differentiating the gap function. This excludes fixed rational descriptions on a dense set. The proof does not exclude higher-degree algebraic formulas for \(h\), or control the later occurrence of multiples of \(\ell\). The extra fixed-\(d\) assertion does not inherit the growing window of Round 2.

### One bottleneck and two concrete tests

The bottleneck is **realizability of a very late terminal configuration from the specified inputs**. A contradiction for the singular family would result from excluding every unbounded sequence of actual finite stops there. Such a sequence would have fully generic fixed forward blocks and infinitely many dependent positions in the backward limit. These statements coexist because their windows can be arbitrarily far apart.

1. In the backward field, determine whether \(F/E\) has finite transcendence degree, and in rank one test the compatible Laurent systems of [the curve reduction](r3/core/backward.md). The next test has exact degree constraints \(3d(n_{i-1})\le2d(n_i)\) and \(2d(n_i)\le d(r_i)\le4d(n_i)\) in addition to the sum identity. The two-pole case has monomial transition maps. A rank-one exclusion alone would leave higher ranks.
2. On prime inputs, a sufficient bridge would bound the number of **distinct input numerators** reaching any of the exceptional components summed over all heights. On the singular inputs a uniform upper bound \(\log N=O(\sqrt q\log q)\) even on an infinite terminating subsequence would contradict §4. Proving such a bound for all finite stops of that family would suffice for a disproof under TV. The [terminating approximants](prior-sq-STATUS.md) obstruction still precludes concluding this from a tested finite prefix and congruences.

## 6. What was verified

The [combined log](verify_r3.log) comes from `R3_PROBE=1 bash verify_r3.sh`. The default [script](verify_r3.sh) repeats the Python and Lean checks locally and includes the recorded comparator type probe. Setting `R3_PROBE=1` repeats the small pinned network fetch. All proofs using TV, the algebraic geometry of families, and the all-depth extrapolations are outside the Lean check.

| Artifact | Scope |
|---|---|
| [TerminalLCM.lean](proofs/TerminalLCM.lean) | The valuation charges, deletion rules, upstream finite-stop transfer and numerical Gauss implication. `gauss_budget` explicitly assumes a height comparison. |
| [TerminalPell.lean](proofs/TerminalPell.lean) | Unbounded Pell triples with exact upstream termination at the third selected root. |
| [OffsetDescent.lean](proofs/OffsetDescent.lean) | The degree gap, infinitely many dependent positions, finite blocks and a rank budget under explicit abstract hypotheses including the halving step. The geometric proof supplying those hypotheses remains on paper. |
| [Toy scan](r3/core/toys.py), [departure and sparse checks](r3/audit/checks.py), [height checks](r3/height/checks.py), [arithmetic checks](r3/lean/checks.py) | Exact finite enumerations, Pell factor and primality certificates, integer ceiling and discriminant identities, 16,456 final pairs, Jacobians and thresholds. Finite tests have no universal quantifier over stops. |

The [locked compiler audit](r3/lean/verify.sh) checks all 46 named theorems against the upstream import at `9097e2f9` in Lean 4.33.1. Their axiom dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `native_decide` or custom axiom occurs in the three files. There is no target proof in either disproof category.

**External code status.** At [openai/math d8a83e95](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory), the [metadata inspection](r3/audit/gauss_audit.md) counts 569 Lean files and 3,223,824 source bytes under Vojta, 234 and 1,147,578 under EffectiveVojta, 333 and 1,430,698 under ABC. Sharp higher abc is under Vojta/Unbounded. These are subtree counts, excluding external dependencies. The external tree pins Lean 4.34.1. [The interface probe](r3/lean/probe.sh) typechecked proposition definitions extracted from the two comparator files, using a derivation namespace change and disambiguated composition notation for TV. This did not import, verify or port either external proof. The [external scope document](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/383.md) and [local probe log](r3/lean/probe.log) identify that boundary precisely.
