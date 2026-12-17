# Products of gaps and products of denominators

Two complementary results use the same quadratic iteration. The first is elementary and works in a finite window. The second uses a published integral-point bound. Both distinguish rationality of the sum from any prescribed initial list of roots.

## R1. Linear independence of rational gap classes

Write \(r_j\) for the positive rational tail **before** root \(n_j\), with \(r_{j+1}=r_j-1/n_j^2>0\). Put \(s_j=n_j^2-1/r_j\). Use the multiplicative group \(\mathbb Q_{>0}/\mathbb Q_{>0}^2\) as a vector space over \(\mathbb F_2\), whose coordinates are prime valuations modulo 2. A relation means that the product over a nonempty subset is a rational square.

Consider a window with \(s_0,\ldots,s_l>0\), \(l\ge1\), reindexing at its left endpoint. Let \(B\ge2\) bound the **numerators and denominators** of these reduced gaps. Set \(D_*=2^{l+1}\). Assume
\[
    n_0^2>\big(4(3B^5)^{D_*}\big)^{2D_*+5}.                 \tag{R}
\]
Then among \(s_0,\ldots,s_{l-1}\) the only relations are products of steps for which \(s_{j+1}=s_j/4\). Each such step starts with the square of an even positive integer. In particular, deleting all these steps leaves a linearly independent family. This statement uses neither greediness nor an asymptotic assumption.

**Proof.** The formal iterates
\[
 U_0=X,\qquad U_{j+1}=U_j^2/s_j-U_j+s_{j+1}
\]
have degrees \(2^j\) at index \(j\), and \(U_j(n_0^2)=n_j^2\). At any zero of \(U_j\), all later \(U_t\) equal \(s_t\) by induction. Thus these iterates are pairwise coprime. Also
\[
 s_j U_{j+1}=(U_j-s_j/2)^2+s_j(s_{j+1}-s_j/4).
\]
Over \(\mathbb C\) this polynomial is a square exactly when the last constant is zero. Indeed two polynomial squares differing by a nonzero constant would have constant sum and difference.

For a relation indexed by \(J\subseteq\{0,\ldots,l-1\}\), form \(W=\prod_{j\in J}U_{j+1}\) of even degree \(D=2m\le D_*\). Its leading coefficient is a rational square, since that of \(U_{j+1}\) has class \(s_j\). Its value at \(n_0^2\) is also a square. By the recursion, the sum of absolute coefficients of \(U_t\) is at most \((3B)^{2^t-1}\), and a common positive denominator is at most \(B^{2(2^t-1)}\). For the latter, square the former denominator and multiply by the numerator of \(s_{t-1}\) and denominator of \(s_t\). Consequently some integer \(1\le T\le B^{2D}\) clears \(W\), and \(P=T^2W\) is integral, with positive square leading coefficient \(a^2\), coefficient sum in absolute values at most \(H=(3B^5)^D\), and integer square value at \(n_0^2\).

Here is the explicit square test at infinity. Let \(V(X)=\sum_{t=0}^m b_t X^{m-t}\), \(b_0=a>0\), match the leading \(m+1\) coefficients of \(P\) with \(V^2\). The recurrence
\[
 2a b_t=[X^{2m-t}]P-\sum_{0<j<t} b_j b_{t-j}
\]
shows \((2a)^{2t-1}b_t\in\mathbb Z\) for \(t\ge1\). Thus \(L=(2a)^{2m}\le(4H)^m\) clears \(V\). The binomial expansion of the square root gives \(|b_t|\le\sqrt H(2H)^t\). Indeed each composition of \(t\) contributes at most \(\sqrt H H^t\), and there are at most \(2^t\) compositions. Hence \(\|V\|_1\le(4H)^{m+1}\), and \(E=V^2-P\) has degree at most \(m-1\) and \(\|E\|_1\le(4H)^{2m+3}\).

Suppose \(E\ne0\). At a positive integer \(x>(4H)^{4m+5}\) it cannot vanish, by the elementary root bound \(1+\|L^2 E\|_1\) on the nonzero integral polynomial. Also \(V(x)\ge x^m/2\). If \(P(x)=Y^2\) for an integer \(Y\ge0\), then
\[
 1/L\le|V(x)-Y|=|E(x)|/(V(x)+Y)\le 2(4H)^{2m+3}/x,
\]
a contradiction. Apply this at \(x=n_0^2\), using (R), to get \(E=0\). Pairwise coprimality now forces each chosen \(U_{j+1}\) to be a square over \(\mathbb C\), proving the forward direction.

Conversely at an exceptional step, \(2n_{j+1}\sqrt{s_j}=2n_j^2-s_j>0\). In lowest terms \(\sqrt{s_j}=u/v\) gives \(2uvn_{j+1}=2v^2 n_j^2-u^2\), forcing \(v=1\) and \(2\mid u\). This proves the converse and the assertion about parity. ∎

**Growing windows.** For an infinite rational sum with \(0<s_i\le C\) eventually, every sufficiently late window starting at \(i\) of length \(\lfloor(1/2-\epsilon)i\rfloor\), \(0<\epsilon<1/2\), has *all* its gap classes independent. Indeed, \(n_i\to\infty\) and the recursion gives \(n_{i+1}\gg_C n_i^2\), hence \(\log n_i\gg_C 2^i\) with an orbit-dependent constant. For the fixed input denominator \(q\), the integers
\[
 A_j=q\left(\prod_{t<j}n_t^2\right)r_j,\qquad A_{j+1}=s_j A_j
\]
bound both parts of each gap by \(\exp(O(j+1))\), so the log of the right side of (R) is \(O(i 4^l)=o(2^i)\). An integer-square gap \(s_j=u^2\) sufficiently far out forces equality in
\[
 (2u n_{j+1})^2-(2n_j^2-u^2)^2=4s_js_{j+1}-s_j^2
\]
since the right side is bounded and distinct integer squares on the left are spaced by at least \(2n_j^2-u^2\). Its root must halve at every subsequent step, impossible. This excludes exceptions and proves the claim. In particular the prime support in such a window has size at least the window length. Merely having a large numerator would not imply this.

For an arbitrary infinite rational orbit the fixed-length version still applies on late windows with \(\log B=o(\log n_i)\). On the experimentally typical \(3/2\)-growth scale the gaps can be of order \(n_i\), so (R) is not automatic.

## R2. A separate test for near-quadratic reciprocal series

This extension permits nonsquare denominators. Let \(a_i\to\infty\) be positive integers, \(a_i^2/a_{i+1}\to1\), and suppose \(\sum 1/a_i\) is rational. Write \(\operatorname{sf}(v)=\prod_{p:\,v_p(v)\text{ odd}}p\) for the squarefree kernel modulo squares. Then
\[
 \liminf_{i\to\infty}\frac{\log\operatorname{sf}(a_i)}{i}
 \ \ge\ \frac{\log2}{12800}.
 \tag{A}
\]
More generally, for any fixed nonempty set \(J\subseteq\{0,\ldots,l\}\), the same conclusion holds for \(\operatorname{sf}(\prod_{j\in J}a_{i+j})\) with 12800 replaced by \(50(\sum_{j\in J}2^{j+2})^4\). In particular no fixed window of the late denominators can have even a single nonempty square subproduct. This gives a square-restricted result in the direction of [Erdős #243](https://www.erdosproblems.com/243). It does not prove its general Sylvester-recurrence assertion.

**Proof.** Use tails \(r_i\), integers \(A_i=q(\prod_{t<i}a_t)r_i\) and gaps \(s_i=a_i-1/r_i=A_{i+1}/A_i\) in this notation. The growth hypothesis gives \(a_i r_i\to1\) by a geometric bound on the later terms. Thus \(s_i=a_i r_{i+1}/r_i\to1\). Consequently \(\log A_i=o(i)\) by telescoping, while \(\log a_i\asymp 2^i\) since \(\log a_{i+1}=2\log a_i+o(1)\) and the sequence diverges.

Begin the same recurrence of polynomials at \(U_0=X\), using the gaps from index \(i-2\) onward. Then \(U_{j+2}(a_{i-2})=a_{i+j}\). For all large \(i\), each quadratic link has minimum \(s_{t+1}-s_t/4>0\) on the real axis. Every critical value of a composition is the forward image of a real vertex value by the chain rule, hence is positive. Thus each \(U_{j+2}\) has simple roots over \(\mathbb C\), and coprimality holds as before. Set \(P=\prod_{j\in J}U_{j+2}\). Its degree \(m=\sum_{j\in J}2^{j+2}\ge4\) is fixed. It has no repeated roots and, by the height estimate in R1 for a fixed number of links, there is an integer \(T\ge1\) with \(TP\in\mathbb Z[X]\), \(\log T=o(i)\) and \(\log\|TP\|_1=o(i)\).

Writing \(P(a_{i-2})=b y^2\) with \(b\) squarefree gives an integral point for \((TP)(X)=(Tb)Y^2\). [Bérczes, Evertse and Győry, Theorem 2.2, formula (2.6)](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4), with \(K=\mathbb Q\) and only the infinite place, gives
\[
 \log a_{i-2}\le (4m)^{212m^4}\exp\big(50m^4(\log b+o(i))\big).
\]
Taking another logarithm proves the asserted bound, including (A) for \(J=\{0\}\). ∎

For consecutive square denominators the degree-three construction in [the cubic note](inverse/cubic.md) gives a better constant. Its geometric-mean consequence applies to reciprocal squares without imposing a limit on the successive ratios.

### Stronger single-denominator bound

In (A) the constant \(12800\) can be replaced by **6**. In particular a rational total under the stated near-quadratic growth excludes even a sparse infinite subsequence of square denominators.

To prove this, write \(a_i=bv^2\) with \(b=\operatorname{sf}(a_i)\). Put \((s,t,u)=(s_{i-2},s_{i-1},s_i)\), \(W=a_{i-2}-s/2\), and \(h=t-s/4\). Then
\[
 a_{i-1}=W^2/s+h,\qquad
 t b v^2=a_{i-1}^2-t a_{i-1}+tu.
\]
Define \(X=W^2\), \(Y=s vW\), \(A=s(2h-t)\), \(B=s^2(h^2-th+tu)\). We have
\[
 tbY^2=X^3+A X^2+B X.
\]
Here \(B\ne0\) and \(A^2-4B\ne0\) eventually, by \(s,t,u\to1\). Each of \(s,t,u,h,A,B\) has log height \(o(i)\). With \(p=tb\), the substitution \(X'=pX,\ Y'=p^2Y\) yields
\[
 Y'^2=X'^3+pA X'^2+p^2B X'.
\]
Translate to \(x=X'+pA/3\) to remove the quadratic term. This cubic's polynomial discriminant is \(p^6B^2(A^2-4B)\). All denominators of \(x,Y'\) and the two short Weierstrass coefficients divide a common positive integer \(T=\exp(o(i))\), because \(a_{i-2},b,v\) are integral and only a fixed number of small-height rationals enter. Pass to \(T^2 x,T^3 Y'\). The integral model now has nonzero discriminant bounded in absolute value by \(b^6\exp(o(i))\), with coefficient sizes at most \(b^3\exp(o(i))\). Also \(\log|T^2 x|\gg 2^i\), since \(p\) is bounded away from zero and \(W\sim a_{i-2}\).

By [Hajdu and Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=2), on an integral model \(y^2=x^3+\alpha x+\beta\) of nonzero polynomial discriminant \(\Delta\), one has
\[
 \log\max(2,|x|,|y|)\ll
 |\Delta|\log^9(2+|\Delta|+|\alpha|+|\beta|).
\]
Indeed their first constant is \(O(\sqrt{|\Delta|}\log^4(2+|\Delta|))\) and the second is polynomial in the indicated sizes. Apply this on any subsequence with \(\log b=O(i)\). The log factor is \(\exp(o(i))\), so \(2^i\ll b^6\exp(o(i))\), proving the improved liminf bound. Subsequences with \((\log b)/i\to\infty\) require no estimate. ∎

### Final refinement for a single denominator

The field-discriminant estimate [(Q) in the quartic supplement](inverse/quartic_refinement.md) replaces the 6 here by **2**, hence
\[
 \liminf_{i\to\infty}\frac{\log\operatorname{sf}(a_i)}{i}\ge \frac{\log2}{2}.
\]
Indeed take \(T\) above divisible also by the denominators of \(t,A,B\), still with \(\log T=o(i)\). Then
\(\Delta=T^{12}b^6t^6B^2(A^2-4B)\)
is divisible by \(b^6\), so the factor \(|\Delta|/b^4\) in (Q) is at most \(b^2\exp(o(i))\). The rest of the argument is unchanged. The block bound for arbitrary fixed \(J\) continues to use the hyperelliptic estimate.
