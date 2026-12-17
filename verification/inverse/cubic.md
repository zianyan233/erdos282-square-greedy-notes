# A cubic integral point from three consecutive remainders

## Exact local identity

Let \(x\) be a finite or convergent infinite sum of reciprocal squares of positive integers \(n_i\), indexed from zero, and assume \(x\) is rational with reduced denominator \(q\). Use tails **before** each subtraction,
\[
 F_i=x-\sum_{j<i}n_j^{-2},\qquad
 D_i=q\prod_{j<i}n_j^2,\qquad A_i=D_i F_i\in\mathbb Z,\qquad
 s_i=n_i^2-1/F_i=A_{i+1}/A_i .
\]
At each index with \(F_{i+2}>0\), all three \(A_i,A_{i+1},A_{i+2}\) are positive. The relations \(A_{i+1}=n_i^2 A_i-D_i\) and \(D_{i+1}=n_i^2D_i\) give
\[
 n_{i+1}^2=n_i^4/s_i-n_i^2+s_{i+1}.
\]
Multiplying by \(A_{i+1}n_i^2\) yields an integral point
\[
 A_{i+1}Y^2=A_i X^3-A_{i+1}X^2+A_{i+2}X,\qquad
 X=n_i^2,\quad Y=n_i n_{i+1}.
\]
Put \(P_i=\operatorname{num}(F_i)\) in lowest terms. The common gcd of the three coefficients is \(\gcd(A_i,D_i)\), since it already equals \(\gcd(A_i,A_{i+1})\) and this divides \(A_{i+2}\). Thus the largest coefficient after division by the common gcd is
\[
 H_i=P_i\max(1,s_i,s_i s_{i+1}).
\]

**Pointwise bound.** Either \(s_{i+1}=s_i/4\), or
\[
                  2\log n_i\le 12^{17172} H_i^{4050}.\tag{1}
\]
Indeed, the normalized cubic has three distinct roots precisely when \(A_{i+1}^2\ne4A_iA_{i+2}\). Use [Bérczes, Evertse and Győry, Theorem 2.2, p. 730](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4) for \(f(X)=bY^2\), over \(\mathbb Q\), with only the infinite place in \(S\), \(\deg f=3\), and \(b\) the normalized middle coefficient in absolute value. Their joint logarithmic height is \(\log H_i\). The exponents are \(212\cdot3^4=17172\) and \(50\cdot3^4=4050\). This gives an explicit estimate. A stronger asymptotic estimate follows from the elliptic form of the equation.

In the exceptional case \(s_i\) is the square of an even positive integer. In fact
\[
 2n_{i+1}\sqrt{s_i}=2n_i^2-s_i>0.
\]
Writing \(\sqrt{s_i}=u/v\) in lowest terms gives \(2uvn_{i+1}=2v^2n_i^2-u^2\), whence \(v\mid u^2\), \(v=1\), and \(2\mid u\). There cannot be an infinite final stretch of exceptions, because each step in it would quarter a positive number which must stay at least four.

## Refinement using the elliptic discriminant

Write \(a,b,c\) for \(A_i,A_{i+1},A_{i+2}\) divided by their common gcd, and write \(b=\delta w^2\) with \(\delta\) squarefree and \(w>0\). Thus \(H_i=\max(a,b,c)\) and \(bY^2=aX^3-bX^2+cX\). At any nonexceptional triple,
\[
 \log n_i\ll a^2 c^2\delta^6 |b^2-4ac|\,\log^9(2H_i)
          \ll H_i^{12}\log^9(2H_i).\tag{1a}
\]
In particular the squarefree part of the normalized middle coefficient enters explicitly. To prove it, set
\[
 U=a\delta X,\quad V=a\delta^2 wY,\quad
 x'=9U-3b\delta,\quad y'=27V.
\]
These are integers satisfying
\[
 V^2=U^3-b\delta U^2+ac\delta^2 U,\quad
 y'^2=x'^3+A x'+B,\quad
 A=27\delta^2(3ac-b^2),\quad B=27b\delta^3(9ac-2b^2).
\]
The discriminant of the monic short cubic is
\[
 \Delta=-4A^3-27B^2=3^{12}a^2c^2\delta^6(b^2-4ac)\ne0.
\]
Apply [Hajdu and Herendi, Theorem 1, p. 2](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=2). In their notation \(c_1\ll |\Delta|^{1/2}\log^4(2H_i)\), \(\log c_1\ll\log(2H_i)\), and \(\log c_2\ll\log(2H_i)\) since \(|A|\ll H_i^4\), \(|B|\ll H_i^6\), and \(|\Delta|\ll H_i^{12}\). The theorem bounds \(\log y'\) by a constant times \(c_1\log(c_1)(c_1+\log c_2)\). As \(y'\ge n_i\), (1a) follows. For an equivalent convenient lower bound at sufficiently large \(n_i\), put
\[
  J(n)=\frac{(\log n)^{1/12}}{(\log\log n)^{3/4}}.
\]
Then \(H_i\gg J(n_i)\), directly if \(H_i\ge\log n_i\) and by (1a) otherwise.

## Fixed-height and LCM consequences

Write \(\Lambda_i=\operatorname{lcm}_{j<i}n_j\) with \(\Lambda_0=1\). The denominator of \(F_i\) divides \(q\Lambda_i^2\), so \(P_i\le q\Lambda_i^2 F_i\). At every nonexceptional triple the starting denominator must satisfy
\[
 q\ge \frac{(2\log n_i/12^{17172})^{1/4050}}
 {\Lambda_i^2 F_i\max(1,s_i,s_i s_{i+1})}.\tag{2}
\]
For large \(n_i\), (1a) gives the stronger bound \(q\gg J(n_i)/(\Lambda_i^2 F_i\max(1,s_i,s_i s_{i+1}))\). The bound uses the actual normalized tail height, which can be stronger than its LCM upper bound. For a finite terminal expansion this applies through the last triple with three positive tails. The constants are large, so this is chiefly an asymptotic test.

Suppose now there are infinitely many roots, and \(s_i\le B\) on a tail for fixed \(B\ge1\). This holds in particular if \(n_{i+1}\ge c n_i^2\) eventually for fixed \(c>0\), since then \(n_i^2 F_i\to1\) by comparison of the successive terms, and \(s_i=n_i^2F_{i+1}/F_i\le n_i^4 F_{i+1}\). In either formulation \(n_i\to\infty\) and \(n_i^2 F_i=(1-s_i/n_i^2)^{-1}\to1\).

In fact at sufficiently large indices even a single exceptional step is impossible. If \(s_i=u^2\) for a positive integer \(u\), then
\[
 (2u n_{i+1})^2-(2n_i^2-u^2)^2 = 4s_i s_{i+1}-s_i^2 .
\]
The right side is bounded by \(5B^2\) in absolute value. A nonzero difference between the squares on the left would have absolute value at least \(2n_i^2-u^2\), eventually larger. Equality of the squares forces \(s_{i+1}=s_i/4\) and \(u\) even. This gives an integer square as the next gap, so induction would force arbitrarily large powers of two to divide \(u\). Every exceptional step starts at an integer square, giving the contradiction. Hence for **every sufficiently large index**
\[
  \frac{q\Lambda_i^2}{n_i^2}\gg P_i\gg_B J(n_i).\tag{3}
\]
The first inequality uses \(F_i\le 2/n_i^2\) eventually. This excludes infinite bounded-gap rational orbits with normalized numerators below the indicated bound along any infinite subsequence.

## Geometric-mean growth obstruction with no parametrization

For **any convergent infinite sum of reciprocal squares with rational total** one has
\[
 \liminf_{i\to\infty}
 \left(\prod_{j<i}\frac{n_{j+1}}{n_j^2}\right)^{1/i}
 \le 2^{-1/24}.\tag{4}
\]
No monotonicity, greedy condition, or bounded-gap hypothesis is needed. In particular \(\liminf n_{i+1}/n_i^2\le 2^{-1/24}<1\).

For a proof assume the liminf exceeds the bound. Fix \(2^{-1/24}<\theta<1\) strictly below the liminf and put \(B_i=\sum_{j<i}\log n_j\). The product is exactly \(n_i/(n_0\prod_{j<i}n_j)\), so
\[
 \log n_i\ge B_i+i\log\theta,\qquad
 B_{i+1}\ge 2B_i+i\log\theta
\]
eventually. Since \(n_i\to\infty\) implies \(B_i/i\to\infty\), the quantity \(B_i+(i+1)\log\theta\) is eventually positive and at least doubles at each step. Hence \(\log n_i\gg 2^i\). Moreover \(\log(n_{i+1}/n_i)\ge B_i+(i+1)\log\theta\to\infty\), which gives \(n_i^2F_i\to1\) by a geometric tail bound. Now
\[
 A_i=\frac{q n_i^2 F_i}{n_0^2}
     \left(\prod_{j<i}\frac{n_{j+1}}{n_j^2}\right)^{-2}
 \ll \theta^{-2i}.
\]
Thus \(H_i\le\max_{0\le r\le 2}A_{i+r}\ll\theta^{-2i}\). Applying (1a) at the infinitely many nonexceptional indices would give \(2^i\ll i^9\theta^{-24i}\), impossible. This proves (4).

## Intermediate LCM bounds at greedy growth

Assume in this section \(n_{i+1}\gg n_i^{3/2}\) eventually. For any fixed integer \(k\ge2\), define
\[
  M_{i,k}=\frac{\Lambda_{i-k}\prod_{i-k\le j<i} n_j}{n_i}\qquad(i\ge k).
\]
Let \(\lambda_r\) be the unique real root above one of \(\lambda_r^r=\lambda_r^{r-1}+\cdots+1\) for \(r\ge2\), unique by dividing by \(\lambda_r^r\) and using strict monotonicity. A rational infinite total requires
\[
     \limsup_{i\to\infty} M_{i,k}^{1/i}
           \ge \lambda_{k+1}^{1/24}.\tag{5}
\]
To see this, for \(0\le r\le2\) each normalized coefficient from the triple satisfies
\[
 \frac{A_{i+r}}{\gcd(A_i,D_i)}
 =\operatorname{den}(F_i)\left(\prod_{j=i}^{i+r-1}n_j^2\right)F_{i+r}
 \le q M_{i+r,k}^2 n_{i+r}^2F_{i+r}.
\]
Indeed \(\Lambda_i\) divides \(\Lambda_{i+r-k}\prod_{j=i+r-k}^{i-1} n_j\) because \(k\ge r\). Also \(n_i^2F_i\to1\). If the limsup in (5) were smaller, choose \(1<T<\lambda_{k+1}^{1/24}\) above it. Then \(H_i\ll T^{2i}\) eventually. With \(a_i=\log n_i\) and \(p=k+1\), the inequality \(M_{i,k}\le T^i\) gives
\[
    a_i\ge\sum_{j=1}^p a_{i-j}-i\log T
\]
by using \(\Lambda_{i-k}\ge n_{i-k-1}\). Choose \(C>\log T/(p-1)\). Then \(b_i=a_i-C i\) eventually satisfies \(b_i\ge\sum_{j=1}^p b_{i-j}\), since the spare term is \(((p-1)C-\log T)i-Cp(p+1)/2\). Also \(b_i>0\) eventually by the assumed growth. Induction from a late block of \(p\) consecutive indices gives \(a_i\ge b_i\gg \lambda_p^i\). Equation (1a) gives \(\lambda_p^i\ll i^9 T^{24i}\) at the infinitely many nonexceptional indices, contradicting \(T^{24}<\lambda_p\).

The hypothesis in (5) is essential to this proof. Slow growth alone need not make \(a_i-Ci\) positive. The method leaves the typical \(3/2\)-growth regime with low overlap open, since there the coefficient heights may greatly exceed the lower bound from (1a).
