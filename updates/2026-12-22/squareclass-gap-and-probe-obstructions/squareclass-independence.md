# Squareclass independence from a polynomial square-gap argument

**Status: OPEN_PARTIAL.** Paper-level result; no Lean verification claimed; does not solve Erdős #282 (squares variant).

**I did not obtain an unconditional proof or disproof of the original problem.** I cannot certify a single admissible rational whose greedy expansion is infinite.

The strongest new obstruction I obtained is a squareclass-independence result for rapidly growing greedy trajectories. It requires no rational-function parametrization, fixed recurrence template, or nested-divisibility hypothesis.

## Squareclass independence from a polynomial square-gap argument

Write \(r_i\) for the positive incoming remainder and \(k_i\) for the chosen root, so that
\[
r_{i+1}=r_i-\frac1{k_i^2}.
\]
For a positive rational \(u\), denote its class in \(\mathbb Q^\times/\mathbb Q^{\times2}\) by \([u]\).

**Theorem.** Let \(h\ge1\) be fixed, and let \(1<\lambda<2\) satisfy
\[
(\lambda-1)^2\left(\frac{\lambda}{2}\right)^h
>1-\frac1{2^{h+1}-2}.
\]
If an infinite rational greedy trajectory satisfies
\[
k_{i+1}\ge k_i^\lambda
\qquad\text{eventually},
\]
then, for every sufficiently large \(i\), the \(h+1\) squareclasses
\[
[r_i],[r_{i+1}],\ldots,[r_{i+h}]
\]
are linearly independent over \(\mathbb F_2\).

In particular, for \(h=1\) the threshold is the real root
\[
\lambda_* =1.754877666\ldots,\qquad
\lambda_*(\lambda_*-1)^2=1.
\]
Above this growth threshold, even two consecutive remainders cannot eventually belong to the same squareclass. As the growth exponent approaches \(2\), the obstruction applies to arbitrarily large fixed windows.

### Proof

Define the positive rational defects
\[
d_i=k_i^2-\frac1{r_i}
    =k_i^2\frac{r_{i+1}}{r_i}.
\]
Their exact recurrence is
\[
k_{i+1}^2=\frac{k_i^4}{d_i}-k_i^2+d_{i+1}. \tag{1}
\]

Fix a window starting at \(i\), and abbreviate \(N_j=k_{i+j}\), \(D_j=d_{i+j}\). Write \(r_i=a/b\) in lowest terms.

**The useful normalization.** Define
\[
c_0=a,\qquad b_j=c_jD_j,\qquad c_{j+1}=c_jb_j.
\]
Although the defects are rational, all these \(c_j,b_j\) are positive integers. Indeed, the integers
\[
A_j=b\left(\prod_{\ell<j}N_\ell^2\right)r_{i+j}
\]
satisfy \(A_0=a\) and \(A_{j+1}=A_jD_j\). Inductively \(A_j\mid c_j\), proving the assertion.

Put
\[
T_j=c_jN_j^2,\qquad X=T_0,
\]
and construct monic integer polynomials
\[
P_0(Z)=Z,\qquad
P_{j+1}(Z)=P_j(Z)(P_j(Z)-b_j)+b_{j+1}.
\]
Equation (1) gives exactly
\[
P_j(X)=T_j.
\]
Adjoin the additional polynomial
\[
P_*(Z)=Z(Z-b_0).
\]

The evaluations encode the desired squareclasses:
\[
[P_*(X)]=[r_i],\qquad
[P_{j+1}(X)]=[D_j]. \tag{2}
\]
For the second identity, use
\[
T_{j+1}=(c_jN_{j+1})^2D_j.
\]

The crucial point is that \(P_*,P_1,\ldots,P_h\) are **pairwise coprime**. At a zero of \(P_j\), every subsequent \(P_\ell\) takes the nonzero value \(b_\ell\); the same holds at either zero of \(P_*\).

Furthermore,
\[
P_{j+1}
=\left(P_j-\frac{b_j}{2}\right)^2+
  b_{j+1}-\frac{b_j^2}{4}.
\]
A nonconstant polynomial square plus a nonzero constant cannot itself be a polynomial square, even over \(\mathbb C\). Therefore
\[
P_{j+1}\text{ is a polynomial square}
\quad\Longleftrightarrow\quad
D_{j+1}=D_j/4. \tag{3}
\]

**The square-gap estimate.** If \(F\) is a monic integer polynomial of degree \(2m\), is not a polynomial square, and all its complex roots have modulus at most \(3M\), where \(M\ge1\), then
\[
F(X)\text{ an integer square},\quad X\in\mathbb N
\quad\Longrightarrow\quad
X\ll_m M^{2m}. \tag{4}
\]
To see this, let \(B\) be the polynomial part of the Laurent expansion of \(\sqrt{F}\) at infinity. Its coefficient of \(Z^{m-j}\) is \(O_m(M^j)\), and its denominators are bounded solely in terms of \(m\), by recursively matching coefficients. Choose a common denominator \(q_m\).

Then
\[
R=q_m^2(F-B^2)
\]
is a nonzero integer polynomial of degree at most \(m-1\) and coefficient height \(O_m(M^{2m})\). For \(X\) sufficiently large compared with \(M^{2m}\), the integer \(R(X)\) is nonzero by the polynomial root bound, but satisfies
\[
|R(X)|<|q_m B(X)|.
\]
This is impossible if \(F(X)\) is a square, because \(R(X)\) would be a nonzero difference of two integer squares, one of whose square roots is \(q_mB(X)\). This proves (4).

Now set
\[
M=\max\left(1,\ \max_{0\le j\le h}b_j^{1/2^j}\right).
\]
All roots of our polynomials have modulus at most \(3M\): the recurrence shows inductively that
\[
|Z|>3M\quad\Longrightarrow\quad
|P_j(Z)|>3M^{2^j}.
\]

Consequently, if any proper subcollection of the classes in (2) has square product and includes a nonsquare polynomial, pairwise coprimality and (4) force
\[
X\ll_h M^{2^{h+1}-2}. \tag{5}
\]
Here the exponent is the largest possible degree of such a proper subproduct.

**Applying the growth hypothesis.** Write \(w_i=\log k_i\). The assumed growth gives
\[
\sum_{\ell<i}w_\ell\le\frac{w_i}{\lambda-1}+O(1).
\]
Greediness gives \(r_i\asymp k_i^{-2}\) eventually. Clearing the original denominator and all previous selected squares therefore yields
\[
X=ak_i^2\ll k_i^{2/(\lambda-1)}.
\]
Also,
\[
\frac{b_j}{T_j}
=\frac{r_{i+j+1}}{r_{i+j}}
\ll k_{i+j}^{-2(\lambda-1)}.
\]
Since \(T_{j+1}\le2T_j^2\) eventually, we obtain
\[
b_j^{1/2^j}
\ll_h X\,k_i^{-2(\lambda-1)(\lambda/2)^j}.
\]
Hence
\[
M\ll_h X^{1-\beta},
\qquad
\beta=(\lambda-1)^2(\lambda/2)^h.
\]
The stipulated inequality for \(\lambda\) makes (5) impossible for sufficiently large \(X\).

It remains to eliminate the polynomial-square exception (3). If a sufficiently late defect \(d_i\) is a rational square, (5) applied to its singleton forces \(d_{i+1}=d_i/4\). The next defect is again a square, so the halving must continue forever.

But writing \(d_i=s_i^2\) gives
\[
k_{i+1}=\frac{k_i^2}{s_i}-\frac{s_i}{2}.
\]
Thus \(s_i\) is a rational root of the monic integer polynomial
\[
s_i^2+2k_{i+1}s_i-2k_i^2=0,
\]
and is therefore a positive even integer. Endless halving is impossible.

Finally, no sufficiently late \(r_i\) can itself be a rational square. Otherwise, writing \(r_i=(u/v)^2\) in lowest terms, positivity of the next remainder gives
\[
\frac{r_{i+1}}{r_i}
=1-\left(\frac{v}{uk_i}\right)^2
\ge\frac1{uk_i}
\gg k_i^{-1/(\lambda-1)}.
\]
This contradicts the upper bound \(O(k_i^{-2(\lambda-1)})\), since the hypothesis implies \(2(\lambda-1)^2>1\).

This also excludes the only subproduct not covered by (5), namely the full product, whose squareclass is \([r_{i+h}]\). Thus the classes in (2) are independent. Because
\[
[D_j]=[r_{i+j}][r_{i+j+1}],
\]
an invertible triangular change of basis gives the claimed independence of the remainder classes. \(\square\)

---

This obstruction goes beyond a fixed rational telescope or a nested Pell construction: it constrains the actual arithmetic trajectory without assuming either structure. **It does not settle Erdős #282.** In particular, the ordinary greedy spacing exponent \(3/2\) remains below the range of this argument, and I have not proved that any admissible rational avoids every possible terminal hit.
