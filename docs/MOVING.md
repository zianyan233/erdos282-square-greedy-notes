# Variable errors in delayed products

This is a uniform fixed-height obstruction. It applies to a block inside a finite or infinite orbit. It neither assumes a formula for the remainders nor a repeated choice of the perturbation. See [the five-root certificate](PADE.md) for a short effective result with constant perturbation, and [the autonomous proof](COUPLED.md) for the companion matrix notation.

## Theorem M

Fix \(d\ge2\), nonnegative integers \(a_0,\ldots,a_{d-1}\) with \(a_0a_{d-1}>0\), and \(C>0\). Require \(T^d-\sum_{j<d}a_jT^j\) irreducible over \(\mathbb Q\), with positive root \(\lambda>1\).

There are \(l\ge1\), \(\delta>0\) and \(N_*\) such that the following holds. Consider a block of \(l+d\) positive integer roots \(n_j\) starting at \(n_0\ge N_*\), with rational incoming remainder \(r_0\) of reduced denominator at most \(n_0^C\). Require
\[
 r_j=r_0-\sum_{t<j}n_t^{-2},\qquad
 1/n_j^2\le r_j\le 2/n_j^2,\qquad
 n_{j+1}\ge n_j^{3/2}/2
\]
wherever the indicated roots occur in the block. Then
\[
 \boxed{\quad
 \left|n_{j+d}-\prod_{t<d} n_{j+t}^{a_t}\right|> n_j^\delta
 \quad\text{for some }0\le j<l.\quad}                         \tag{M}
\]
The constants in this proof are existential. All sufficiently late blocks of any single rational greedy orbit satisfy the entry and growth conditions, for example with \(C=5\). Indeed \(\operatorname{den}(r_j)\mid q\operatorname{lcm}(n_t:t<j)^2\) for the fixed input denominator \(q\), and the product of preceding roots is at most \(n_j^{2+o(1)}\) by reverse growth. For varying inputs in a fixed compact subwindow this is uniform with \(C=5\) when \(q\le n_j^{1/2}\). Thus a putative counterexample has uniformly bounded runs of these near identities. For \(d=2,a_0=a_1=1\), this includes errors that change sign, change size and depend on all the earlier roots.

## Proof

### 1. Centers of hypothetical blocks

Suppose otherwise. Take blocks indexed by \(k\to\infty\) with \(2k+d\) roots, starting roots tending to infinity, and every error \(e_s=n_{s+d}-\prod_{j<d}n_{s+j}^{a_j}\) satisfying \(|e_s|\le n_s^{1/k}\) for \(0\le s<2k\). Indices within each block start at zero. Let \(v=(1,\lambda,\ldots,\lambda^{d-1})\), and use the companion matrix \(A\) from C1. For the log vectors of the consecutive roots the step is \(A\) plus a uniformly bounded error, since the product is at least \(n_s\). In fact the error is \(o(1)\) uniformly for large \(k\).

The spectral projection in C1 is strictly positive. On nonnegative vectors \(z\) the projection is \(L(z)v\) with \(L(z)\gg\|z\|\). At the center and for every fixed \(i\ge0\), this gives
\[
 (\log n_{k+i},\ldots,\log n_{k+i+d-1})=
 (v+o(1))\log n_{k+i},\qquad
 \log n_{k+i}\sim\lambda^{k+i} L(z_0),
 \tag{1}
\]
where \(z_0\) is the starting vector in that block. Indeed the accumulated error divided by \(\lambda^{k+i}\) is bounded by a geometric sum, hence negligible compared to \(L(z_0)\). Put \(X_i=n_{k+i}\). Throughout this proof these sizes vary with \(k\). Each fixed list of errors \(e_{k+i+j}\) has absolute values bounded by \(X_i^{o(1)}\).

The denominators at the center satisfy
\[
 \operatorname{den}(r_{k+i})\le n_0^C \prod_{t<k+i}n_t^2\le X_i^{4+o(1)}.
 \tag{2}
\]
Indeed \(\log n_t\le (2/3)^{k+i-t}\log X_i+\log 4\) by the assumed growth, and \(k+\log n_0=o(\log X_i)\). There is no assumption that the initial rational numbers across the blocks coincide.

### 2. A coefficient field and uniform algebraic degree

Choose a subsequence on which every polynomial over \(\mathbb Q\) in finitely many variables \(c_0,c_1,\ldots\), evaluated at \(c_j=e_{k+j}\), is either eventually zero or eventually nonzero. The polynomials are countable. Repeatedly pass to an infinite subsequence deciding one polynomial, then take a diagonal subsequence. Arbitrary values at unavailable indices do not affect any eventual decision. The eventually zero polynomials form a prime ideal by this property. Use the fraction field \(K\) of the quotient, writing \(c_j\) also for the resulting elements. A fixed nonzero element of \(K\) evaluates at any fixed center offset \(i\) to a nonzero rational with numerator and denominator at most \(X_i^{o(1)}\) in absolute value, by integrality and (1). Only finitely many such elements at a time will be specialized. Identities between them specialize eventually.

In inverse variables \(U=(U_0,\ldots,U_{d-1})\), put
\[
 \sigma_i U=(U_1,\ldots,U_{d-1},U^a/(1+c_i U^a)),\qquad
 f_i(U)=U_0^2+f_{i+1}(\sigma_i U).
 \tag{3}
\]
Here \(f_i\in K[[U]]\) is defined by summing the successive squared first coordinates starting from \(U\). Give exponents weight \(v\cdot b\). Each substitution multiplies the least weight by \(\lambda\), preserving the leading coefficient. The entries of \(v\) are rationally independent and positive. Thus these infinite sums are formal power series, with only finitely many monomials below each fixed weight. No analytic convergence of a series over \(K\) is needed.

**Claim.** All \(f_i\) satisfy nonzero polynomial equations over \(K\) in \((U,Z)\) of individual degrees bounded by the same \(D\).

Fix \(M>4+\sum v_j\). For a sufficiently large fixed \(D\), at any \(i\) one can choose \(0\ne H\in K[U,Z]\) of individual degrees at most \(D\) killing every coefficient of weight \(\le MD\) in \(H(U,f_i)\), since the number of equations is \(O_M(D^d)\) versus \((D+1)^{d+1}\) unknowns. Suppose that series is nonzero, of least weight \(B>MD\). Choose a fixed \(J\) with \(2\lambda^J>B\). Replacing \(f_i\) by its first \(J\) summands leaves this leading term unchanged. The replacement is rational in \(U\) with denominator of constant coefficient 1. Evaluate at
\[
 u_i=(1/n_{k+i},\ldots,1/n_{k+i+d-1}).
\]
For this fixed rational expression the denominator tends to 1, and the leading term of its numerator dominates all others by (1) and the subpower upper and lower bounds on each nonzero coefficient. Its absolute value is \(X_i^{-B+o(1)}\). Passing from the finite sum to \(r_{k+i}\) changes the argument by \(r_{k+i+J}\le2X_i^{-2\lambda^J+o(1)}\). The polynomial has derivative at most \(X_i^{o(1)}\) on these bounded arguments. Hence
\[
 0<|H(u_i,r_{k+i})|=X_i^{-B+o(1)}.
\]
But its denominator is at most \(X_i^{(4+\sum v_j)D+o(1)}\) by (1), (2) and a common denominator for the fixed coefficients. This contradiction proves the claim.

### 3. From equations to a bounded family of rational functions

Let \(P_i(U,Z)\) be the monic minimal polynomial over \(K(U)\), of \(Z\)-degree \(h_i\). Its coefficients have bounded rational-function degrees, since clearing denominators in the minimal polynomial to its primitive form gives a factor of \(H\) in \(K[U,Z]\) by Gauss's lemma. Individual degrees cannot increase on passing to a factor. Now \(P_{i+1}(\sigma_i U,Z-U_0^2)\) annihilates \(f_i\), and substitution is injective by weights. Thus \(h_i\le h_{i+1}\le D\), so these degrees stabilize at \(h\) and the monic polynomials then agree. Write \(p_i\) for the second-leading coefficient and \(B_i=-p_i/h\). Comparison gives
\[
 B_i=U_0^2+B_{i+1}\circ\sigma_i.
\]
In fact \(f_i\) itself is rational on this tail. If \(f_i-B_i\) is nonzero, its least weight is defined by writing it over a polynomial denominator. These weights satisfy \(w_i=\lambda w_{i+1}\) and hence tend to zero. The possible weights in a bounded interval form a finite set, since the denominators have bounded degrees and the numerator exponents are nonnegative. Thus the weight is zero, and its leading coefficient, a ratio in \(K\), is common along the tail. Subtract that constant. Equal weights of the leading monomials mean equal exponents, so the new difference is zero or has strictly positive weight. The same argument rules out the latter. If any difference vanishes, it propagates forward by injectivity. Thus the \(f_i\) are rational with uniformly bounded degrees.

### 4. The denominator obstruction with moving coefficients

Return to direct variables and put \(F_i(X)=f_i(1/X)\), \(G_i=(X_1,\ldots,X_{d-1},X^a+c_i)\). Then \(F_i-F_{i+1}\circ G_i=X_0^{-2}\). Write \(Q_i\) for the reduced polynomial denominator of \(F_i\). As in [C1, equation (6)](COUPLED.md), away from the coordinates \(X_1,\ldots,X_{d-1}\) no new common factor appears under substitution into the numerator and denominator of \(F_{i+1}\). This argument uses only the monic equation for \(X_0\), and holds over \(K\). Thus \(Q_{i+1}(G_i)\) differs from \(Q_i\) by a constant times a Laurent monomial.

Normalize each \(Q_i\) by dividing by its unique greatest-weight term and replacing \(X_j\) by \(1/U_j\). Call the result \(R_i\) and let \(m_i\) be the exponent of \(X_{d-1}\) in the term removed. Leading terms give
\[
 R_i=(1+c_i U^a)^{m_{i+1}}R_{i+1}(\sigma_i U).
 \tag{4}
\]
Every \(R_i\) is 1 plus terms of positive weight, uniformly bounded away from zero weight because the Laurent exponents are bounded. Iteration of (4) shows \(R_i\) is an ordinary polynomial, exactly as in C1. After arbitrarily many shifts the residual positive weights tend to infinity, while each finite prefactor product uses only nonnegative exponents. Also \(R_i=1\) when the first or last variable is zero, by shifting zeros to reach the origin. Put \(b_i=\deg_{U_{d-1}}R_i\le m_i\).

If \(c_i\ne0\), the coefficient of \(U_0^{a_0 m_{i+1}}\) in (4) is
\[
 c_i^{m_{i+1}}\Big(\prod_{j>0} U_j^{a_j m_{i+1}}\Big)
 R_{i+1}(U_1,\ldots,U_{d-1},1/c_i).
\]
It is nonzero by the first-coordinate-zero property. Hence \(b_i\ge a_{d-1} m_{i+1}\). If \(c_i=0\), take the coefficient of \(U_0^{a_0 b_{i+1}}\) instead. It is the shifted leading coefficient in the last variable of \(R_{i+1}\), times \(\prod_{j>0} U_j^{a_j b_{i+1}}\), so \(b_i\ge a_{d-1}b_{i+1}\). Thus the \(b_i\) stabilize at some \(b\).

Suppose \(b>0\), so \(a_{d-1}=1\). Whenever \(c_i\ne0\) we now have \(m_{i+1}=b\). Define \(T_i(Z_0,\ldots,Z_{d-2})\) by applying the following operation to \(R_{i+1}(Z_0,\ldots,Z_{d-2},V)\). If \(c_i\ne0\), multiply its value at \(V=1/c_i\) by \(c_i^b\). Otherwise take its coefficient of \(V^b\). The preceding formulas read
\[
 [U_0^{a_0 b}]R_i=\Big(\prod_{j>0}U_j^{a_j b}\Big) T_i(U_1,\ldots,U_{d-1}).
\]
Each \(T_i\) is nonzero and independent of its last argument, because the displayed expression has degree at most \(b\) in \(U_{d-1}\). Applying the operation defining \(T_{i-1}\) to this equality gives
\[
 [Z_0^{a_0 b}]T_{i-1}=\Big(\prod_{j=1}^{d-2}Z_j^{a_j b}\Big)T_i(Z_1,\ldots,Z_{d-2},0).
\]
The right side is nonzero. Every sufficiently late \(T_i\) therefore depends on \(Z_0\). Dependence on \(Z_j\) for \(j<d-2\) propagates to dependence of the preceding polynomial on \(Z_{j+1}\), since multiplication by a monomial cannot lower the degree. Starting sufficiently far along this forces dependence on the forbidden last argument. For \(d=2\) dependence on \(Z_0\) alone is contradictory.

Thus \(b=0\). Setting the last coordinate to zero shows \(R_i=1\). The \(Q_i\) are monomials, so \(f_i\) are Laurent polynomials, and therefore ordinary polynomials because they are formal power series. But \(f_{i+1}\) genuinely depends on its last variable. It contains its square from the first \(d\) summands, and all later terms have higher weight. For \(c_i\ne0\) substitution would give a pole on \(1+c_i U^a=0\), since the coefficient of the highest power of the last argument is a nonzero polynomial in \(U_1,\ldots,U_{d-1}\) after the shift. It cannot cancel a denominator involving \(U_0\), as is also seen over \(K(U_1,\ldots,U_{d-1})\). Hence eventually every \(c_i=0\). Then the formal tail consists of infinitely many distinct monomials of weights \(2\lambda^j\), impossible for a polynomial. This contradiction proves (M). ∎
