# Coupled recurrences close to the greedy growth threshold

This note proves the main inverse-construction results used in [the report](THEORY_REPORT.md). The variables in the proofs are independent formal variables even if the initial values happen to coincide. No assertion about generic initial values is needed.

## C1. A family of perturbed products

Fix \(d\ge2\), nonnegative integers \(a_0,\ldots,a_{d-1}\) with \(a_0 a_{d-1}>0\), and \(c\in\mathbb Z_{\ge0}\). Suppose
\[
 P(T)=T^d-\textstyle\sum_{j<d}a_j T^j
\]
is irreducible over \(\mathbb Q\). Let \(\lambda>1\) be its positive root. Start with arbitrary integers \(n_0,\ldots,n_{d-1}\ge2\) and put
\[
 n_{i+d}=c+\prod_{j<d} n_{i+j}^{a_j}.
 \tag{1}
\]
Then \(x=\sum_{i\ge0} n_i^{-2}\) is **transcendental with finite irrationality exponent**. In particular, for some \(\eta>0\), every rational \(p/q\) within \(2/n_k^2\) of \(x\) has \(q\ge n_k^\eta\) for all large \(k\). If \(\lambda>3/2\), some suffix of these roots is a strictly greedy expansion of its own tail. Deleting a finite prefix preserves the conclusions about irrationality and exponent.

Here and below a finite irrationality exponent means there are constants \(C,\mu>0\) such that \(|x-p/q|\ge C q^{-\mu}\) for all integers \(p,q\) with \(q>0\). Constants can depend on the full fixed recurrence and initial data. This statement does not give uniformity when parameters vary with the prefix length.

**Proof of growth.** Write \(G(X)=(X_1,\ldots,X_{d-1},X^a+c)\), with \(X^a=\prod X_j^{a_j}\), and let \(A\) have the shift rows and last row \(a\). The equation \(\sum a_j r^{j-d}=1\) has precisely one positive solution \(r=\lambda>1\). Every other root has smaller modulus by the triangle inequality, since equality would require the terms of degrees \(d\) and \(d-1\) to have the same phase. All roots are simple by irreducibility. The right eigenvector \(v=(1,\lambda,\ldots,\lambda^{d-1})\) has rationally independent entries. A positive left eigenvector is obtained by setting its last entry to 1 and solving successively from column 0, using \(a_0>0\). Hence \(\lambda^{-i}A^i\) converges to the projection onto \(v\) given by that left eigenvector. The log vector of the consecutive roots evolves by \(A\) plus a bounded nonnegative error in its last coordinate, at most \(\log(1+c)\). Summing the geometric convolution, first on a fixed finite prefix and then bounding its tail by \(O(\sum_{j\ge J}\lambda^{-j})\), gives
\[
  (\log n_i,\ldots,\log n_{i+d-1})=\lambda^i(w+o(1)),\qquad w=L v,\quad L>0.
 \tag{2}
\]
Thus for \(\lambda>3/2\), \(\sum_{j>i}n_j^{-2}\sim n_{i+1}^{-2}=o(n_i^{-3})\). This gives the strict greedy inequalities and increasing roots eventually. The resulting small tails lie inside the first admissible interval.

### The formal tail and its specializations

In the inverse variables \(U_j=X_j^{-1}\), define
\[
 \sigma U=(U_1,\ldots,U_{d-1},U^a/(1+cU^a)),\qquad
 f=\sum_{j\ge0} ((\sigma^j U)_0)^2,\qquad f-f\circ\sigma=U_0^2.
 \tag{3}
\]
Use the weight \(\omega(b)=w\cdot b\) for \(U^b\). Distinct integer exponent vectors have distinct weights. Substitution multiplies the lowest weight by \(\lambda\) and keeps its coefficient, since \(Aw=\lambda w\). This works for Laurent polynomials as well, expanding integral powers of \(1+cU^a\) formally. Thus (3) exists in \(\mathbb Q[[U]]\).

For clarity, use the norm \(\|h\|_R=\sum_b |h_b|e^{-R\omega(b)}\). For fixed \(1<\rho<\lambda\) and sufficiently large \(R\), each component of \(\sigma\) has norm at most \(e^{-R\rho w_j}\). For the last one, use \(e^{-R\lambda w_{d-1}}/(1-ce^{-R\lambda w_{d-1}})\). The bound persists for all larger \(R\), so \(\|h\circ\sigma\|_R\le\|h\|_{\rho R}\) for power series by absolute summation. Consequently \(f\) has finite norm and specializes at \(u_i=(1/n_i,\ldots,1/n_{i+d-1})\) to the actual tail \(x-S_i\), where \(S_i=\sum_{j<i}n_j^{-2}\), for every sufficiently large \(i\).

For any nonzero power series \(h\) of finite such norm, with least weight \(B\), we have
\[
 |h(u_i)|=\exp((-B+o(1))\lambda^i).
 \tag{4}
\]
Indeed there is a unique leading monomial and a gap to the next weight, since \(w\) has positive, rationally independent components. The other weights are at least \(B+\delta\) for some \(\delta>0\). Their total contribution is bounded by \(\|h\|_R\exp[-((1-o(1))\lambda^i-R)(B+\delta)]\), by (2).

### Why a rational telescope cannot exist

If \(f\) were algebraic over \(\mathbb Q(U)\), let its monic minimal polynomial be \(Z^h+p(U)Z^{h-1}+\cdots\). Substitution of \(\sigma U,Z-U_0^2\) gives a monic polynomial of the same degree vanishing at \(f\), so the two polynomials coincide. Substitution on the coefficient field is injective by the leading weight property. Comparing coefficients gives a rational function \(-p/h\) with the same difference as \(f\). In the original variables this requires
\[
 F-F\circ G=X_0^{-2},\qquad F=B/Q,\qquad \gcd(B,Q)=1.
 \tag{5}
\]
We now exclude (5) without any degree bound on \(F\).

Every common irreducible factor of \(B(G),Q(G)\) divides \(X_1\cdots X_{d-1}\). Indeed on inverting those variables, the substitution is finite and free over its image, adjoining \(X_0\) by a monic equation of degree \(a_0\). More elementarily, modulo any irreducible factor away from those coordinates the images \(G_j\) generate a field of transcendence degree \(d-1\), because \(X_0\) is algebraic over them. Two coprime polynomial relations on these \(d\) elements are impossible. To see this, take a maximal algebraically independent subset of the elements. It has size \(d-1\), and both relations must contain the minimal polynomial of the remaining element after clearing denominators, by Gauss's lemma.

The reduced denominator of \(F-X_0^{-2}\) differs from \(Q\) only by a power of \(X_0\). Comparing with \(F\circ G\) gives
\[
 Q(G)=b X^k Q(X),\qquad b\ne0,\quad k\in\mathbb Z^d.
 \tag{6}
\]
Let \(q_*X^\alpha\) be the unique term in \(Q\) of greatest weight, and put \(m=\alpha_{d-1}\). Leading terms in (6) give \(b=1\) and \(A^{\mathsf T}\alpha=k+\alpha\). With \(R(U)=Q(X)/(q_*X^\alpha)\), we obtain the identity
\[
 R(U)=(1+cU^a)^m R(\sigma U).
 \tag{7}
\]
Although at first a Laurent polynomial, \(R\) has constant term 1 and all other terms have strictly positive weight. Iterating (7) proves \(R\) is a polynomial in \(U\). In detail, each finite prefactor product is a power series in nonnegative exponents with lowest weight zero. The residual factor after \(k'\) iterations is 1 plus terms of weight at least \(\lambda^{k'}\) times the original least positive weight, as follows by substitution into the individual Laurent monomials. This proves the claim coefficient by coefficient. If \(c=0\) or \(m=0\), it already gives \(R=1\).

Suppose \(c\ne0\), \(m>0\). By construction \(\deg_{U_{d-1}}R\le m\). Also \(R=1\) when either the last or the first coordinate is zero. With last coordinate zero the shift preserves that zero and reaches the origin because \(a_{d-1}>0\). With first coordinate zero it produces a zero last coordinate because \(a_0>0\). Define
\[
 W(Z_0,\ldots,Z_{d-2})=R(Z_0,\ldots,Z_{d-2},1/c).
\]
In particular \(W\ne0\). Expand (7) in powers of \(U_0\), using the bound \(m\) in the last variable. The coefficient of \(U_0^{a_0m}\) on the left is
\[
 c^m \left(\prod_{j=1}^{d-1} U_j^{a_jm}\right)
 W(U_1,\ldots,U_{d-1}).
 \tag{8}
\]
The degree bound in \(U_{d-1}\) forces \(a_{d-1}=1\) and \(W\) independent of its last argument. Now set \(U_{d-1}=1/c\) in (8). This gives a nonzero coefficient of \(U_0^{a_0m}\) in \(W(U_0,\ldots,U_{d-2})\), so \(W\) is nonconstant. If \(t\le d-3\) is the largest index on which \(W\) depends, the right side still depends on \(U_{t+1}\), a contradiction. For \(d=2\), independence of the last argument already made \(W\) constant.

Thus \(R=1\) and \(Q\) is a monomial. For \(c=0\) evaluate (5) at the all-ones point. For \(c\ne0\), we have \(m=0\), so \(Q\) is supported on the first \(d-1\) coordinates. Set \(F_j=F\circ G^j\). For \(0\le j<d\), \(F_j-F_{j+1}=X_j^{-2}\). Inductively the reduced denominator of \(F_j\) is a monomial in variables with indices \(j,\ldots,d-2\). Indeed subtraction permits only these variables, while composition with \(G\) permits only indices \(j+1,\ldots,d-1\), so take the intersection. Thus \(F_{d-1}\) is polynomial, impossible since its difference from its composition has a pole. This proves transcendence of the *formal* tail.

### Passing to a number, with a fixed-height estimate

Let \(M>0\) be a constant to be chosen first. For large \(D\), take a nonzero polynomial \(H(U,Z)\) with integer coefficients of individual degrees at most \(D\), annihilating every coefficient of weight at most \(MD\) in \(H(U,f)\). There are \((D+1)^{d+1}\) unknowns and only \(O_M(D^d)\) rational linear equations. By formal transcendence the result is nonzero, of some finite least weight \(B>MD\). Therefore
\[
 |H(u_i,x-S_i)|=\exp((-B+o(1))\lambda^i).
 \tag{9}
\]

An integer clearing the denominators of all \(u_i\) and \(S_i\) is \(D_i=(\prod_{j<i}n_j^2)\prod_{j=i}^{i+d-1}n_j\), with \(\log D_i\le C_0\lambda^i\) by (2). If \(x\) were algebraic of degree \(s\), choose an integer \(b>0\) making \(bx\) integral over \(\mathbb Z\). Multiplication by \((bD_i)^{(d+1)D}\) makes the value in (9) integral over \(\mathbb Z\). All conjugates of the unscaled value are bounded independently of \(i\), since the other arguments are rational and bounded. Its nonzero norm gives the lower bound \(\gg_H(bD_i)^{-s(d+1)D}\), a contradiction for \(M>s(d+1)(C_0+1)\).

For a rational \(y=p/q\) with \(q\le\exp(\lambda^i)\), take \(M>(d+1)(C_0+1)\) and fix the resulting \(D,H,B\). If \(|x-y|\le\exp(-(B+1)\lambda^i)\), boundedness of the derivative in the final variable on a fixed compact set shows that (9) still holds with \(y\), including nonvanishing. Clearing denominators yields the contradictory lower bound \((q D_i)^{-(d+1)D}\). Taking the smallest sufficiently large \(i\) with \(\lambda^i\ge\log q\) gives the asserted power bound. Thus \(2/n_k^2\ge |x-y|\ge C q^{-\mu}\) implies the asserted height obstruction, for instance with \(\eta=1/\mu\) for large \(k\). ∎

## Exponents arbitrarily near 3/2

Take \(d=2^r+1\ge5\), and \(h\) the smallest positive integer congruent to 1 modulo 4 strictly exceeding \(\tfrac12(3/2)^{d-1}-3/2\). Set
\[
 P_d(T)=T^d-T^{d-1}-T-h,\qquad
 n_{i+d}=1+n_i^{h} n_{i+1}n_{i+d-1}.
\]
Then \(P_d(T)\equiv (T+1)^d\pmod2\) and \(P_d(1)=-1-h\equiv2\pmod4\), so \(P_d(T+1)\) is Eisenstein at 2. Its positive root is greater than \(3/2\), since \(P_d(3/2)<0\). It tends to \(3/2\), since the excess in \(h\) is at most 4 and \((T-1)T^{d-1}-T\) grows much faster for each fixed \(T>3/2\). This gives actual eventually greedy series with transcendental sums on the difficult side of the elementary product test. No uniform constant in the height obstruction as \(d\to\infty\) is claimed.

## C2. Laurent outputs and blocks on the Fibonacci map

A different obstruction allows many simultaneous outputs. Let \(G(X,Y)=(Y,XY)\) and take any positive real algebraic starting pair \(t_0\) for which \(t_i=G^i(t_0)\) escapes with
\[
 \log t_i=\varphi^i(w+o(1)),\quad w=L(1,\varphi),\quad L>0,
 \qquad \varphi=(1+\sqrt5)/2.
\]
This includes two integers at least 2. For finitely many nonzero Laurent polynomials \(N_j\) with real algebraic coefficients assume \(N_j(t_i)\ne0\) and \(|N_j(t_i)|\to\infty\). Then
\[
 x=\sum_{i\ge0}\sum_j N_j(t_i)^{-2}
\]
is transcendental of finite irrationality exponent, provided the list is nonempty. Integral values, monotonicity and greediness are unnecessary. With one positive integral output the ratios of successive logarithms tend to \(\varphi>3/2\), so the eventual greedy conclusion applies. Periodic output rules can be treated by replacing \(G\) by any positive iterate and listing its successive outputs as Laurent polynomials at the start of a block. The proof below works verbatim with the eigenvalues raised to that power.

**Proof.** In inverse variables \(U=(1/X,1/Y)\), write \(g=\sum_jN_j^{-2}\), expressing the outputs in these variables. The leading monomial of each \(N_j\) has strictly negative weight \(w\cdot b\) by escape and uniqueness, so its inverse square expands as a positive-weight monomial times a power series in finitely many Laurent monomials of strictly positive weight. Use the binomial expansion of \((1+z)^{-2}\). On exponents substitution acts by \(A^{\mathsf T}\), where
\[
 A=\begin{pmatrix}0&1\\1&1\end{pmatrix}.
\]
The initial monomials and all correction monomials, as well as all their forward transforms, lie in a common cone
\[
 \lVert b\rVert\le K\, w\cdot b.
\]
Indeed choose \(K\) for the finite initial list, then use the Euclidean operator norm \(\|A^j\|=\varphi^j\) and the equality for weights. The cone is closed under addition and has finitely many lattice points below any given weight. Hence \(f=\sum_{i\ge0} g\circ G^i\) is well-defined as a formal series with this support. Here \(G\) acts by the same formula in inverse coordinates. The norm used above is finite for all sufficiently large \(R\), since the sums of the absolute weighted correction terms tend to zero and each transformed initial term decays as \(e^{-c_0R\varphi^i}\) for a fixed \(c_0>0\). At all sufficiently late orbit points these expansions converge absolutely to the actual tails. The cone bound absorbs the \(o(1)\) errors in the log directions, just as in (4). It can be enlarged to contain the coordinate monomials. For formal field operations one can work in the fraction field of the ring of these series, allowing finite Laurent translates. Unique least terms make it a domain, and substitution is injective.

Formal algebraicity again yields a rational \(F\) with
\[
 F-F\circ G=\sum_j 1/N_j^2.
 \tag{10}
\]
There is a short real obstruction even if a denominator vanishes at the fixed point. Write \(v_+,v_-\) for real eigenvectors of \(A\) with eigenvalues \(\varphi,\psi=-1/\varphi\). Choose real \(a,b\) so \(F\) is regular at \(\exp(a v_+)\) and \(\exp(b v_-)\), using componentwise exponential. Both lines have irrational slope. A nonzero Laurent polynomial restricted in this way is a nonzero exponential polynomial by distinct frequencies. Now the real log-orbit segment
\[
 z_j=a\varphi^{j-k}v_+ + b\psi^{j+k} v_-,\qquad -k\le j\le k
\]
stays in a fixed compact region and has endpoints tending to those two regular points in exponential coordinates. For each \(k\), perturb the starting point as little as needed to avoid the poles and zeros of all denominators in (10) along the finite orbit, keeping the segment in a fixed enlarged compact set and the endpoints in those regular neighborhoods. This is possible because every iterate is an invertible real map on log space and finitely many nonzero polynomials have zero sets with empty interior. The Laurent polynomials \(N_j\) are uniformly bounded above in absolute value on that compact set. Therefore every right hand side is bounded below by a fixed positive constant. Summing (10) gives unbounded growth between bounded endpoint values, a contradiction.

For the arithmetic step, take a fixed number field containing the initial data and coefficients. The cone bound makes the number of coefficients through weight \(MD\) in the auxiliary argument \(O_M(D^2)\), while there are \((D+1)^3\) unknowns over that field. The denominator and conjugate bounds now cost \(\exp(O(\varphi^i))\) per orbit coordinate or partial sum. Here are details. Each coordinate or its reciprocal is a monomial in the two original coordinates with exponents \(O(\varphi^i)\). A fixed integer clears each starting coordinate, its inverse and the coefficients to algebraic integers. A power of this integer with exponent \(O(\varphi^i)\) clears any output, and all conjugates of the cleared outputs have size \(\le\exp(O(\varphi^i))\). For their reciprocals use the integer norm of a nonzero cleared output, since its norm divided by it is an algebraic integer. The norm is nonzero and bounded by the same type of estimate. This also bounds every conjugate of the reciprocal. The product of all needed clearing integers through index \(i\) still has this size by geometric summation. Thus the norm lower bound for the auxiliary value, if nonzero, is \(\exp(-C_1D\varphi^i-O_H(1))\) in a fixed field containing the hypothesized algebraic sum, with \(C_1\) independent of \(D,H\). The same holds for rational approximants of denominator \(\le\exp(\varphi^i)\) close to the sum. Choose \(M>C_1\) in each argument. Leading-term asymptotics and the derivative perturbation argument of C1 finish the proof. ∎

The fixed-height step here uses the classical auxiliary-polynomial idea of Mahler's method. A general reference for the multivariate setting is [Adamczewski and Faverjon, *Mahler’s method in several variables and finite automata*](https://annals.math.princeton.edu/2026/204-2/p01). The pole calculation for the nonlinear substitution in C1 and the compact real orbit obstruction in C2 are proved directly here. No claim of bibliographic priority is made.
