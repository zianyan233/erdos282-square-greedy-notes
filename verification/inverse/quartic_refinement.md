# Refinement by the discriminant of a quartic field

This supplement strengthens the estimates in [cubic.md](cubic.md). Its arithmetic input goes beyond using an elliptic height bound as a black box. The argument is a paper proof with external dependencies. The supplied integer tests check the change to the elliptic model, and do not certify the external theorems or the asymptotic conclusions.

## A twist-sensitive elliptic estimate

Let \(x,y,A,B\in\mathbb Z\) satisfy
\[
 y^2=x^3+Ax+B,\qquad \Delta=-4A^3-27B^2\ne0.
\]
Put \(T=\max(2,|A|,|B|)\). For any positive squarefree \(d\) with \(d^6\mid\Delta\),
\[
 \boxed{\displaystyle
 \log\max(2,|x|,|y|)\ll \frac{|\Delta|}{d^4}\log^7(2T).}\tag{Q}
\]
The implicit constant is absolute. The discriminant here is that of the short cubic polynomial. The distinction between a quartic form's discriminant and that of its root field is important.

Use the reduction of [Hajdu and Herendi, Lemma 1, p. 3](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=3). It supplies a binary integral quartic \(F\) of height at most \(E_1\ll T^{O(1)}\) and discriminant \(D_F=4^6\Delta\). A bound \(E_2\ge1\) for \(\max(|p|,|q|)\) on the solutions of \(F(p,q)=\pm1\) yields \(\max(|x|,|y|)\le70 E_1^4 E_2^{10}\). We may enlarge \(E_1\) to at least three. The empty solution set is harmless.

If \(F\) is reducible, the needed bound is \(E_2\le T^{O(1)}\). Here are details to make the uniformity clear. Given one representation of a unit, the form is primitive, so write \(F=UV\) with integral forms of positive degrees \(r,s\) summing to four. These factors have coefficients bounded by \(E_1^{O(1)}\), since each nonvertical linear factor over \(\mathbb C\) comes from a root of \(F(Z,1)\) of absolute value at most \(1+E_1\), and the leading coefficients of \(U(Z,1),V(Z,1)\) divide the leading coefficient of \(F(Z,1)\). A factor of the second variable causes no difficulty after rehomogenization. The forms \(U,V\) have no common projective zero by \(D_F\ne0\). The four-dimensional linear map \((L,M)\mapsto LU+MV\) from pairs of homogeneous forms of degrees \(s-1,r-1\) to cubics is invertible, since coprimality excludes a kernel. Its adjugate gives an expression for each of the two pure cubes times a nonzero integer in terms of \(U,V\), with coefficient heights bounded by \(E_1^{O(1)}\). At a solution both factors have absolute value one. With \(R=\max(|p|,|q|)\ge1\), the two identities give \(R^3\le E_1^{O(1)} R^2\) as required.

Suppose now that \(F\) is irreducible and represents \(\pm1\). Let \(K=\mathbb Q(\alpha)\) for a root of \(F(Z,1)\). We will use its degree four to prove
\[
                 |D_K|\ll |\Delta|/d^4.\tag{6}
\]
Indeed, use a primitive pair representing \(\pm1\) as the first column of an integral unimodular matrix. Changing variables by this matrix and possibly changing sign makes the form monic in the first variable. The roots change by a fractional linear transformation over \(\mathbb Q\), so the field stays the same. Its discriminant as a binary form is unchanged, by the product formula using pairwise determinants of the linear factors. For a monic form this is also the discriminant of the monic univariate polynomial. Hence \(|D_F|/|D_K|\) is the square of an integer by the change of basis between the power basis and an integral basis. **Only this discriminant calculation uses the change of variables.** The new height can be arbitrarily large, so below we apply the Thue bound to the original small form.

For any prime \(p\ge5\), all ramification indices over \(p\) are at most four, hence prime to \(p\). The [tame different formula, Conrad, Theorem 4.13 and Corollary 4.16](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf) gives
\[
 v_p(D_K)=\sum_{\mathfrak p\mid p} f_{\mathfrak p}(e_{\mathfrak p}-1)
          =4-\sum_{\mathfrak p\mid p} f_{\mathfrak p}\le3.
\]
For \(p\ge5\) dividing \(d\), one has \(v_p(D_F)\ge6\). Thus \(v_p(D_F)-v_p(D_K)\) is even and at least three, hence at least four. Since \(d\) is squarefree, omitting the primes 2 and 3 loses at most a factor \(6^4\), proving (6).

Write \(R_K\) for the regulator. By [Bugeaud and Győry, Theorem 3, (3.2) and (6.27)](https://matwbn.icm.edu.pl/ksiazki/aa/aa74/aa7437.pdf), applied with degree four, right hand side \(\pm1\), and the original form of height at most \(E_1\), one may take
\[
 \log E_2\ll R_K\max(1,\log R_K)\big(R_K+\log(3E_1)\big),\qquad
 R_K\ll |D_K|^{1/2}\log^3(2|D_K|).
\]
The second inequality uses the class number lower bound one. As \(|D_K|\le |D_F|\ll T^3\), together these estimates yield \(\log E_2\ll |D_K|\log^7(2T)\). Now use (6) and the reduction above. This proves (Q), including the reducible case since \(|\Delta|/d^4\ge1\).

## Consequences for the inverse problem

For the normalized cubic in [cubic.md](cubic.md), take \(d=\delta\), the squarefree part of \(b\). The displayed short model in that note has \(T\ll H_i^6\). At every nonexceptional index,
\[
 \log n_i\ll a^2c^2\delta^2|b^2-4ac|\log^7(2H_i)
       \ll H_i^8\log^7(2H_i).
\]
Thus (3) there holds with \(J(n)=(\log n)^{1/8}/(\log\log n)^{7/8}\) for all sufficiently large indices. For (4) assume the liminf exceeds \(2^{-1/16}\) and choose \(\theta\) strictly between this bound and both the liminf and one. The same proof produces \(2^i\ll i^7\theta^{-16i}\) at infinitely many indices, a contradiction. In (5) choosing \(T\) below \(\lambda_{k+1}^{1/16}\) would similarly give \(\lambda_{k+1}^i\ll i^7 T^{16i}\). In particular, without any parametrization or greedy assumption,
\[
 \sum_{i\ge0}n_i^{-2}\in\mathbb Q
 \quad\Longrightarrow\quad
 \liminf_{i\to\infty}\left(\prod_{j<i}\frac{n_{j+1}}{n_j^2}\right)^{1/i}
 \le 2^{-1/16}.
\]

A more general application concerns triples of coefficients \(a,b,c\in\mathbb Z\) with \(ac(b^2-4ac)\ne0\) and an equation
\[
 d w^2 Y^2=aX^3+bX^2+cX,\qquad X,Y,w\in\mathbb Z,\quad d>0\text{ squarefree},\quad w\ne0.
\]
The same change of variables gives \(U=adX\), \(V=ad^2wY\), \(x=9U+3bd\), \(y=27V\), and \(\Delta=3^{12}a^2 c^2d^6(b^2-4ac)\). If \(H=\max(2,|a|,|b|,|c|)\), (Q) therefore gives
\[
 \log\max(2,|X|,|Y|)\ll a^2c^2 d^2|b^2-4ac|\log^7(2dH).
\]
Use \(|Y|\le |y|\) and \(|X|\le |x|+3|b|\) to pass back to the original coordinates. In particular, along a subsequence with \(H=\exp(o(i))\) and \(\log|X|\gg2^i\), this implies \(\log d\ge (\tfrac12\log2-o(1))i\). To check the logarithmic factor one need only consider indices with \(\log d\le i\), where its logarithm is \(O(\log i)\).

The estimate uses the arithmetic of the quartic field and the cited Thue bound. No assertion of literature priority is made. It does not provide a terminal-root upper bound or an infinite rational greedy orbit.
