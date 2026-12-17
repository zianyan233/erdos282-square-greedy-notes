# Inverse construction probe

## A one-parameter irrationality criterion

An escape orbit with integral roots supplied by a single rational dynamical system cannot witness a rational infinite expansion. This conclusion needs no formula for the tails.

**Theorem.** Let \(t_i\in\mathbf P^1(\mathbb Q)\), \(t_{i+1}=G(t_i)\), \(n_i=N(t_i)\in\mathbb Z_{>0}\), where \(G,N\in\mathbb Q(t)\). Suppose \(n_i\longrightarrow\infty\) and \(n_{i+1}\gg n_i^{1+\epsilon}\) for some fixed \(\epsilon>0\). Then
\[
  x=\sum_{i\ge 0}n_i^{-2}\notin\mathbb Q.
\]
The same holds for an eventually parametrized sequence. If the poles of \(N\) are rational, the sum is transcendental. In particular this covers any polynomial output on polynomial iterations, irrespective of degrees. The general proof only needs irrationality for the target.

The argument combines a standard Mahler auxiliary-polynomial idea (compare [W. Miller, Transcendence measures by a method of Mahler](https://www.cambridge.org/core/journals/journal-of-the-australian-mathematical-society/article/transcendence-measures-by-a-method-of-mahler/19753F728388B12BDB00A0BC0B89A2DC)) with an integrality observation and an obstruction specific to reciprocal squares. All estimates needed here are proved below. No literature-priority claim is intended.

### Poles and the parameter height

Write \(N=[A:B]\) using coprime homogeneous integral binary forms of common degree \(m>0\), and represent \(t_i=[a_i:b_i]\) by coprime integers. Put \(h_i=\max(|a_i|,|b_i|)\). Then
\[
  1\le |B(a_i,b_i)|\ll1,\qquad n_i\asymp h_i^m.
\]
Indeed, dehomogenizing at either coordinate, applying polynomial Bézout and rehomogenizing shows that \(\gcd(A(a_i,b_i),B(a_i,b_i))\) divides both \(C a_i^v\) and \(C b_i^v\) for fixed \(C\ne0,v\). Hence it divides \(C\). Integrality of \(N(t_i)\) gives the first estimate. For the second, the maximum norm of the pair of forms on the real unit max-norm sphere is bounded above and bounded away from zero by compactness and lack of common zeros. In particular \(h_i\to\infty\).

Select a real accumulation point \(\alpha\) in the projective line. Every nonconstant irreducible homogeneous factor of \(B\) over \(\mathbb Q\), scaled to have primitive integral coefficients, takes nonzero bounded integral values on the sequence. Dividing by \(h_i\) to its degree along the subsequence shows that **every such factor vanishes at \(\alpha\)**. Thus \(B\) is, up to a scalar, a power of a single irreducible form. The poles of \(N\) are the conjugates of \(\alpha\) and have a common order \(e\). Make a rational projective change of coordinates if needed so they are finite. Since \(G(\alpha)\) is another accumulation point, it is one of those conjugates. Galois equivariance and transitivity show that \(G\) permutes the poles. Its local degree \(r\) there is common to all of them. Along the subsequence approaching \(\alpha\), \(n_{i+1}\asymp n_i^r\) by taking local orders. Thus \(d=\deg G\ge r\ge 2\). In fact \(r=d\) by the same homogeneous height estimate for \(G\), though that equality is unnecessary below.

### An auxiliary polynomial forces a rational telescoper

Let \(\ell\) be the period of \(\alpha\), \(T=G^{\circ\ell}\), \(g=1/N^2\), and \(R=\sum_{j=0}^{\ell-1}g\circ G^{\circ j}\). Near \(\alpha\),
\[
   f(t)=\sum_{j\ge0}R(T^{\circ j}(t)),\qquad f-f\circ T=R
\]
is analytic with Taylor coefficients in \(K=\mathbb Q(\alpha)\). In a small disk all terms are holomorphic, \(|T(t)-\alpha|\le |t-\alpha|/2\), and \(R(\alpha)=0\). This gives locally uniform convergence. Only finitely many terms contribute to any fixed Taylor coefficient by local degree at least two. Along the subsequence, for all sufficiently large \(i\), one has \(f(t_i)=x-\sum_{j<i}n_j^{-2}\).

Suppose \(x\) is rational. For fixed \(D\), choose \(0\ne W\in\mathbb Z[t,Y]\) of individual degrees at most \(D\) such that the first
\[
 L=\left\lfloor\frac{(D+1)^2-1}{[K:\mathbb Q]}\right\rfloor
\]
Taylor coefficients of \(W(t,f(t))\) vanish. These are at most \(L[K:\mathbb Q]\) rational linear conditions on \((D+1)^2\) unknowns. If \(f\) is transcendental over \(\mathbb Q(t)\), this analytic function is nonzero and hence its value at \(t_i\) is nonzero along the sufficiently late subsequence. Its absolute value is
\[
  O_W(|t_i-\alpha|^L)= O_W(n_i^{-L/e}).
\]
However if \(q\) is the fixed denominator of \(x\), then \(q\prod_{j<i}n_j^2\le n_i^{C_1}\) eventually with a fixed constant \(C_1\). Indeed the logarithms increase by at least a factor \(1+\epsilon/2\) eventually, so their backwards sum is bounded by a geometric series times the current logarithm. This integer clears the denominator of \(f(t_i)\). As \(|b_i|\le h_i\ll n_i^{1/m}\), a nonzero rational value \(W(t_i,f(t_i))\) has absolute value at least \(n_i^{-C_2D}\) eventually for some fixed \(C_2\). Taking \(D\) sufficiently large contradicts the upper bound. This is where the fixed height of the total enters.

Thus \(f\) is algebraic. Let \(P(t,Y)=Y^s+p(t)Y^{s-1}+\cdots\) be its monic minimal polynomial over \(\mathbb Q(t)\). The monic polynomial \(P(T(t),Y-R(t))\) has the same degree and also annihilates \(f\), so it equals \(P\). Comparing second-leading coefficients gives \(B_0-B_0\circ T=R\), where \(B_0=-p/s\). Set
\[
  F=\frac1\ell\sum_{j=0}^{\ell-1}\left(B_0\circ G^{\circ j}+\sum_{u=0}^{j-1}g\circ G^{\circ u}\right).
\]
Shifting the index and using the equation for \(B_0\) gives \(F-F\circ G=g\). All late \(t_i\) avoid the finitely many poles of \(F\). The difference between \(F(t_i)\) and the actual tail is a fixed rational constant for these \(i\), which can be subtracted from \(F\). We now have a rational function in \(\mathbb Q(t)\) giving the actual tails.

For the transcendence variant suppose \(x\) is algebraic of degree \(s'\) and take \(q\) such that \(qx\) is an algebraic integer. The same denominator to the power \(D\), including \(|b_i|^D\), makes the auxiliary value integral over \(\mathbb Z\). Its unscaled conjugates are bounded by constants depending on \(W,x\) since \(t_i\) stays bounded on the subsequence and the real partial sums converge. The nonzero integer norm gives a lower bound \(\gg_{W,x} n_i^{-s'C_2D}\), still sufficient. The constant to subtract from \(F\) is its limit \(F(\alpha)\) along the subsequence, which is rational when \(\alpha\) is rational. We make no transcendence assertion here if the poles are irrational.

### The decisive reciprocal-square obstruction

As the actual tail is \((1+o(1))/n_i^2\), the rational function \(F\) has a zero of order exactly \(2e\) at \(\alpha\), hence also at every conjugate. In projective degree this gives
\[
  2m\le \deg F,\qquad
  d\deg F=\deg(F-g)\le\deg F+2m.
\]
The first bound counts zeros. The second follows by adding pole degrees and by multiplicativity of degrees on composition. Hence \(d=r=2\) and \(\deg F=2m\). The only poles of \(H=1/F\) are exactly the poles of \(N\), each of order \(2e\). The equation
\[
  N^2-H=\frac{N^2H}{H\circ G}
\]
shows that the left side is bounded at each such point, since the right numerator and denominator both have pole order \(4e\). Thus \(N^2-H=C\ne0\) is constant and
\[
   (N\circ G)^2=(N^4-CN^2+C^2)/C.
\]
The quartic \(z^4-Cz^2+C^2\) has four distinct roots. Above each of these four values, every local degree of \(N\) must be even since the right side is a square. Over each value the sum of local degrees minus one at each preimage is at least \(m/2\), hence at least \(2m\) in total. This exceeds the bound \(2m-2\). For an elementary proof of that bound, write \(N=U/V\) with degrees at most \(m\) after moving infinity away from these finitely many preimages. All preimages in question are finite and are not poles. A local degree \(a\) contributes a zero of order \(a-1\) to \(U'V-UV'\), a nonzero polynomial of degree at most \(2m-2\). This contradiction proves the theorem.

For polynomial \(N,G\) and a postulated rational-function tail, the proof shortens to the degree inequalities and
\[
 (\sqrt C\,N(G))^2-(N^2-C/2)^2=3C^2/4.
\]
Factoring the nonzero constant over \(\mathbb C[t]\) immediately contradicts nonconstancy.

## Repeated blocks and a finite exact search

Now take polynomials \(N_0,\ldots,N_{L-1},G\in\mathbb Q[t]\) and rational parameters \(t_{i+1}=G(t_i)\), with roots \(n_{Li+j}=N_j(t_i)\) integral, positive and eventually obeying \(n_{k+1}\gg n_k^{3/2}\), \(n_k\to\infty\). Write \(m_j=\deg N_j\), \(d=\deg G\), \(N_L=N_0\circ G\), \(m_L=d m_0\). Since \(|t_i|\to\infty\), degree comparison gives \(2m_{j+1}\ge3m_j\). If the sum is algebraic, the same auxiliary-polynomial proof at infinity, in coordinate \(1/t\), with \(T=G\) in original coordinates and \(R=\sum_{j<L}1/N_j^2\), gives a rational function \(F_0\) for each block's starting tail. Here the height of \(t_i\) is bounded using \(N_0(t_i)\), and infinity is a rational fixed point. Define
\[
  F_{j+1}=F_j-1/N_j^2,\qquad F_L=F_0\circ G.
\]
The latter identity holds on infinitely many parameters and hence identically. The vanishing order of \(F_j\) at infinity is \(2m_j\), so \(f_j=\deg F_j\) satisfies
\[
 2m_j\le f_j,\quad f_{j+1}\le f_j+2m_j\le2f_j,\quad f_L=d f_0.
\]

**Block bound.** Necessarily
\[
  (3/2)^L\le d<2^L,\qquad (d-1)f_0\le2\sum_{j<L}m_j.
\]
Indeed equality \(d=2^L\) would force all the degree inequalities to be equalities. Then \(H_j=1/F_j\) is polynomial of degree \(2m_j\) and \(m_{j+1}=2m_j\). The expression \(N_j^2-H_j=N_j^2H_j/H_{j+1}\) is a nonzero constant \(C_j\), with \(C_L=C_0\). Completing the square,
\[
 N_{j+1}^2-(N_j^2-C_j/2)^2/C_j=C_{j+1}-C_j/4.
\]
A nonzero constant on the right is impossible by factoring over \(\mathbb C[t]\). Hence \(C_{j+1}=C_j/4\) around a cycle, a contradiction.

**Two-term result.** With \(L=2\), no algebraic total is possible when \(m_0=1\), or when \((m_0,m_1)=(2,3)\). These cover respective degree ratios \((2,3/2)\) and \((3/2,2)\). The second exclusion uses the exact eliminations in [block_search.py](block_search.py), with saved [output](block_search.out).

Write \(N=N_0,U=N_1,F=F_0,f=\deg F\). The block bound implies \(d=3\), \(3m_0/2\le m_1\le 2m_0\), and \(2m_0\le f\le m_0+m_1\). At the proposed degrees \(m_1=m_0+1\), so only two values of \(f\) occur.

### Cubic pole parity

The case \(f=m_0+m_1\) is impossible whenever it is odd. Indeed the total finite pole degree \(3f\) of \(F\circ G=F-N^{-2}-U^{-2}\) equals the sum of those of the three terms. Thus their pole sets are disjoint, and all pole orders are preserved on passing to the sum. Let \(O\) be the set of odd-order poles of \(F\) and \(v=|O|\). The preimages of \(O\) with odd local degree under \(G\) are exactly \(O\), by the disjointness and even pole orders of the last two terms. Over \(O\) the sum of all local degrees equals \(3v\). An odd local degree \(a\) contributes at least \((a-1)/2\) to the sum of ramification orders, and an even one contributes at least \(a/2\). Hence that sum is at least \((3v-v)/2=v\), at most \(2\) by counting roots of \(G'\). Since \(f\) is odd, \(v=1\).

The unique odd pole \(\alpha\) is real and fixed. At this pole the order of \(F\circ G\) equals that of \(F\), so the local degree is one. The equality of leading principal parts implies \(G'(\alpha)^a=1\) for the odd pole order \(a\), hence \(G'(\alpha)=1\). The remaining preimage of \(\alpha\) is double, which gives
\[
 G(t)=\alpha+(t-\alpha)(1+k(t-\alpha))^2,\qquad 0\ne k\in\mathbb R.
\]
At the second real fixed point \(\beta=\alpha-2/k\), the derivative is \(5\). If \(\beta\) is a pole of \(F\), equality of leading principal parts would force a positive power of \(5\) to equal one. If regular, then \(F-F\circ G\) vanishes there, impossible since the two reciprocal squares have positive sum or a pole at every real point.

### Linear first root

The remaining case has \(f=2,m_0=1,m_1=2\). Make the affine change \(t\mapsto N(t)\) and a common nonzero rational scaling of both roots and this parameter so that \(N=t\), \(U\) is monic. If the scaling factor is \(c\), the tail scales by \(c^{-2}\), and the transition is conjugated by the parameter change. These transformations preserve the rational-function identity. Since \(F-1/t^2=1/U^2+O(t^{-6})\), necessarily \(F=1/(t^2-1)\), and \(U=t^2+b\) by comparing the term in \(t^{-5}\). Thus
\[
 G^2-1=\frac{t^2(t^2-1)(t^2+b)^2}{(2b+1)t^2+b^2}.
\]
The right side is even and vanishes at zero, including after cancellation if \(b=0\). Hence \(G^2\) is even and \(G(0)^2=1\), impossible since a cubic with even square must be odd.

### Quadratic first root, cubic second root

It remains to exclude \(f=4,m_0=2,m_1=3\). Center the quadratic by translation and normalize both leading coefficients to one over \(\mathbb Q\). Explicitly if leading coefficients are \(A,B\), use parameter \(t=(B/A)(t_{\rm old}-\text{center})\) and scale both roots by \(B^2/A^3\). Now
\[
 N=t^2+h,\qquad U=t^3+a t^2+b t+c,\qquad F=1/H,\quad H=N^2-S.
\]
Indeed \(H\) is monic quartic by the order at infinity, and \(F-1/N^2\sim t^{-6}\) implies \(S=t^2+s t+u\). Set
\[
 W=SU^2-N^2H,\qquad H(G)=N^2 H U^2/W.
\]
Thus \(W\) has degree exactly two and divides \(N^2HU^2\). Equating coefficients of degrees 7, 6 and 5 to zero successively forces
\[
 a=-s/2,\qquad b=(16h+3s^2-4u-4)/8,\qquad c=-s(16h+5s^2-12u+4)/16.
\]
Write \(x=s^2\). At these values the coefficients in degrees 4 and 3 are
\[
 A=-\big(128h^2-128hu+96hx+48u^2-120ux-32u+35x^2+8x-16\big)/64,
\quad
 s B=s(-64hu+16hx+48u^2-40ux+7x^2+16)/32.
\]

When \(s\ne0\), solve \(B=0\) for \(h\), noting that \(x=4u\) gives \(B=1/2\). A root of \(W\) must lie among the roots of \(N,H,U\). Evaluating \(W=SU^2-N^2H\) and \(H=N^2-S\) there shows that one of the pairs \((N,S),(N,U),(H,U)\) shares a root. For each pair take its resultant in \(t\), substitute the forced \(h\) into this resultant and \(A\), clear denominators, and take their resultant in \(u\). Up to nonzero scalar the resulting necessary polynomials in \(x\), respectively, are
\[
 x^2(189x^2+108x+16),\quad x^4(x+4)(16x^2+9x+4),
 \quad x^5(3x^3-32x^2-20x-4)(16x^3-25x^2-28x+176)^2.
\]
None has a positive rational root, as checked by exact factorization in the script. This excludes \(x=s^2>0\).

When \(s=0\), \(U\) is odd, and \(H,W\) are even. Hence \(H(G)\) is even. Subtract the values at \(t,-t\) and factor to see that \(G^2\) is even, since the other factor \(G(t)^2+G(-t)^2+2h-1\) has degree six. Thus \(G\) is odd. If \(H(0)\ne0\) and \(h\ne0\), then \(W(0)=-h^2H(0)\ne0\), whereas \(U(0)=0\), contradicting the quotient formula for \(H(G(0))\). If \(h=0\), the numerator vanishes to order at least six and \(W\) has degree two, again giving \(H(0)=0\). So \(u=h^2\). Then \(A=-(h-1)^3(3h+1)/4\). At \(h=1\) the formula gives \(W=0\). At \(h=-1/3\) one has \(W=256t^2/729\), forcing the fourth power of the leading coefficient of the rational cubic \(G\) to be \(729/256\), impossible by the exponent of \(3\). This completes the exclusion.

The next unresolved degree pair for this approach is \((2,4)\) with a cubic transition. Neither the auxiliary-polynomial argument nor the search assumes that arbitrary greedy trajectories admit any rational parametrization. The results therefore exclude classes of inverse constructions without resolving the original decision problem.

## Curve corollary

The one-step irrationality theorem extends to a rational point orbit \(t_i\) of any nonconstant self-map over \(\mathbb Q\) of a smooth projective geometrically integral curve \(C/\mathbb Q\), with \(N\in\mathbb Q(C)\). Indeed, complex compactness gives a nonempty set of accumulation points, lying among the finitely many poles of \(N\). By continuity this finite set contains a periodic point \(\alpha\), of period \(\ell\). Along a subsequence approaching \(\alpha\), the local degree \(r\) of \(G^{\circ\ell}\) at \(\alpha\) gives \(n_{i+\ell}\asymp n_i^r\) by comparing poles of the same order at the same point. Thus \(r\ge(1+\epsilon)^\ell>1\). A self-map of a smooth projective curve of positive genus cannot have such ramification, directly by [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B). The genus-zero curve has a rational point by hypothesis, hence is [isomorphic over \(\mathbb Q\) to the projective line](https://stacks.math.columbia.edu/tag/0C6U). This reduces to the theorem above, including rational-point Pell conics. This argument does not treat rational correspondences with a choice of branch, or higher-dimensional state spaces.

## Quantitative corollary for a fixed dynamical system

Under the hypotheses of the one-parameter theorem, \(x\) has finite irrationality exponent. In other words there are constants \(c>0\) and \(M<\infty\), depending on the data, with
\[
  |x-p/q|\ge c q^{-M}\qquad (p\in\mathbb Z,\ q\in\mathbb Z_{>0}).
\]
The following proof gives existence and does not claim a uniform or sharp exponent.

Retain the finite coordinate \(\alpha\), the period \(\ell\), and the analytic function \(f\) from the proof. After choosing a sufficiently late visit to the contracting disk of \(T\), all indices \(i\) on the resulting progression of step \(\ell\) stay in it and approach \(\alpha\). Write \(S_i=\sum_{j<i}n_j^{-2}\). We have \(x=S_i+f(t_i)\) and
\(n_{i+\ell}\asymp n_i^{r^\ell}\)
there, since the local degree of \(T\) at \(\alpha\) is \(r^\ell\).

If \(f\) is algebraic over \(\mathbb Q(t)\), a polynomial relation over \(\mathbb Z[t]\) specializes at any sufficiently late rational \(t_i\) to a nonzero polynomial for \(f(t_i)\). Thus \(x\) is algebraic and, by the theorem, irrational. For a primitive integral minimal polynomial \(P\) of \(x\), \(|P(p/q)|\ge q^{-\deg P}\). A bounded derivative on \([x-1,x+1]\) gives the claimed estimate.

If \(f\) is transcendental, the estimates for \(h_i\) and the product of earlier roots give a fixed \(C_3\) such that, whenever \(q\le n_i\) and \(W\in\mathbb Z[t,Y]\) has individual degrees at most \(D\), every nonzero value
\[
   W(t_i,p/q-S_i)
\]
has absolute value at least \(n_i^{-C_3D}\) for large \(i\). Indeed \((|b_i|q\prod_{j<i}n_j^2)^D\) clears the denominator. Choose one fixed \(D\) large enough that the earlier dimension bound gives \(L/e>C_3D\). For a corresponding nonzero auxiliary polynomial let \(B\ge L\) be the actual order of vanishing of \(W(t,f(t))\) at \(\alpha\), finite by transcendence. Then
\[
  |W(t_i,x-S_i)|\asymp n_i^{-B/e}.
\]
Take \(A>B/e\). If \(|x-p/q|<n_i^{-A}\), replacing \(x\) by \(p/q\) here changes the value by \(O_W(n_i^{-A})\) because the partial derivative in the second variable is bounded on a fixed compact neighborhood. Thus the new value stays nonzero and is \(O_W(n_i^{-B/e})\), contradicting the denominator estimate when \(q\le n_i\). For each large \(q\) choose the first index on the progression with \(n_i\ge q\). Then \(n_{i-\ell}<q\) gives \(n_i\ll q^{r^\ell}\), so \(|x-p/q|\gg q^{-A r^\ell}\). The finitely many smaller denominators are handled by irrationality. The same proof applies to the excluded polynomial block classes using \(n_{Li}\) for the sequence of block starts and allowing all earlier roots in the denominator product.

## Further exclusion at the upper degree ratio

There is a short additional obstruction for two-term polynomial blocks at **every** pair \((m_0,m_1)=(m,2m)\) if \(f=\deg F_0=2m\). This removes \(f=4\) from the open pair \((2,4)\), leaving \(f=5,6\).

Indeed, as above \(d=3\) and \(F=1/H\) where \(H\) is polynomial. Write \(N=N_0\), \(U=N_1\). The identity \(F-N^{-2}=U^{-2}+F\circ G\) shows that \(C=N^2-H\) is a nonzero constant. This follows by multiplying by \(N^2 H\) and taking the limit at infinity, since \(F\circ G\) has order \(6m\) there. Now put \(V=N/\sqrt C\), \(W=U/\sqrt C\), working over \(\mathbb C\) and changing the sign of \(W\) if needed. Multiplying the telescope by \(C\) gives
\[
 \frac1{V^2(V^2-1)}=\frac1{W^2}+\frac1{(V\circ G)^2-1}.
\]
Thus \(W^2=V^4(1+O(V^{-2}))\) as the parameter tends to infinity. Choose the sign for \(W/V^2\to1\). Then \(W-V^2=O(1)\), so \(W=V^2+b\) for a constant \(b\). We get
\[
 (V\circ G)^2
    =1+\frac{Z(Z-1)(Z+b)^2}{(2b+1)Z+b^2},\qquad Z=V^2.
\]
The rational expression on the right must be polynomial in \(Z\) since every complex number is attained by \(V^2\). Its degree in \(Z\) is three, so \(2b+1\ne0\). The root of the linear denominator must be \(0,1\) or \(-b\), giving just \(b=0,-1\). After cancellation the expressions are respectively \(1+(Z-1)Z^2\) and \(1-Z(Z-1)^2\). Both have three distinct nonzero roots, directly by differentiation. Consequently as polynomials in \(V\) they each have six simple roots. At two of these distinct roots \(\alpha,\beta\), the polynomials \(V-\alpha,V-\beta\) in the original parameter must both be squares over \(\mathbb C\), since their product with the other pairwise coprime factors is a square. Two nonconstant polynomial squares cannot differ by a nonzero constant, by factoring the difference. This proves the exclusion. ∎
