# Periodic rank-two exchange relations

**Unconditional paper theorem.** Let \(P_j\in\mathbb Q[t]\) be periodic of period \(p\ge1\). Suppose all constant terms are nonzero and all degrees \(d_j\ge2\), with at least one degree exceeding two. Suppose positive integers \(a_j\) tend to infinity and satisfy
\[
                   a_j a_{j+2}=P_j(a_{j+1}).
\]
Then \(\sum_{j\ge0}a_j^{-2}\) is transcendental. The conclusion also holds if the recurrence starts after any finite prefix. No positivity condition on the coefficients is needed.

This includes the rank-two cluster exchange \(P_j(t)=1+t^{d_j}\) with alternating exponents 3 and 2. Its mean log growth per step is \(\sqrt{2+\sqrt3}<2\), so a test requiring faster than quadratic growth does not apply. The proof adapts the weighted auxiliary-polynomial method in [the earlier coupled-recurrence argument](../sq-repo/docs/COUPLED.md). The new obstruction uses escape in both time directions for the birational recurrence.

## An actual strict greedy example

Start with \(a_0=1,a_1=2\) and \(d_0,d_1,d_2,\ldots=3,2,3,\ldots\). This gives
\[
              1,2,9,41,7658,1430365,382142431063447,\ldots .
\]
The first two divisions are exact. At a later division the known relations give \(a_{j-1}a_{j+1}\equiv1\pmod{a_j}\) and \(a_{j-1}^{d_j}\equiv-1\pmod{a_j}\) by periodicity. Therefore \(a_{j+1}^{d_j}\equiv-1\pmod{a_j}\) as required. A cubic transition with \(a_{j+1}>a_j^{3/2}\) gives \(a_{j+2}>a_{j+1}^{7/3}\). The following quadratic transition gives \(a_{j+3}>a_{j+2}^{3/2}\). This proves the growth bound by induction.

Drop root 1. After any root \(n\ge2\), the sum of later terms is at most \(n^{-3}/(1-1/n)\) by geometric comparison. This is strictly less than \((n-1)^{-2}-n^{-2}\). The sum starting at 2 is at most \(1/2\), inside the lower real window. It satisfies every strict greedy cut. The theorem rules out rationality.

## Log growth and weights

Write \(T_j(x,y)=(y,P_j(y)/x)\) and \(G=T_{p-1}\circ\cdots\circ T_0\). Each map is birational. On an orbit with absolute values escaping to infinity put \(L_j=\log|a_j|\), \(D_j=L_{j+1}-L_j\). At large indices,
\[
 \binom{L_{j+1}}{D_{j+1}}=
 B_{d_j}\binom{L_j}{D_j}+O(1),\qquad
 B_d=\begin{pmatrix}1&1\\d-2&d-1\end{pmatrix}.
\]
The period product \(B=B_{d_{p-1}}\cdots B_{d_0}\) is integral, strictly positive and of determinant one. Its trace is at least 3. Its eigenvalues are \(\lambda>1,\lambda^{-1}\), both irrational since the discriminant lies strictly between consecutive integer squares. The expanding eigenvector has positive entries and irrational slope. Iterating along its coordinate gives a limit after division by \(\lambda^i\), because the errors are bounded. If the limit were zero, summing that geometric error series from the current index onward would bound this coordinate. The contracting coordinate is bounded as well, contradicting escape. Thus for fixed \(h\ge0\)
\[
           L_{pi+h}=C\lambda^i w_h+O_h(1),\qquad C>0,
\]
where \((w_0,w_1-w_0)\) is a fixed positive expanding eigenvector, \(w_{h+2}=d_h w_{h+1}-w_h\), and \(w_{h+p}=\lambda w_h\). In particular \(w_0,w_1\) are rationally independent and \(w_h\) is positive and strictly increasing. The same reasoning works in reverse time, using the reversed periodic degrees and swapping coordinates. In either direction the limiting log slope at period boundaries is independent of the escaping seed.

## No rational telescope

For indeterminates \(x,y\) write \(a_0=x,a_1=y\) and use the recurrence as rational functions. Put \(R=\sum_{h=0}^{p-1}a_h^{-2}\). Suppose
\[
                           F-F\circ G=R
\]
for a rational function \(F\) over \(\mathbb Q\). Consider real initial conditions with \(x>0\) arbitrarily small and \(y\) in a small interval around a generic nonzero real constant. As \(x\downarrow0\),
\[
     a_2=P_0(y)/x,\qquad a_{-1}=P_{-1}(x)/y,\qquad
     a_{-2}=P_{-2}(a_{-1})/x .
\]
Choose the interval so that \(P_0(y)\) and \(P_{-2}(P_{-1}(0)/y)\) stay bounded away from zero. The nonzero constant term assumption permits this choice. Both \(|a_2|\) and \(|a_{-2}|\) then tend to infinity, with \(|a_1|,|a_{-1}|\) bounded above and away from zero.

In each direction this forces escape. Once the current log is large, the next increment equals the preceding one plus \((d-2)\) times the current log and an error bounded by a fixed \(K\). The entering increment can be made larger than \(2p(K+1)\), and the entering log larger still than \(2p(K+1)\) and the threshold for that error bound. Each period then has positive increments throughout and a net increase in the increment, using a step with \(d>2\). All subsequent absolute values grow. Avoid the poles of \(F\) on all period iterates by deleting a countable union of proper algebraic sets, which has real area zero by birationality. The initial \(x\) can still be arbitrarily small.

The two-sided sum of inverse squares converges on every such orbit by log growth. Telescoping implies that \(F\) has finite limits along both ends of that orbit. Each such limit is independent of the seed. Indeed for a nonzero polynomial its unique largest-weight monomial dominates along the corresponding log slope. For a quotient, a finite limit must be zero or the ratio of leading coefficients, because equality of weights forces the same exponent vector. The latter conclusion also holds for changing signs of the coordinates. The two-sided sum would therefore be a fixed constant, although it is at least \(x^{-2}\). This contradiction proves the assertion.

## Formal tails and passage to numbers

Use \(U=1/x,V=1/y\), and give exponent \((a,b)\in\mathbb Z^2\) weight \(aw_0+bw_1\). Put \(b_h=1/a_h\). In inverse coordinates,
\[
      b_0=U,\qquad b_1=V,\qquad
      b_{h+2}=\frac{b_{h+1}^{d_h}}
       {b_h\,\big(b_{h+1}^{d_h}P_h(1/b_{h+1})\big)} .
\]
The parenthesized polynomial in \(b_{h+1}\) has nonzero constant term. Thus the leading exponents \(e_h\) of \(b_h\) start with the two coordinate vectors and obey \(e_{h+2}=d_he_{h+1}-e_h\). Their weights are \(w_h\), and \(\|e_h\|\le K' w_h\) for one constant by the same matrix products. The cone \(\|e\|\le K' (ew)\), where \(ew\) denotes weight, is closed under addition and has finitely many lattice points of any bounded weight range. Inductively, each \(b_h\) is a nonzero constant times its leading monomial times a series with constant 1 and other exponents in this cone. To divide these latter series use geometric expansion in their positive-weight parts. This proves that
\[
                             f=\sum_{h\ge0} b_h^2
\]
exists formally, with support in the cone. Least weight defines a valuation on these series and their fractions, since different exponents have different weights. The series is in the completion of \(\mathbb Q(U,V)\) for this valuation, being the limit of its rational partial sums.

Period substitution \((U,V)\mapsto(b_p,b_{p+1})\) multiplies each weight of a leading monomial by \(\lambda\), and hence scales the valuation of every rational function by \(\lambda\). It extends to the completion and takes \(f\) to \(f-R\) in inverse coordinates. If \(f\) had monic minimal polynomial \(Y^e+qY^{e-1}+\cdots\), applying this substitution to its coefficients and replacing \(Y\) by \(Y-R\) would give another monic polynomial of degree \(e\) annihilating \(f\). Equality of their second coefficients gives the excluded rational telescope with \(F=-q/e\). Thus \(f\) is transcendental over \(\mathbb Q(U,V)\).

For a fixed large \(H\) and then sufficiently large integer \(D\), choose a nonzero polynomial \(W(U,V,Y)\) with integer coefficients and individual degrees at most \(D\) killing all terms of weight at most \(HD\) in \(W(U,V,f)\). There are \((D+1)^3\) unknowns and \(O_H(D^2)\) rational constraints by the cone bound. This series has a finite least weight \(b>HD\). Fix \(h\) with \(2w_h>b\). Replacing \(f\) by its first \(h\) summands preserves this least term and gives a rational function.

Evaluate at \((U_i,V_i)=(a_{pi}^{-1},a_{pi+1}^{-1})\) on the prescribed positive integer orbit. The rational function has magnitude \(\exp(-Cb\lambda^i+O_W(1))\) by the unique leading terms in numerator and denominator. For the actual tail \(z_i=\sum_{j\ge pi}a_j^{-2}\), the omitted part after \(h\) summands is \(O(\exp(-2Cw_h\lambda^i))\), since successive log differences tend to infinity in each phase. All polynomial arguments are bounded, so the same magnitude estimate holds for \(W(U_i,V_i,z_i)\). In particular this value is nonzero for large \(i\). No analytic specialization of an infinite formal series was needed.

If the total were algebraic, these values would belong to a fixed number field. An integer of log size \(O(\lambda^i)\) clears the denominators of all three arguments into algebraic integers. Use a fixed multiplier for the total, the two current roots and the product of earlier squared roots, whose log sum is geometric. All conjugates remain bounded before clearing. Multiplying by the clearing integer to power \(3D\) and taking the nonzero integer norm gives a lower bound \(\exp(-K'' D\lambda^i-O_W(1))\) for the absolute value, with \(K''\) independent of \(H,D,W\). Choosing \(H>K''/C\) contradicts the least weight estimate. This proves the theorem.

## Other recurrences and checks

The usual positive Somos exchange of fixed width \(q\ge4\), with fixed coefficients and products of two interior terms at complementary indices, fails even the size condition when used one term per root. A late greedy word satisfies \(n_{j+1}\gg n_j^{3/2}\). Relative to the log of the penultimate root, the two paired logs are bounded above by a total of \(1+(2/3)^{q-2}\le13/9<3/2\) times this log plus \(O_q(1)\). Indeed the indices are \(j+s,j+q-s\), \(1\le s\le q-1\), whose two offsets sum to \(q-2\), and the maximum of the sum of the two geometric factors is at the extremes. Even before dividing by the earlier positive root, the exchange gives too small a value. This argument allows no conclusion for arbitrary subsequences or changed exponents.

[The short script](cluster.py) audits the integer example, the strict cuts with a tail allowance and a finite set of matrix products. The proof above covers all periods under its stated hypotheses.
