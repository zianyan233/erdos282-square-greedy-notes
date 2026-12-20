# A cubic Frobenius obstruction for inverse series

This rules out a family of proposed counterexamples. It does not settle the square problem. All proofs here are paper proofs. The finite computation in [check.py](check.py) audits the reduction and degree arithmetic on small examples.

## Main statement

Let \(G,N,U\in\mathbb Q[t]\), with \(N,U\) nonconstant. Suppose the coefficients of \(G\) are 3-integral and

\[
                  \overline G(t)=t^3\quad\text{in }\mathbb F_3[t].
\]

For any rational \(c\ne0\) with \(v_3(c)=0\), there is **no** rational function \(F\in\mathbb Q(t)\) satisfying

\[
              F(t)-c^2 F(G(t))=N(t)^{-2}+U(t)^{-2}.               \tag{1}
\]

This permits arbitrary degrees, common factors and 3-adic content of both output polynomials. In particular their primitive reductions may lose degree. It covers the power map \(t^3\), the Chebyshev map \(t^3-3t\) acting on \(t=z+1/z\), and all \(t^3+3H(t)\) for \(H\in\mathbb Z_{(3)}[t]\).

For any rational seed \(t_0\) with \(t_{j+1}=G(t_j)\), \(|t_j|\to\infty\), emitting positive integers \(N(t_j)/c^j,U(t_j)/c^j\), the sum of their reciprocal squares is **transcendental**. In particular these blocks cannot give a rational infinite greedy expansion. The argument for passage to a number is given below.

## An elementary lemma in characteristic three

No rational function \(f\in\mathbb F_3(t)\) has

\[
              f-f^3=A^{-2}+B^{-2},\qquad A,B\ne0\text{ in }\mathbb F_3[t].       \tag{2}
\]

The same holds with only one summand. A pole of \(f\) of order \(k>0\) produces a pole of order \(3k\) on the left. Thus \(f\) is regular at infinity, where its left side vanishes since the residue lies in \(\mathbb F_3\). This excludes any constant denominators, since the sum of one or two nonzero squares in \(\mathbb F_3\) is nonzero. We can subtract \(f(\infty)\).

With a single denominator of degree \(m>0\), the order at infinity of the new \(f\) is \(2m\), while the total pole degree is at most \(2m/3\), impossible. For two denominators, cubing either one leaves solvability unchanged. Indeed \(A^{-2}-A^{-6}=h-h^3\) with \(h=A^{-2}\). Cube the smaller-degree denominator until its degree first reaches or exceeds the other, then reorder. Write

\[
                       m=\deg A\le n=\deg B<3m.
\]

Again subtract the constant at infinity. At each finite place \(P\) over the algebraic closure write \(a=\operatorname{ord}_P A, b=\operatorname{ord}_P B\). The pole order of \(f\) there is at most \(2\max(a,b)/3\). At infinity \(f\) has zero order exactly \(2m\), including \(m=n\) by the same sum of squares observation. Comparison with the total pole degree yields

\[
                 2m\le 2(m+n)/3,\quad n\ge2m.
\]

But \(g=f-A^{-2}=f^3+B^{-2}\) has zero order \(2n\) at infinity since \(2n<6m\). By the first expression its pole order at \(P\) is at most \(2a+2b/3\). Hence

\[
                  2n\le 2m+2n/3,\quad n\le3m/2,
\]

a contradiction. This is the source of the obstruction.

## Getting the reduction without losing constants

Write \(|\cdot|_3=3^{-v_3(\cdot)}\). For real \(r\ge1\), let \(\|\sum a_jt^j\|_r=\max_j |a_j|_3r^j\), extended multiplicatively to rational functions. The formula is multiplicative by taking the highest index of maximal weight in each factor. At \(r=1\) reduction of unit norm rational functions is by reducing a numerator and denominator of norm one and then taking their quotient.

Put \(R=N^{-2}+U^{-2}\). For \(r\ge1\),

\[
        \|R\|_r=\max(\|N\|_r^{-2},\|U\|_r^{-2}).
\]

For a tie, take the highest maximal-weight indices of the two polynomials. If they coincide, their squared leading contributions cannot cancel modulo 3. If they differ, the larger one gives an unmatched top contribution in \(N^2+U^2\). In particular \(\|R\|_r\) is nonincreasing.

The order of \(F\circ G\) at infinity would exceed that of \(F\) if \(F\) had a pole there, so \(F\) is regular there. Its value is zero if \(c^2\ne1\) by (1). Otherwise subtract the constant so \(F(\infty)=0\). For \(r>1\), \(s=\|G\|_r\ge r^3\) and \(\|F\circ G\|_r=\|F\|_s\). Indeed the highest maximal-weight index of \(G\) is positive, so distinct outer powers achieving the maximum have distinct highest maximal-weight indices after substitution. Apply this first to polynomials, then quotients. Starting with \(r_0=r\), iterate \(r_{j+1}=\|G\|_{r_j}\). For \(|c|_3\le1\), (1) gives

\[
        \|F\|_r\le\max(\|R\|_r,\|F\|_{r_k})
\]

for every \(k\ge1\). Since \(r_k\to\infty\) and \(F(\infty)=0\), this gives \(\|F\|_r\le\|R\|_r\). At \(r=1\) continuity gives the same bound, and (1) gives the reverse because \(\|F\circ G\|_1=\|F\|_1\).

Scale (1) by \(3^{2s}\) where \(3^{2s}=\|R\|_1\) as a real number. Its 3-adic absolute value is \(3^{-2s}\), so \(3^{2s}F\) has unit norm. Each surviving term on the right reduces to an inverse polynomial square, since for an active output \(V\) the polynomial \(3^{-s}V\) has norm one. There is at least one survivor. When \(v_3(c)=0\), \(\overline{c^2}=1\), and the reduced left side is \(f-f(t^3)=f-f^3\). This contradicts the lemma. The norm argument is needed for the weighted case, where arbitrary subtraction of constants need not preserve (1).

## Passage to a number

This is the auxiliary-polynomial argument of the [prior coupled-recurrence note](../sq-repo/docs/COUPLED.md), specialized to one variable with a constant weight. Details are included to cover the factor \(c^j\).

Write \(d=\deg G\ge3\). Near infinity,

\[
               W(t)=\sum_{j\ge0} c^{2j} R(G^{\circ j}(t))
\]

converges locally uniformly and defines an analytic function in \(1/t\) vanishing at zero. Indeed, for sufficiently large \(|t|\) one has \(|G(t)|\ge|t|^2\), and \(R(t)=O(|t|^{-2})\). Its expansion has rational coefficients by the increasing vanishing orders of the summands. If \(W\) is algebraic over \(\mathbb Q(t)\) with monic minimal polynomial \(P(t,Y)=Y^e+p(t)Y^{e-1}+\cdots\), then

\[
   c^{2e}P\big(G(t),(Y-R(t))/c^2\big)
\]

is monic of the same degree and also annihilates \(W\). Comparing the second coefficients gives (1) with \(F=-p/e\). Thus \(W\) is transcendental as a function.

Let \(x\) be the full sum, \(S_j\) its partial sum before block \(j\). Then \(W(t_j)=c^{-2j}(x-S_j)\) for all large \(j\). We have \(\log |t_j|\asymp d^j\) from \(\log |t_{j+1}|=d\log |t_j|+O(1)\) after escape, and the log height of \(t_j\) is \(O(d^j)\) by clearing the fixed denominators of \(G\) in each evaluation. The log heights of \(S_j,c^{\pm 2j}\) are \(O(d^j)\) by summing geometric bounds for the rational summands. No integrality assumption is needed for these estimates.

If \(x\) is algebraic of degree \(e_0\), choose a nonzero integer polynomial \(H(u,Y)\) of individual degrees at most \(D\) annihilating the first \((D+1)^2-1\) coefficients of \(H(u,W(1/u))\) at zero. This uses fewer rational linear constraints than unknowns. Since \(W\) is transcendental, the resulting analytic function is nonzero. At \(u=1/t_j\) its value is eventually nonzero of size

\[
                         O_H(|t_j|^{-((D+1)^2-1)}).
\]

A positive integer of logarithm \(O(d^j)\) clears the denominators of both arguments into algebraic integers using a fixed integer clearing \(x\). Raising it to \(2D\) clears the value of \(H\). All conjugates of the unscaled value have size at most \(C_H\exp(O(Dd^j))\), with the constant in the \(O\)-term independent of \(D,H,j\). Taking the nonzero algebraic norm gives an absolute lower bound \(C'_H\exp(-O(e_0 Dd^j))\). Taking \(D\) sufficiently large and then \(j\) large gives a contradiction.

## More weights when the output degrees survive reduction

Assume \(G\) has degree three, \(\bar G=t^3\), and each output keeps its degree after primitive 3-adic reduction. This holds for monic 3-integral outputs and their nonzero rational multiples. Write \(m=\deg N\), \(n=\deg U\), assume \(m<n<3m\), and set

\[
 v=v_3(c),\qquad
 \delta=\log_3(\|U\|_1/\|N\|_1).
\]

If (1) holds then **\(0<\delta<v\)**. In particular \(v=1\) is impossible, and so is any positive \(v\) with both outputs of the same 3-adic content. The degree inequalities used here hold for cubic blocks satisfying eventual greedy growth.

The unit case is already proved. Work over an algebraic closure of the 3-adics. Every zero of either output polynomial is integral by degree preservation. Every pole of \(F\) is also integral. Indeed a pole of absolute value \(b>1\) has a preimage under \(G\) of absolute value \(b^{1/3}\), because the cubic leading coefficient is a unit and the other coefficients are integral. Equation (1) forces this preimage to be a pole too, and iteration would give infinitely many.

If \(v<0\), the term \(c^2 F\circ G\) strictly dominates \(F\) in the Gauss norm at radius one. Upon scaling as above, the reduced equation has left side \(-f^3\) where \(f\) is the reduction of \(3^{2s}c^2 F\), of unit norm. Its right side has zero order at most \(2n\) at infinity, by noncancellation of the leading squares. In characteristic zero \(F\) vanishes at infinity to order \(2m\) by (1). The monic denominator of \(F\) is 3-integral since all poles are integral, so the denominator degree survives reduction and the zero order at infinity can only increase. Cancellation of common factors preserves this order. Thus \(-f^3\) vanishes to order at least \(6m>2n\), impossible.

Suppose now \(v>0\). For any finite residue class \(P\) in \(\overline{\mathbb F}_3\), write \(m_P,n_P\) for the numbers of roots of \(N,U\) reducing there, counted with multiplicity. They are the orders of the corresponding primitive reductions. Write \(f_P\) for the mass of poles of \(F\) reducing to \(P\). Since the conjugates of poles have equal multiplicities, \(f_{P^3}=f_P\). Alternatively, this follows by factoring the primitive denominator of \(F\) over the 3-adics and using Frobenius on the reduced polynomial. Each pole above \(P^3\) has three preimages above \(P\), counted with multiplicity, by the degree and reduction of \(G\). Thus (1) gives

\[
                     3f_P\le f_P+2m_P+2n_P.
\]

A unit-norm normalization of \(F\) reduces to a rational function whose pole order at \(P\) is at most \(f_P\), by factoring its primitive denominator. By the norm argument, since \(v>0\), this reduction is just the sum of the active inverse squares. If \(\delta<0\), only the second term survives, so \(2n_P\le f_P\le m_P+n_P\), impossible after summation as \(n>m\). For \(\delta=0\), both survive. At any \(P\) with unequal multiplicities their sum has pole order \(2\max(m_P,n_P)>m_P+n_P\), impossible. Thus all multiplicities would coincide, again contradicting \(n>m\).

For the other bound put \(F_1=F-N^{-2}\). It satisfies

\[
               F_1-c^2 F_1\circ G=U^{-2}+(N\circ G/c)^{-2}.
\]

The two output degrees are \(n<3m\), primitive reduction again preserves them and their norm ratio logarithm is \(v-\delta\). Applying the same argument gives \(v-\delta>0\). This proves the restriction.

The remaining cases \(v\ge2\) with \(0<\delta<v\) are outside this argument. The proof says nothing about an arbitrary rational greedy expansion lacking an output law.

## Independent bases and Chebyshev coordinates

Here is a genuinely multivariable version. Fix any number \(b\ge1\) of coordinates. Each evolves independently by one of

\[
                  X\mapsto X^3,\qquad X\mapsto X^3-3X .
\]

Choose rational initial values \(x_i>1\) in the power coordinates, \(x_i>2\) in the Chebyshev coordinates. Set \(z_i=x_i\) in a power coordinate and \(z_i=(x_i+\sqrt{x_i^2-4})/2\) in a Chebyshev coordinate. Assume the \(z_i\) are multiplicatively independent. For any two nonconstant polynomials \(N,U\in\mathbb Q[X_1,\ldots,X_b]\) nonzero along the orbit \(\mathbf x_j\), and any rational \(c\ne0\) with \(v_3(c)=0\), the number

\[
          \sum_{j\ge0} c^{2j}
                \big(N(\mathbf x_j)^{-2}+U(\mathbf x_j)^{-2}\big)
\]

is transcendental. The coordinates can include any distinct integer primes as power bases. The following proof gives the additional steps beyond the one-variable case.

First exclude rational solutions of (1) in \(b\) variables. Write \(w_i=\log z_i>0\) and weight each monomial by \(w\cdot a\) on exponent \(a\). Distinct monomials have distinct weights by the independence hypothesis. The weight degree of a rational function is the difference of its numerator and denominator maximal weights. Under composition by \(G\) this degree triples. Both terms of \(R\) have negative weight degree. Consequently any solution \(F\) has nonpositive weight degree. Degree zero is possible only if \(c^2=1\), in which case the maximal numerator and denominator monomials have the same exponent, and subtraction of their coefficient ratio lowers the degree.

Use the Gauss norm at radii \((r^{w_1},\ldots,r^{w_b})\). In a tie take the monomial of highest real weight among those of maximal norm. For \(r>1\) the cubic term in each coordinate strictly dominates all lower terms, and the transformed maximal monomials have distinct exponents. Hence \(\|F\circ G\|_r=\|F\|_{r^3}\). The same tie argument for \(N^2+U^2\) and the limit as \(r\to\infty\) prove the unit-radius reduction just as before. The resulting equation is \(f-f^3=A^{-2}+B^{-2}\), possibly with one summand, now over \(\mathbb F_3(\mathbf X)\). Substitute \(X_i=t^{M^{i-1}}\) for an integer \(M\) exceeding every individual degree in \(A,B\) and the denominator of \(f\). No nonzero polynomial on this list becomes zero, by uniqueness of base-\(M\) expansions. The one-variable lemma gives a contradiction.

For passage to a number, introduce independent formal variables \(Z_i\) and substitute \(X_i=Z_i\) or \(Z_i+Z_i^{-1}\) according to the kind of coordinate. Denote this map by \(L\), so \(G(L(\mathbf Z))=L(\mathbf Z^3)\), with powers taken coordinatewise. In variables \(V_i=Z_i^{-1}\) define the formal series

\[
            W=\sum_{j\ge0}c^{2j}R(L(\mathbf Z^{3^j})).
\]

Each of the two output Laurent polynomials in \(\mathbf V\) has a unique monomial of least weight, which is negative. After removing it, the remaining correction monomials have strictly positive weights. Expanding the inverse squares by the binomial series produces positive-weight exponents in a cone \(\|a\|\le K w\cdot a\), since there are finitely many initial and correction exponents, and this inequality is preserved under addition and dilation. Enlarge \(K\) to include the coordinate monomials. There are finitely many lattice points of bounded weight in the cone. Products and sums defining \(W\) make sense coefficientwise, and the least terms multiply without cancellation, yielding a domain. At \(V_i=z_i^{-s}\) for all large real \(s\), the sum converges absolutely even with coefficients replaced by absolute values. Indeed the correction terms then sum in modulus to less than \(1/2\) separately in each output and the two initial terms decay as \(\exp(-\epsilon 3^j s)\) for some \(\epsilon>0\). For any nonzero polynomial in \((\mathbf V,W)\) this convergence and the gap between the first and second weights make its least term asymptotically dominant as \(s\to\infty\).

If \(W\) were algebraic over \(\mathbb Q(\mathbf Z)\), the same minimal-polynomial argument with substitution \(\mathbf Z\mapsto\mathbf Z^3\) would give a rational telescope in \(\mathbf Z\). Average it over the involutions \(Z_i\mapsto Z_i^{-1}\) in each Chebyshev coordinate. They commute with cubing and fix \(R\circ L\). The average therefore gives a telescope in \(\mathbb Q(\mathbf X)\), already excluded. Indeed invariants under one such involution are precisely the functions in \(Z_i+Z_i^{-1}\) and the other coordinates, by the quadratic equation for \(Z_i\).

Finally fix a large constant \(C\), then take \(D\) large enough that the \((D+1)^{b+1}\) coefficients of an auxiliary polynomial of individual degrees at most \(D\) can annihilate all terms of weight at most \(CD\). There are only \(O_C(D^b)\) constraints by the cone bound. The resulting nonzero series has least weight \(B>CD\). At \(s=3^j\) its value has absolute size \(\asymp\exp(-B3^j)\) and \(W\) there equals the weighted tail \(c^{-2j}(x-S_j)\). If \(x\) were algebraic, all these arguments would lie in a fixed number field, and clearing denominators and bounding conjugates would cost \(\exp(O(D3^j))\) as in the one-variable proof. Indeed \(\mathbf V\) consists of fixed algebraic numbers raised to \(3^j\), while the rational orbit coordinates and partial sums have log height \(O(3^j)\). Taking \(C\) larger than the constant in the resulting norm lower bound gives the contradiction.

For example, take \(X_j=2^{3^j}\), \(Y_j=3^{3^j}\) and output \(X_j^5+Y_j^2,\ X_j^4Y_j^3+X_j\). Their leading log sizes divided by \(3^j\) are \(5\log2,\ 4\log2+3\log3\). The latter lies strictly between \(3/2\) and \(2\) times the former since \(2^7<3^6\) and \(3^3<2^6\). In both directions between successive roots the growth exponent thus exceeds \(3/2\). Every sufficiently late suffix is strictly greedy for its own sum by geometric comparison, while its sum is transcendental.

In fact the example is strictly greedy from the start. For \(k=3^j\) the pair is \(a=32^k+9^k,\ b=432^k+2^k\), followed by \(a'=32^{3k}+9^{3k}\). Then \(b^2\ge432^{2k}>41^{3k}\ge a^3\) and \({a'}^2\ge32^{6k}>434^{3k}\ge b^3\). After any root \(n\) the tail is at most \(n^{-3}/(1-1/n)<2n^{-3}<(n-1)^{-2}-n^{-2}\) by geometric comparison. Its initial sum is below \(1/40^2\), well inside the first real interval. The rationality condition is the one that fails.
