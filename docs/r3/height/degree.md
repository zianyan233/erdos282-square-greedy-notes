# Backward descent of degrees and unbounded loss of dimension

This paper theorem assumes [truncated Vojta in bounded degree](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292). The additional geometric inputs are those in [the moving-stop argument](backwards.md). In this note the ground field for dependence is changed back to the original rational coordinates. No negligible-height functions are supplied as coefficients for free.

## Statement

Use \(F,W,N,r_j,n_j\) and the diagonal extraction in [the moving-stop theorem](backwards.md). Include convergence of normalized archimedean log absolute values of every fixed nonzero function in the extraction, which is possible by the height bounds. Write
\[
         K_i=\mathbb Q(r_i,n_j:j<i),\qquad K_{i+1}=K_i(n_i)
              \quad (i<0).
\]
The fields need not be finitely generated. Call \(i\) independent when \(n_i\) is transcendental over \(K_i\). All notions of independence are function-field statements. A **rational approximation** to \(n_i\) is an element \(y\in F\) whose rational evaluations satisfy
\[
        \log\operatorname{den}(y)=o(W),\qquad
        \log^+|y-n_i|=o(W)
\]
with \(\log^+0=0\). It may depend on other coordinates in \(F\).

**Degree descent.** If \(y\) is such an approximation, algebraic of degree \(d\) over \(K_i\), and \(i-1\) is independent, then there is an approximation in \(F\) to \(n_{i-1}\) algebraic of degree at most \(d/2\) over \(K_{i-1}\). In particular \(d\ge 2^a\) if the preceding \(a\) offsets are all independent.

**Corollary.** There are infinitely many dependent offsets among \(j\le0\). Indeed 0 is dependent by the terminal identity. A finite nonempty set of dependent offsets would have an earliest member. Applying degree descent to that member itself and arbitrarily many independent predecessors is impossible.

**Finite-window consequence.** For every fixed integer \(s>0\) there are a length \(l\), an exponent \(A>0\) and a cutoff \(N_*\), depending on \(s\) and the fixed-margin windows, such that all terminating inputs with \(N>N_*,\ N\ge q^A\) have at least \(l\) roots and their last \(l\) roots belong to a fixed finite union of varieties of dimension at most \(l-s\). This statement gives no effective rate for \(l,A\). It makes no assertion that the dimension is bounded independently of \(s\).

## A local comparison for an independent step

Fix \(x=n_j\) independent over \(K=K_j\) with \(j<0\). Let \(L\subset F\) be any finite extension of \(K(x)\). Put \(K'\) equal to the relative algebraic closure of \(K\) in \(L\). Write \(\partial=d/dx\) over \(K\), extended uniquely to \(L\), and
\[
                 E_L=\{f\in L:h(f)=o(W)\}.
\]
Here \(h(f)\) means the logarithmic height at the sequence points. The following three facts are needed.

1. \(\partial E_L\subset E_L\).
2. For every \(f\in L^\times\), \(\log^+|\partial f/f|=o(W)\) at the real points.
3. If \([L:K'(x)]>1\), there is an element of \(E_L\setminus K'\).

We give details of the use of the growing past in these facts. For fixed \(h<j\) put \(B_h=\mathbb Q(r_h,n_h,\ldots,n_{j-1})\). These increase to \(K\) as \(h\to-\infty\). Work with one primitive generator of \(L/K(x)\) and include it in each sufficiently early model. Its minimal polynomial is defined there and remains irreducible since it is irreducible over the union. Each fixed function under consideration is defined for every sufficiently early cut. Use the charts, \(\alpha,\alpha_c,\eta=\alpha\wedge dx,\eta_c=\alpha_c\wedge dc_j\), and boundary of [the comparison at earlier cuts](backwards.md), taking no extra \(e\) and marking the poles of the selected integer roots through \(j\). Extra generator coordinates need not be integral, and their poles are left unmarked. This is legitimate since the chart norm bounds at finite places require integrality only of the base roots. The variety at each cut has height \(O_h(W)\), as every generator is a function of fixed offsets.

For fact 1 add the zeros and poles of a nonzero \(f\in E_L\) to the boundary, costing \(o_h(W)\). On the finite chart \(\alpha\wedge d\log f\) is a logarithmic section. So is \(\alpha_c\wedge d\log f\) on the real chart. Their ratios to \(\eta\) are \(\partial f/f\) and this ratio times the earlier bounded Jacobian. Thus (3) and the norm argument of [the moving-stop proof](backwards.md) give \(h(\partial f/f)=o(W)\) by taking successively the limits in the sequence and the cut. This implies fact 1, including the zero derivative case.

For fact 2 keep the original boundary. We need the new form only at infinity. Choose a fixed integer \(M\) large enough that both \(x^{-M} f\) and \(x^{-M}/f\) have absolute value at most one eventually. This is possible by \(\log x\gg_j W\) and \(h(f)=O_f(W)\). Include both functions in the resolved graph. On the open where they are finite and \(1/x\) is finite, their product is \(x^{-2M}\), so all zeros and poles of \(f\) there are over the marked divisor \(x=\infty\). Thus \(\alpha_c\wedge d\log f\) is logarithmically regular on the compact real chart used for these bounds. At all finite places use just the original norm bound on \(\eta\). The archimedean lower bound for \(-\log\|\eta\|_\infty\) is now \(\log^+|\partial f/f|-O_h(1)\). The same limit as above proves fact 2.

For fact 3 the curve data can be fixed before moving the cut. Indeed write \(L=K(x,u)\) with a primitive generator. The field \(K'/K\) is finite. Choose finitely many coefficients over \(K\) for a primitive polynomial of \(K'/K\), an expression for its generator in \(K(x,u)\), and a minimal polynomial of \(u\) over \(K'(x)\). The last is absolutely irreducible as a plane equation after clearing denominators and removing polynomial content, because \(K'\) is relatively algebraically closed in \(L\) in characteristic zero. All the identities and the same absolute irreducibility therefore hold over a sufficiently early fixed \(B_{h_0}\) with the chosen constant generator adjoined. The resulting curve stays geometrically integral on extending constants to \(K'\). Apply the genus zero and one construction or higher-genus construction of [the moving-stop proof](backwards.md) to this fixed curve. It supplies a nonconstant function \(G\) on the curve, still nonconstant over \(K'\), and a fixed exponent \(m\). Exactly the same wedge and tensor descent estimates at every earlier cut give \(h(G)=o(W)\). The sole use of the sum of squares in that proof was to ensure degree greater than one. Here that is the hypothesis of fact 3.

## The archimedean obstruction

Let \(v(f)=-\lim\log |f|/W\) be the real limiting valuation on \(F\). It is a valuation by multiplicativity and the triangle inequality. Extend it to the needed algebraic fields. Fact 2 gives \(v(\partial f)\ge v(f)\), with the usual convention at zero. For every nonzero \(P\in K[X]\), the polynomial \(P(x+T)/P(x)\) thus has constant coefficient 1 and all coefficients integral for \(v\), by Taylor expansion and repeated differentiation. No root of it has positive valuation. We conclude that
\[
                     v(x-\theta)\le0\qquad(\theta\in\overline K).        \tag{5}
\]
Here the same derivative argument for higher orders uses the fixed field \(K(x)\), regardless of the extension for \(\theta\).

Put \(\lambda=r_j^{-1/2}\) with the positive square root in the real evaluations. Then \(x-\lambda\) is bounded, so (5) gives value zero. One can obtain the selected valuation extension first by evaluating this fixed square root and passing to a further subsequence, then extending algebraically. If the square root is already present up to sign, fix its sign by subselection. Otherwise nonzero elements in the quadratic extension have eventually nonzero norm, and conjugation and the norm bound the magnitudes and inverses by fixed powers of \(N\). Thus diagonal extraction for the chosen real root works as well. The residue of \(x-\lambda\) is transcendental over the residue field of \(\overline K\). Otherwise it would belong to that algebraically closed residue field, and lifting the residue to an algebraic constant and adding \(\lambda\) would contradict (5). Thus \(c=x-1/(r_j x)\) has residue \(2\overline{x-\lambda}\), also transcendental. The residue field of \(\overline K(x)\) is precisely the rational function field in \(\bar c\) over the earlier residue field, by expansion in \(x-\lambda\).

Now \(i=j+1\). Since \(1/r_i=x^2(x-c)/c\), every proposed approximation \(y\) to \(n_i\) satisfies
\[
                   \overline{(y/\lambda^{3/2})^2}=1/\bar c .
\]
Indeed \(n_i=\lceil r_i^{-1/2}\rceil\) and \(\log n_i\gg_i W\), so the subpower error has negligible relative size. The right side has odd order at \(\bar c=0\), hence is a nonsquare. It follows that \(y\notin\overline K(x)\), and for \(L=K(x,y)\) the degree over \(K'(x)\) is greater than one.

## Differential trace with a variable small field

By fact 3, \(E_L\) contains an element transcendental over \(K'\). Put \(E_0=E_L\cap K'\). The constants of \(\partial\) on \(L\) are exactly \(K'\), by separability in transcendence degree one. The fields \(E_L,K'\) are linearly disjoint over \(E_0\). Indeed normalize a shortest linear dependence of \(E_0\)-independent elements of \(K'\) over \(E_L\) to have one coefficient 1. Differentiation using fact 1 gives a shorter dependence unless all coefficients are constants, also impossible.

The extension \(L/K'E_L\) is finite. The normalized trace of \(x\) to this compositum is an element \(g\) with \(\partial g=1\), since the derivation commutes with trace in a finite separable extension of differential fields. We claim there is \(g_0\in E_L\) with \(\partial g_0=1\). Write \(g\) as a quotient of elements in \(E_L\otimes_{E_0}K'\). Only finitely many coefficients of \(K'\) occur. They generate a finitely generated \(E_0\)-algebra inside \(K'\), whose elements are killed by \(\partial\). Choose a closed point with finite residue field extension of \(E_0\) such that the denominator stays nonzero after specialization. For this, expand the denominator in an \(E_0\)-linearly independent list from \(E_L\) and invert one nonzero coefficient from that algebra before taking a maximal ideal. Linear independence persists over finite algebraic extensions of \(E_0\), since \(E_0\) is relatively algebraically closed in \(E_L\) and the characteristic is zero. Equivalently, elements algebraic over constants are killed by the derivation. The identity for the derivative is a tensor identity after clearing the denominator by linear disjointness. Specializing it gives a primitive of 1 over a finite extension of \(E_L\). A second normalized trace to \(E_L\) gives \(g_0\).

Consequently \(y'=x-g_0\in K'\). It is a rational approximation to \(x\), since \(x\) is integral and \(h(g_0)=o(W)\). Finally
\[
       [K(y'):K]\le[K':K]
            =\frac{[K(x,y):K(x)]}{[K(x,y):K'(x)]}\le d/2 .
\]
This proves degree descent without assuming that the field of negligible-height functions is the rational constants. ∎

## From offsets to finite varieties

Suppose the finite-window consequence fails for a fixed \(s\). For each fixed \(l\) large enough, take \(A\) sufficiently large that words of length less than \(l\) cannot occur for unbounded \(N\) with \(N\ge q^A\), by the repeated ceiling bound. If the conclusion fails, the Zariski closure of the last \(l\) roots for arbitrarily large \(N\) in that range has dimension greater than \(l-s\). In particular it cannot be covered by a specified finite union of closed subsets of dimension \(\le l-s\).

Enumerate all closed algebraic subsets in terminal windows of every length \(a\ge s\) of dimension at most \(a-s\), over \(\overline{\mathbb Q}\). For the \(m\)-th choice use a window \(l\) at least as long as the first \(m\) entries. Fix \(A\ge m\) sufficiently large as above, then take \(N\) arbitrarily large and avoid the pullbacks of these \(m\) sets by projection to shorter terminal windows. Each pullback has dimension at most \(l-s\). The resulting sequence has \(\log q=o(W)\), and the diagonal passage preserves the eventual avoidance. Each length-\(a\) tuple must have transcendence degree greater than \(a-s\) over \(\mathbb Q\).

But the corollary gives \(s+1\) distinct dependent offsets. At a sufficiently early fixed cut \(h\) all of their relations already involve just \(r_h\) and preceding roots from the cut, by finite expression and the remainder identity. Reading the \(1-h\) roots from \(h\) through 0 after adjoining \(r_h\) thus contributes at most \(1-h-(s+1)\) transcendental generators. Adding the single \(r_h\) gives rank at most \(1-h-s\), contradicting avoidance. ∎

This is an arbitrarily large **codimension** result in increasingly long windows. It does not imply dimension zero, sublinear dimension, or a summable count of attainable inputs. A long chain of algebraic steps can still have no first dependent offset in the infinite backward limit.

## Two specializations

**Penultimate offset.** In fact \(n_{-1}\) is dependent over \(K_{-1}\). If independent, let \(x=n_{-1}\), \(r=r_{-1}\) and take \(L=K_{-1}(x,n_0)\). Here \(n_0^2=x^2/(rx^2-1)\). After extending constants algebraically, both simple zeros of \(f=rx^2-1\) are ramified in this quadratic curve, because the square on the left would otherwise have odd order. They also show the degree is still two. Thus \(f\) is supported at ramification and infinity, and the genus zero and one section calculation in [the moving-stop proof](backwards.md) applies directly to this \(f\). It gives
\[
                \frac{\partial f}f=\frac{2}{x-1/(r x)}\in E_L.
\]
Consequently \(c=x-1/(rx)\in E_L\). Fact 1 implies \(2-c/x=\partial c\in E_L\), hence \(x\in E_L\) since \(c\ne0\). This contradicts \(\log x\gg W\). One can also apply the [explicit final-pair bound](chronological.md) at earlier cuts.

**Forward singular-family proof by the same descent.** In the notation of [departure](../audit/departure.md), suppose an algebraic approximation first occurs at fixed index \(i\), allowing arbitrary subsequences. The [curve argument](../core/descent.md) excludes \(i=1\). At \(j=i-1\), start with \(K=\mathbb Q(z,x_1,\ldots,x_{j-1})\) and \(x=x_j\), independent by minimality. Use \(W=\log z\). All fixed coordinates through \(x_i\) have logarithms comparable to \(W\) by [saturation](../audit/saturation.md). The proposed lift \(y\) has height \(O(W)\) and one may work on its generic closure. The same three facts hold, now with a **single** chart instead of moving cuts. Here are the changes needed for the height argument.

Use \(dz/(z^2-1)\) in place of the initial \(d\log r_h\), with the three base marks \(1,-1,\infty\). In the finite chart the top forms have the same logarithmic regularity and vertical vanishing as before. At infinity use \(dz/z\) as the first factor of \(\alpha_c\) and work where \(z\ne0\) and all defects are finite. This modified \(\alpha_c\) is logarithmically regular there. The residue argument off the boundary in the proof of (4) applies unchanged on that open. The ratio of the two real-chart and finite-chart forms now has magnitude comparable to \(z\) at the given points, by \(dz/z=((z^2-1)/z)\,dz/(z^2-1)\). Thus the local lower bound for the log height of the \(m\)-th power gains \(m\log z\) **in addition** to the log maximum for the quotient \(G\). The TV upper bound is \(m\log z+o(W)\) by the radical estimate for \(z^2-1\), including any negligible contacts from fact 1. Subtracting proves all three facts. In fact 2 one uses the same bounded coordinates \(x^{-M}f,x^{-M}/f\), with \(x=\!x_j\).

The residue and trace arguments now give an approximation to \(x_j\) algebraic over \(K\) with subpower error and denominator. This contradicts minimality. This route to [the forward theorem](../audit/all_genera.md) does not need the simple-prime estimates as a separate input. It uses the same stable-family theorem as the proof there.
