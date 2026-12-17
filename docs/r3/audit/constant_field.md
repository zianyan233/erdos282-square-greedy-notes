# Small heights in the field of a first algebraic dependence

This argument uses the external [bounded-degree truncated Vojta inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292). Use the integer singular-family base and [affine chart](saturation.md) with \(t\ge1\) independent roots and put \(H=\log z,\ x=x_t,\ K=\mathbb Q(z,x_1,\ldots,x_{t-1})\). Suppose the next root \(u=x_{t+1}\) is algebraic over \(K(x)\) on a fixed geometric component carrying a generic sequence. Write \(L=K(x,u)\). All functions considered here are defined over \(\mathbb Q\) and are evaluated at the rational points of our sequence. The following uses two conclusions of the [independent-base argument](../height/fresh.md).

* Every nonconstant rational function in \(K(x)\) has logarithmic height bounded below by a positive multiple of \(H\) eventually on any generic subsequence.
* \(u\) cannot be a rational function of \(x\) over an algebraic extension of \(K\).

In applications with only a qualitative exclusion of height \(o(H)\) on every subsequence, the first statement follows by extraction. The rational-function exclusion treats the actual real greedy approximation as well as exact square hits.

## A differential field lemma

**Theorem.** If \(K\) is relatively algebraically closed in \(L\), the only functions of \(L\) of height \(o(H)\) along any generic sequence are rational constants. This holds in particular for prime degree \([L:K(x)]\) or more generally when the extension has no proper intermediate field. Indeed any \(a\in L\) algebraic over \(K\) but outside \(K\) would give \(K(x)\subsetneq K(a)(x)\subseteq L\), forcing \(L=K(a)(x)\) in those cases, contrary to the second base conclusion.

**Proof.** Let \(E=\{f\in L:h(f(P))=o(H)\}\). The height inequalities for sums, products and inverses make \(E\) a field. The unique extension \(\partial\) of \(d/dx\) over \(K\) to \(L\) has constant field \(K\). Indeed any transcendental \(a\) over \(K\) with \(\partial a=0\) would make \(L\) algebraic separable over a field annihilated by \(\partial\). We have \(E\cap K=\mathbb Q\) by the first base conclusion.

We claim \(\partial E\subseteq E\). For nonzero \(f\in E\), include \(f\) in the graph in [the affine lemma](saturation.md) and include its poles in the reduced boundary. The counting cost of these poles is at most \(h(f(P))+O(1)=o(H)\). The two estimates there labelled (B) still hold for the same form \(\eta\). At finite places where \(f(P)\) is integral replace the last \(dx\) by \(df\). Where \(|f(P)|_p>1\) use \(df/f\) on the chart \(1/f\) finite and near its zero. The logarithmic pole is supported in the boundary there. Hence, at good primes,
\[
      |\partial f(P)|_p\le \max(1,|f(P)|_p)\|\eta(P)\|_p^{-1}.
\]
Bad places add bounded constants by compactness in the indicated charts, using \(|1/f|_p\le1/p\) on the latter. At the real place use the bounded \(c\)-coordinates, replacing \(dc_t\) by \(df\) or \(df/f\) according as \(|f|\le1\) or \(|f|>1\). This bounds \(|\partial_{c_t} f(P)|\) by \(z^{o(1)}\max(1,|f(P)|)\). Here \(\partial f=(1+1/(r_t x^2))\partial_{c_t} f\) because \(x\) is the last independent variable. Together these bounds prove \(h(\partial f(P))=o(H)\), including the trivial zero case.

If \(f\in E\setminus\mathbb Q\) then \(f\) is transcendental over \(K\), so \(L/K(f)\) is finite. The fields \(E,K\) are linearly disjoint over \(\mathbb Q\). Otherwise choose a shortest relation over \(E\) among \(\mathbb Q\)-independent members of \(K\), dividing by one coefficient to make it 1. Differentiating gives a shorter relation unless every coefficient is in \(E\cap K\), likewise impossible. Now \(L/KE\) is finite separable. The normalized trace \(g=\operatorname{Tr}_{L/KE}(x)/[L:KE]\) satisfies \(\partial g=1\) because the extended derivation commutes with the embeddings over the differential field \(KE\). The compositum \(KE\) is purely transcendental over \(E\) in the earlier variables, by linear disjointness. Specialize these variables in the rational expression for \(g\) to rational constants avoiding its nonzero denominator. This is possible over the infinite subfield \(\mathbb Q\). Since the variables are constants for \(\partial\), specialization commutes with differentiating that expression. We obtain \(g_0\in E\) with \(\partial g_0=1\). Then \(g_0=x+a\) with \(a\in K\), a nonconstant element of \(E\cap K(x)\), contradicting the first base conclusion. ∎

## A discriminant obstruction in any degree

Let \(v\in L\) generate \(L/K(x)\) of degree \(d>1\), and suppose \(v\) is integral over the independent polynomial ring \(A=\mathbb Q[z,x_1,\ldots,x_t]\). Its monic minimal polynomial \(F(Y)\) has coefficients in \(A\) by normality. Such a generator can be obtained by clearing the leading coefficient of a polynomial generator, though this scaling may introduce repeated discriminant factors. Write
\[
       \Delta=\operatorname{disc}(F)=C\prod_P P^{e_P}
\]
with \(C\in\mathbb Q^\times\), distinct primitive irreducible integral polynomials \(P\), exponents positive. If the selected coordinate itself is integer-valued, the same derivative estimate below applies even to a primitive nonmonic equation satisfied by it. Assume the fresh-prime estimate of [the independent-base proof](../height/fresh.md) for this finite list. In the following form it says that, away from \(z-1,z+1\), each \(P(P_0)\) at a point \(P_0\) has a set of primes of *simple* valuation, not dividing any other member of the list, with total log weight \(\log|P(P_0)|-o(H)\). A finite set of additional primes may be removed without changing that estimate.

Then
\[
 2h(F'(v)(P_0))\le
      \sum_{P:\ e_P>1\ {\rm or}\ P=z\pm1} e_P\log|P(P_0)|+o(H).       \tag{1}
\]
At every good prime the specialization of the monic polynomial is integral. Its rational root is integral there and synthetic division gives \(F(Y)=(Y-v)G(Y)\) with integral coefficients at that prime. Thus \(\Delta=G(v)^2\operatorname{disc}(G)=F'(v)^2\operatorname{disc}(G)\). For a nonmonic integral equation and an integral root, synthetic division is still integral and the product discriminant identity is identical. At a prime with valuation one in the discriminant the derivative is a unit. At bad primes a single fixed rational scaling of \(v\) makes every specialized monic polynomial integral, so one has the same bound up to \(O(1)\) and the derivative has bounded denominator. The total log of the specialized discriminant equals \(\sum e_P\log|P(P_0)|+O(1)\). Removing the fresh simple primes proves (1). Nonvanishing is ensured eventually by genericity and separability.

When \(K\) is relatively algebraically closed in \(L\), a squarefree polynomial discriminant with neither marked factor is therefore impossible. Indeed \(F'(v)\) has height \(o(H)\), hence is constant by the theorem. But \(F'-c\) is a nonzero polynomial of degree \(d-1\) for any constant \(c\), so cannot vanish at \(v\). In a depressed cubic \(F(Y)=Y^3+AY+B\), the identity is
\[
 -4A^3-27B^2=(-3v^2-4A)(3v^2+A)^2 .
\]
In particular a primitive cubic candidate must have a repeated factor or a marked factor in the discriminant of **every** such monic integral presentation. This argument does not prove that a cubic extension admits any presentation with a squarefree discriminant. A repeated factor due only to an index can also defeat (1).

## A complementary binary cubic test

Take any separable irreducible homogeneous cubic \(\Phi(U,V)\) over the independent base field written with coefficients in \(\mathbb Z[z,x_1,\ldots,x_t]\), representing a projective coordinate of the cover. Let \(M(P_0)\) be the maximum absolute specialized coefficient. Suppose the selected specialization has primitive integral root \([r:s]\), and put \(B_0=\max(|r|,|s|)\). Write its polynomial discriminant as above. Then
\[
   \sum_{P:\ e_P=1,\ P\ne z\pm1}\log|P(P_0)|
                  \le 2\log M(P_0)-2\log B_0+o(H).                \tag{2}
\]
Indeed Gauss's lemma gives \(\Phi=(sU-rV)\Psi\) over \(\mathbb Z\) on specialization. The product discriminant identity gives \(\Delta=\Psi(r,s)^2\operatorname{disc}(\Psi)\). All the unmarked simple fresh primes must therefore divide \(\operatorname{disc}(\Psi)\). The coefficient norm of the quadratic is \(O(M(P_0)/B_0)\), by compactness of the two unit spheres of coefficients and the absence of zero divisors. Its discriminant is \(O((M(P_0)/B_0)^2)\), proving (2). In particular when \(B_0\) is the actual integral next root height the estimate gains \(2\log u\) against twice the coefficient height. This is only a necessary condition. It leaves cases of small discriminant compared with the coefficient size, or with dominant marked and repeated factors.

## A quantitative obstruction for every cubic in the next integer root

Write \(U=9(3/2)^t\) and let \(F(Y)\) be any irreducible polynomial of degree three for \(u\) over the base, with polynomial coefficients in \(\mathbb Z[z,x_1,\ldots,x_t]\) and nonzero leading coefficient of weight \(A\). It need not be monic. Then
\[
 \boxed{\displaystyle
       \sum_{P:\ e_P>1}e_P w(P)\ \ge\ 2A+4U-2.}                    \tag{3}
\]
In particular **no cubic with squarefree polynomial discriminant works**, even if it has marked factors. This test uses the actual integral root and the fresh-prime theorem. It does not require controlling the small-function field.

Indeed the archimedean valuation of the [independent-base proof](../height/fresh.md) has value group contained in \(\Gamma=2^{1-t}\mathbb Z\) on \(K(x)\), while \(u\) has weight \(U\notin\Gamma\) and \(2U\in\Gamma\). The valuation on \(L\) is taken along the actual generic specialization, after extracting a subsequence for all fixed functions. Write \(F=\sum_{i=0}^3 F_iY^i\). The largest weight among \(F_i u^i\) must be attained at least twice by the sum equation. Equal weights require equal parity of \(i\), and each parity has only two indices. Thus exactly two terms \(i<j\) attain the maximum \(M\). In
\[
                uF'(u)-iF(u)=\sum_{k=0}^3 (k-i)F_k u^k
\]
only the term at \(j\) retains weight \(M\), so \(F'(u)\) has weight \(M-U\ge A+2U\). The nonsingular root derivative is an integer at every specialization. Its square divides the discriminant by the product identity even for nonmonic equations. Consequently (1) applies with this lower bound, and at most two units of weight can come from simple marked factors \(z\pm1\). This proves (3). The required large repeated part could still come from the index of the chosen generator or from a nontrivial branch divisor. No bound excluding those possibilities is inferred.

## Even degree when a whole completion is algebraic

Assume in addition that the entire remaining suffix \(y_1=u,y_2,\ldots,y_h\) has fixed length and is algebraic over \(K(x)\) on our generic component. Let \(M=K(x,y_1,\ldots,y_h)\). Then
\[
             r_t-x^{-2}=\sum_{j=1}^h y_j^{-2}
\]
in \(M\), and **\([M:K(x)]\) is even**. This parity assertion is purely algebraic. Order \(K\) so \(r_t>0\), which is possible by taking large transcendental real \(z\) and then successively large algebraically independent real values for the earlier \(x_i\). Extend the ordering to \(K(x)\) with \(x\) positive and sufficiently small to make \(r_t-x^{-2}<0\). An odd-degree extension would admit a real embedding over this ordering by taking a real root of a primitive element's odd-degree polynomial. The sum of squares forbids it.

More locally choose any horizontal prime factor of \(r_t x^2-1\) over \(K\). Its residue field embeds in a real closure of that ordering on \(K\). The order of \(r_t-x^{-2}\) there is one. At every place above it of odd ramification index, the residue field extension must have even degree. Otherwise that residue field is formally real. A sum of squares in the discrete valuation field would then have even order, by dividing by the square of a uniformizer power to make the least valuation of the summands zero and reducing. This contradicts the odd order of the left side. By [the simple-prime argument](../height/fresh.md) under truncated Vojta, there must be at least one branch of index one at this horizontal divisor on the full finite cover. Thus it must have even residue degree. Since the first successor has degree at least three under the same hypothesis, a whole finite algebraic completion requires degree at least four. If the first successor has degree three the full degree is a multiple of six. This leaves open suffixes with further transcendental coordinates and lengths varying with the input.
