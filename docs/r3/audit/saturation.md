# Saturating the logarithmic canonical height with an affine chart

This is a paper argument using the external [bounded-degree truncated Vojta statement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292). We use only rational points on fixed varieties. No exceptional set is assumed empty.

## A local form comparison

Suppose \(z\to+\infty\) is an integer, and
\[
 \log\operatorname{rad}(z^2-1)\le(1+o(1))\log z .
\]
Let \(x_1,\ldots,x_t\) be positive integers bounded by a fixed power of \(z\) on a sequence. Suppose \(z,x_1,\ldots,x_t\) are algebraically independent **as functions on the Zariski closure**, meaning that the displayed sequence of tuples is generic in affine space. Additional integer coordinates \(u_1,\ldots,u_l\), also polynomially bounded, may be included, subject to being algebraic over those functions. Work on a fixed irreducible closure of the augmented tuple on which the sequence is generic. Here and below generic means eventually outside any given proper closed subset. A dense sequence with \(z\to\infty\) admits such a subsequence by countability and diagonal selection. Rational points on an irreducible geometric closure make the component Galois invariant, so we can work over \(\mathbb Q\).

For nonzero rational functions \(r_i\) of \(z,x_1,\ldots,x_{i-1}\), suppose at the points
\[
  x_i^{-2}\le r_i <(x_i-1)^{-2},\qquad x_i\ge 2.
\]
These functions may in particular be \(r_1=R(z)\) and \(r_i=R(z)-\sum_{j<i}x_j^{-2}\). Write
\[
 c_i=x_i-\frac1{r_i x_i},\qquad 0\le c_i<2,\qquad
 J=\prod_{i=1}^t\left(1+\frac1{r_i x_i^2}\right)\in[1,2^t].
\]
The Jacobian from \(x\) to \(c\) with \(z\) fixed is triangular of determinant \(J\). In particular \(z,c_1,\ldots,c_t\) are also algebraically independent in the function field.

**Lemma.** On this sequence the following hold.

1. For every nonzero polynomial \(F\) in \(t\) variables with fixed algebraic coefficients, \(|F(c_1,\ldots,c_t)|\ge z^{-o(1)}\) at the chosen complex embedding.
2. For each included integer coordinate \(u\), the rational values of the function-field derivatives \(\partial u/\partial x_i\) have denominators \(z^{o(1)}\). This also holds for \((z^2-1)\partial u/\partial z\) with the \(x_i\) held fixed.
3. For any fixed rational function \(v\) on the augmented closure that stays bounded at the real place, both \(\partial v/\partial c_i\) and \(z\partial v/\partial z\) with other \(c\)'s fixed are \(O(z^{o(1)})\) at the real place. In particular this applies to the next bounded greedy defect, even when its integer root is algebraic over the earlier coordinates.

All derivatives refer to the separable function field extension in characteristic zero. They are evaluated only where defined.

**Proof.** Take a smooth projective resolution \(X\) of the graph in a product of projective lines of all coordinates, the \(c_i\), and any further fixed rational functions needed for the argument. Take
\[
  D=\left(\{z=\pm1,\infty\}\ \cup\
                 \bigcup_i\{x_i=\infty\}\ \cup\
                 \bigcup_j\{u_j=\infty\}\right)_{\rm red}
\]
on this resolution, made simple normal crossings by log resolution. The poles of \(c_i\) do not have to be in \(D\). Extra graph factors below do not change this definition. All these maps are morphisms on \(X\). Work on the fixed open over which the original projection is an isomorphism. The lifts are rational. Their heights for the pullback of the ample product bundle, a big line bundle, are \(O(\log z)\) because all the rational functions are fixed and the original coordinates are polynomially bounded.

For the count use a proper model carrying the coordinate projections, dropping finitely many bad primes. The reduction of any integral \(z,x_i,u_j\) is finite in each of the corresponding projective lines. Contact with \(D\) requires \(z\equiv\pm1\) away from the bad primes, by closedness of the union of these inverse images. Vojta with relative degree one gives
\[
                 h_{K_X+D}\le\log z+o(\log z).                   \tag{A}
\]
Indeed for each \(\epsilon>0\) the exceptional set is fixed and proper, and the rational discriminant term is zero.

Use the same nonzero rational top form at every place,
\[
  \eta=\frac{dz}{z^2-1}\wedge dx_1\wedge\cdots\wedge dx_t
   =\frac{z}{(z^2-1)J}\,\frac{dz}{z}\wedge dc_1\wedge\cdots\wedge dc_t .
\]
The height on the left of (A) is \(-\sum_v\log\|\eta(P)\|_v+O(1)\) for model norms and any fixed continuous archimedean metric on \(K_X+D\). This uses a common nonzero fibre vector and the product formula. The form need only be regular on the local charts used at each place.

At all finite places \(\eta\) is a regular section of \(K_X+D\) on the open where \(z,x_i,u_j\) are finite. Indeed \(dz/(z^2-1)=\tfrac12d\log((z-1)/(z+1))\) has at most logarithmic poles, and the integer-coordinate differentials are regular there. The same is true if \(dx_i\) is replaced by \(du\) or \(dz/(z^2-1)\) by \(du\). At good primes each of these sections has norm at most 1. To see uniformity, all these finitely many sections on that open extend over the same open of a model after removing finitely many primes, by clearing denominators on a finite affine cover. At each remaining bad prime, the inverse image of the product of the finite integral coordinate balls is compact in \(X(\mathbb Q_p)\) and lies inside the indicated open. Their norms are therefore bounded by a fixed constant.

At the real place \(dz/z\) is logarithmic near \(z=\infty\) and each \(dc_i\) is regular wherever \(c_i\) is finite. The inverse image of \(1/z\in[0,1/2]\) and \(c_i\in[0,2]\) is compact in that chart. Thus \(\|\eta(P)\|_\infty\ll 1/z\), by the second formula for \(\eta\). The same bound holds if one replaces \(dc_i\) or \(dz/z\) by \(dv\) there, including the scalar \(z/((z^2-1)J)\), after adjoining \(v\) to the graph and restricting to its bounded range.

Combining (A) with these local estimates yields
\[
 \|\eta(P)\|_\infty\ge z^{-1-o(1)},\qquad
             \sum_{p<\infty}\log^+\|\eta(P)\|_p^{-1}=o(\log z).
                                                                    \tag{B}
\]
Ratios of the indicated replacement forms to \(\eta\) give statements 2 and 3. In statement 2 the denominator of a rational is the product of the local maxima with 1. In particular a small value of a basis Jacobian is accounted for in (B), including at primes of ramification.

To prove statement 1 it suffices to treat rational \(F\), by taking the product of conjugates and bounding all other factors on the compact box. Include \(F(c)\) and the rational map \(W=zF(c)\) to projective lines in the graph before resolving. Set \(a=1/z\). On the compact part where \(|W|\le1\) we have
\[
             d\log z\wedge dF = a\,d\log z\wedge dW.
\]
On the other compact part, write \(a=F V,\ V=1/W,\ |V|\le1\). Both \(F,V\) are regular there, and their zeros lie above \(z=\infty\), hence in \(D\). Consequently
\[
             d\log z\wedge dF = F\,d\log F\wedge d\log V .
\]
The logarithmic forms after removing the scalar are locally regular in the logarithmic cotangent sheaf of the resolved pair. Wedging with all \(dc_j\) except \(dc_i\), using (B) and the bounded Jacobian, proves
\[
      |F_i(c)|\ll z^{o(1)}\max(1/z,|F(c)|),\qquad F_i=\partial_i F.
\]
If \(|F(c)|\le z^{-\delta}\) on an infinite subsequence for some \(\delta>0\), iteration through a fixed list of partial derivatives ending in a nonzero constant contradicts this estimate. Each derivative may use its own fixed graph, or all may be included at once. This proves the lemma. ∎

In particular the critical approximation at a greedy step has been encoded by a bounded **rational** coordinate, with no appeal to Puiseux expansions or numerical evidence. The affine integral chart at finite places is important here. Replacing every integer-coordinate zero by a boundary component would add its radical and lose the exact budget in (A).

## A second compactification and the fresh-prime conclusion

Take \(r_1=R(z)\) rational of fixed positive degree, \(r_{i+1}=r_i-x_i^{-2}\). Suppose \(z,x_1,\ldots,x_t\) are still algebraically independent on the closure. Set
\[
 Q_i=r_i x_i^2=A_i/B_i>1,\quad D_i=A_i-B_i,\qquad
 r_{i+1}=D_i/(B_i x_i^2)
\]
where \((A_i,B_i)=1\). This assertion concerns strictly positive outgoing remainders. Independence excludes equality \(Q_i=1\) on a generic sequence. Let \(P_0\) consist of the prime divisors of the specialized primitive polynomials at all finite marks in
\(D_0=\{\infty,\pm1\}\cup\operatorname{supp}(\operatorname{div}R)\), and the fixed primes of the rational leading constants, denominators and bad reduction. Here a conjugate set of marks uses its one primitive irreducible polynomial. At step \(i\) append the primes of \(x_i\), then those of \(D_i\) to the list of primes seen. Write \(\operatorname{rad}_{\rm new}\) for the product of primes first seen at that instant.

**Proposition.** For each \(1\le i\le t\) the three quantities
\[
 \log \frac{x_i}{\operatorname{rad}_{\rm new}x_i},\qquad
 \log \frac{D_i}{\operatorname{rad}_{\rm new}D_i},\qquad
 \log\frac{Q_i}{Q_i-1}-\log x_i
\]
are \(o(\log z)\).

Indeed \(z,Q_1,\ldots,Q_t\) are independent by the triangular construction. On \((\mathbb P^1)^{t+1}\) take the reduced boundary \(D_0\) on the base and marks \(0,1,\infty\) on each further factor. With \(m=\#D_0\) the log canonical height is
\[
              (m-2)\log z+\sum_i h(Q_i)+O(1).
\]
The base contacts cost at most \((m-2)\log z+o(\log z)\), since the two marks \(\pm1\) together cost at most \(\log z+o(\log z)\), infinity costs zero, and each further conjugate set costs its degree times \(\log z+O(1)\), with the \(O(1)\) outside the logarithm. All further contacts are supported on the primes of \(x_i,D_i\) and the earlier list by the recursion. At every step \(0<Q_i-1<4/x_i\), so that
\[
 \log\operatorname{rad}_{\rm new} x_i
       +\log\operatorname{rad}_{\rm new} D_i
     \le\log x_i+\log D_i\le h(Q_i)+\log4.
\]
Vojta leaves only \(o(\log z)\) slack in the whole upper bound, forcing the three conclusions individually. Finite supports introduced for constants that are not actual boundary contacts change the total by \(O(1)\) only.

Writing \(r_i=a_i/b_i\) reduced, cancellation in \(B_i=b_i/(b_i,x_i^2)\) costs \(o(\log z)\) in logarithm. As \(D_i\) is coprime to \(B_i\), the same is true in \(b_{i+1}=B_i x_i^2/(D_i,x_i^2)\). Thus
\[
       \log b_{i+1}=\log b_i+2\log x_i+o(\log z),\qquad
       \log x_{i+1}=\tfrac32\log x_i+o(\log z).
\]
The latter follows from \(r_{i+1}=(Q_i-1)/x_i^2\) and applies to the next ordinary root whether or not that root is algebraically dependent.

## A relative version of the differential bound

Let an additional fixed-length terminal suffix \(y_1,\ldots,y_h\) have sum \(r_{t+1}=a/b\), with \(L=\operatorname{lcm}(y_j)\). Work along a generic sequence on a fixed irreducible closure. The following uses the saturated base \(z,Q_1,\ldots,Q_t\), and also works with \(t=0\). Use the same base marks as in the proposition and marks \(0,\infty\) on the \(y_j\). Resolve all coordinate maps and take the reduced inverse boundary. The top logarithmic forms obtained by taking one base log form from each factor and all maximal relative wedges of \(d\log y_j\) are sections of \(K+D\). In a common trivialization the vector of their values is the tensor product of the base section vectors and the Plücker vector of the **relative** differentials over the base. This follows by extending a basis of the base differential space to a basis of the full differential space. All absolute terms in the \(d\log y_j\) supported on base directions disappear on wedging. Over a fixed splitting field the forms \(d\log(u-\alpha)\) as \(\alpha\) runs through the finite marks span the complete degree-\((m-2)\) system on a projective line with \(m\) marks including infinity, by partial fractions. The absolute projective height of the tensor product therefore equals
\[
     (m-2)\log z+\sum_i h(Q_i)+h_{\rm rel}+O(1).
\]
The archimedean and finite norm comparison of [Gauss](../../r2/polynomial/gauss.md) applies to these sections. Every prime dividing \(b\) is already accounted for in the base upper bound by the recursive support estimate. Outside fixed primes the base count can be overestimated by the entire union of the lists in the proposition. Their total cost is at most the first two terms of the last display plus \(o(\log z)\). Hence the remaining loss satisfies
\[
 h_{\rm rel}\le\log\operatorname{rad}\!\left(\prod_{p\mid L,\ p\nmid b}p\right)
          +o(\log y_h+\log z)
       \le \log L-\tfrac12\log b+o(\log y_h+\log z).
\]
The last step uses \(b\mid L^2\). The whole [exchange estimate](../../r2/polynomial/gauss.md) applies with \(h_{\rm rel}\) in place of the absolute log Gauss height and coefficients \(y_j^{-2}\) alone, since \(dr_{t+1}=0\) in the relative differential space. For example, if the first \(h-1\) suffix roots are relatively independent, then the lone relation gives \(h_{\rm rel}=2\log(L/y_1)\), since its coefficients represent the dual Plücker point. Thus \( \log L\le2\log y_1-\tfrac12\log b+o(\log y_h+\log z)\). Together with \(\log L\ge\tfrac12\log b\), this is impossible if \(b\ge y_1^{2+\delta}\), \(\log z=O(\log y_1)\) and \(\log y_h=O(\log y_1)\), for fixed \(\delta>0\).
