# Simple prime divisors and an obstruction to algebraic successors

This note uses the external [truncated height inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292) through the [affine saturation lemma](../audit/saturation.md) and two more applications on fixed resolutions. The new point is to control **every fixed polynomial on the independent base**. All assertions here are paper deductions.

## Statement

Use the [singular family after departure](../audit/departure.md). Write \(H=\log z\), let \(x_1=w,\ldots,x_t\) be a fixed number of successive roots beginning at \(R(z)\), and assume the tuples
\[
                 (z,x_1,\ldots,x_t)
\]
are generic in affine space along an infinite subsequence, with \(t\ge1\). Generic means eventually outside each fixed proper algebraic subset. This holds for \(t=1\) on every subsequence. Put \(K=\mathbb Q(z,x_1,\ldots,x_t)\) for the abstract base function field and \(K_-=\mathbb Q(z,x_1,\ldots,x_{t-1})\). A coordinate after \(x_t\) exists eventually because equality \(r_t x_t^2=1\) would be a proper algebraic condition. Write \(u\) for that next root.

**Theorem.** For weight notation pass to any subsequence on which normalized log magnitudes converge as explained below. All small-error conclusions and the lower bound on weights hold on every such extraction, hence the estimates involving actual logarithms hold without extraction.

1. For each nonconstant rational-coefficient polynomial \(P\) in the base coordinates,
\[
 \log |P(z,x_1,\ldots,x_t)|=(w(P)+o(1))H,\qquad w(P)>0.
\]
If \(P,Q\) are relatively prime integer polynomials, their evaluated gcd has log \(o(H)\). If \(P\) is irreducible over \(\mathbb Q\) and different up to scalars from \(z\pm1\), its simple prime divisors avoiding **any fixed finite list** of polynomials coprime to \(P\) have total log \((w(P)+o(1))H\). Hence every nonconstant rational function of the independent coordinates has positive normalized height.
2. Suppose \(u\) is algebraic over the base on a fixed irreducible generic closure. The same conclusions below hold for a rational-valued coordinate within \(z^{o(1)}\) of \(r_{t+1}^{-1/2}\). Let \(L\) be the function field obtained by adjoining the coordinate. After algebraic extension of the earlier field \(K_-\), the coordinate is **not rational in \(x_t\)**, on the component corresponding to the sequence.
3. Above each irreducible affine prime divisor \(P\) of the base except \(z=\pm1\), there is some place in \(L\) of ramification index one. In particular the cover is not Galois, even geometrically over \(\overline{\mathbb Q}\). The first dependent successor must have degree at least three. The assertion about ramification also applies to any intermediate subfield. In fact there is no nontrivial intermediate Galois cover after extending the number constants, except possibly a cover pulled back from \(z\), as detailed below.

A single unramified branch does not make a cover unramified at all points above the divisor. This distinction is essential.

## Archimedean weights

For \(1\le i\le t\) let \(c_i=x_i-1/(r_i x_i)\). By [affine saturation](../audit/saturation.md), \(c_i\) are bounded and every nonzero polynomial in them over \(\overline{\mathbb Q}\) has absolute value \(\ge z^{-o(1)}\). Use a subsequence on which normalized logarithmic absolute values of the countably many fixed nonzero rational functions under consideration converge. Their magnitudes and inverses are at most polynomial in \(z\) by the height bounds. Thus
\[
             v(f)=-\lim \log |f|/H
\]
is a valuation. This follows from multiplicativity and the triangle inequality with an additive \(\log2/H\) loss. Nonzero rational functions are eventually defined and nonzero by genericity. Constants have value zero. Extension by algebraic coordinates evaluated at a chosen embedding works after further subsequences using the same bounds for fixed finite extensions and the product formula. Equivalently, use algebraic extensions of this valued function field with the specific real square roots indicated below. Write bars for residues of valuation-zero elements. The \(\bar c_i\) are algebraically independent over \(\overline{\mathbb Q}\).

The field \(\mathbb Q(z,x_1,\ldots,x_j)\) is finite over \(\mathbb Q(z,c_1,\ldots,c_j)\) by the quadratic equations \(x_i^2-c_i x_i-1/r_i=0\). Consequently its residue field is algebraic over \(\mathbb Q(\bar c_1,\ldots,\bar c_j)\), by the elementary finite-extension inequality for residue fields. On \(\mathbb Q(z,c_1,\ldots,c_j)\) this residue statement follows just by taking leading powers of \(z\).

Put \(\lambda_i=r_i^{-1/2}\) with positive real values. Then
\[
 x_i-\lambda_i=\frac{c_i}{1+\lambda_i/x_i},\qquad
 \lambda_{i+1}^2=x_i^2(x_i-c_i)/c_i .
\]
The first difference has value zero and residue \(\bar c_i/2\). Also \(-v(\lambda_i)=-v(x_i)=w_i=9(3/2)^{i-1}\). The initial leading coefficient of \(x_1/z^9\) is \(16\sqrt2\). These facts follow from the formula for \(R\), then induction. The value group on the field of the first \(j\ge1\) roots is contained in \(2^{1-j}\mathbb Z\). For the first root, \(\lambda_1\) has a Laurent expansion at infinity in integral powers of \(z^{-1}\) with coefficients in \(\mathbb Q(\sqrt2)\). Adjoining \(x_1-\lambda_1\) does not enlarge the value group, because its residue is transcendental over that coefficient field. At each later step adjoining \(\lambda_i\) can enlarge the group by index at most two, and adjoining \(x_i-\lambda_i\) again does not enlarge it by residue transcendence. In using this argument we may retain all preceding \(\lambda_j\).

We prove positive polynomial weight \(w=-v\) by induction. Start with \(z\). Expand a polynomial of degree \(m>0\) in \(x_i\) around \(\lambda_i\), with coefficients in the preceding field extended by \(\lambda_i\). Its weight is the maximum of the coefficient weights, by residue transcendence of \(x_i-\lambda_i\). A nonconstant leading coefficient in the original polynomial already has positive weight by induction. If the leading coefficient is a nonzero rational \(a\), the next coefficient in the shifted polynomial is \(ma\lambda_i+B\) with \(B\) a rational polynomial in the earlier coordinates. Its weight is positive. For \(i\ge2\), \(w_i\) is outside the preceding value group, so the leading terms cannot cancel. For \(i=1\) a rational polynomial cannot cancel the irrational leading coefficient of \(\lambda_1\). For the weight conclusion it suffices to use the positive uniform lower bound \(2^{1-t}\) on any subsequence.

Now take \(x=x_t\) and \(c=c_t\). Enlarge the earlier field by any finite algebraic extension and also by \(\lambda_t,\sqrt{\lambda_t}\). Call the resulting field \(B\). Its residue field \(b_0\) is algebraic over the field of earlier residues. Since \(x-\lambda_t\) has transcendental residue \(\bar c/2\), the residue field of \(B(x)\) is exactly \(b_0(\bar c)\), by expansion of rational functions in that one variable. But a proposed approximation \(u\) has
\[
             \overline{(u/\lambda_t^{3/2})^2}=1/\bar c,
\]
a nonsquare in \(b_0(\bar c)\) by its order at \(\bar c=0\). This proves part 2. It also shows directly why replacing an algebraic value by a rational function of the last independent variable would lose information.

## Gcd and simple-prime estimates

For coprime integer polynomials \(P,Q\) take a fixed projective resolution of the base, also principalizing the ideal \((P,Q)\) over the finite affine chart. Include the graph coordinates used in [the saturation lemma](../audit/saturation.md). Use boundary \(D\) supported over infinity and \(z=\pm1\) as there. On the affine part the original logarithmic volume form is
\[
                 \eta=\frac{dz}{z^2-1}\wedge dx_1\wedge\cdots\wedge dx_t .
\]
Its pullback vanishes, as a section of \(K+D\), along every divisor over the common zero set. Indeed the center has codimension at least two. Away from \(z=\pm1\) this is the ordinary Jacobian vanishing since the divisor maps to dimension at most \(t-1\). Above \(z=\pm1\) the residue of the pulled back form is a scalar multiple of the pullback of \(dx_1\wedge\cdots\wedge dx_t\), again zero by dimension. Equivalently in a local parameter \(s\), \(d\log(z\mp1)=e\,ds/s+d\log(\mathrm{unit})\). This proves the needed strict vanishing even over the marked hyperplanes.

Thus on this chart the effective divisor of the principalized ideal is bounded above by a fixed multiple of the zero divisor of \(\eta\) in the logarithmic line bundle. The local inequality
\[
       \sum_{p<\infty}\min(v_p(P),v_p(Q))\log p
          \ \le\ C\sum_{p<\infty}\log^+\|\eta\|_p^{-1}+O(1)=o(H)
\]
follows from affine saturation (B). Here polynomial notation at places denotes the evaluation. For the local comparison, spread out the divisors and inequality on the affine open outside finitely many primes. At bad primes their model norms differ by bounded factors on the inverse image of the compact integral-coordinate balls. This controls high powers even at fixed primes. Dividing a rational function into coprime numerator and denominator now gives its normalized projective height as the maximum of the two weights, which is positive unless constant.

For an irreducible \(P\) other than a marked hyperplane, choose the resolution carrying the map \(P\) to the projective line, with the strict transform \(D_P\) of its zero divisor and \(D\) jointly simple normal crossings. Over the affine chart the total divisor of \(P=0\) differs from \(D_P\) only on exceptional divisors centered in codimension at least two. Their evaluated finite contributions are \(o(H)\) by the same vanishing argument. Hence
\[
             h_{D_P}\ \ge\ \log |P|-o(H).
\]
Indeed the affine finite contributions to the total divisor sum to \(\log|P|\) for an integer value. The archimedean contribution for the effective strict transform is bounded below. Also \(h_{K+D}\ge H-o(H)\) by the same volume form. Apply truncated Vojta on this resolution with enlarged boundary \(D+D_P\). The extra truncated count is at most \(\log\operatorname{rad}|P|+O(1)\) by compatibility of the projections outside finitely many places. This gives
\[
 \log|P|-\log\operatorname{rad}|P|=o(H).
\]
Prime divisors of exponent at least two contribute at most twice this loss to \(\log|P|\). Those also meeting one of the forbidden polynomials cost \(o(H)\) at simple primes by the gcd estimate. This proves part 1.

## The finite-cover test

Normalize the affine base in \(L\), which gives a finite cover. The evaluated generic rational lifts land in this normalization on a fixed dense open, since they come from the same function field. At good finite places they extend over the local ring by finiteness and the integrality of the base coordinates. This does not require integrality of a particular generator of \(L\).

Suppose every place above an affine irreducible \(P\ne z\pm1\) has ramification index at least two. Over a nonempty open subset of the divisor, the normalization is regular along its inverse image, the components of that inverse image are disjoint, and locally the pullback of \(P\) is a unit times a power of a local equation of the component, with exponent at least two. This follows at the generic points from normality in codimension one. Removing the images of the proper bad closed subsets is legitimate because the map is finite. These statements and local equations hold outside a finite set of primes by spreading out a finite cover of this open. The deleted part of the divisor is contained in the common zero set with some fixed auxiliary polynomial coprime to \(P\). Part 1 gives primes where \(v_p(P)=1\) avoiding all these exclusions. This contradicts the local power identity at the rational lift. This proves part 3, including its application to intermediate fields with rational lifts.

For geometric components, constant extension does not change a ramification index at a characteristic-zero prime divisor. The field is regular over \(\mathbb Q\) by geometric irreducibility of the closure, or by the generic rational points. For any geometric base divisor choose its irreducible equation over \(\mathbb Q\) by taking conjugates. If all sheets over one component ramify, Galois conjugacy gives that failure over all components. The same simple-prime argument applies. For an intermediate cover defined only over a number field one may instead use the geometric statement for the full field and restriction of its unramified sheet to that subcover.

A geometric Galois cover would have equal ramification indices above each such divisor. In particular after extending \(K_-\) to an algebraic closure, every component of the cover in the \(x_t\)-direction would be unramified at all finite points: the closures of those points on the affine base are horizontal prime divisors. Here one uses the equality of indices **before** extending \(K_-\), then ordinary separable constant base change for curves. A connected finite cover of a projective line in characteristic zero unramified away from infinity has degree one, since total ramification is at most the degree minus one whereas Riemann–Hurwitz requires at least twice that number. This contradicts part 2 for the full field. For intermediate geometric Galois covers, the same horizontal argument can be applied successively in \(x_t,\ldots,x_1\). At each step geometric degree one in the last variable means the field is a constant extension in that variable, by passing to the relative algebraic closure of the earlier field. Ramification in the earlier variables persists under adding a transcendental variable. What remains could only be a cover from \(z\) ramified above \(1,-1,\infty\).

## What the argument actually proves

In the first nontrivial case \(t=1\) it rules out a fixed rational, quadratic, or Galois prescription of the next root from \((z,w)\) on **any infinite subsequence**. Thus an equation of degree one or two in the new root with fixed polynomial coefficients and nonzero leading coefficient cannot occur infinitely often. For a fixed family of equations, one first passes to an irreducible component with a generic subsequence. Projection to the base stays dominant. The result also rules out a tower of quadratic extensions over the base if **all intermediate fields have rational lifts** and a nontrivial extension first occurs in the last variable, by applying the same simple-prime argument to the first such quadratic step. This proviso is needed. A formula in radicals with auxiliary algebraic values need not supply rational lifts of the intermediate fields.

Full ramification is essential. A degree-three cover with a transposition at a finite branch point has another sheet of index one. Nor is generic independence for every fixed forward prefix enough to exclude termination after lengths going to infinity. The [rank argument](../core/rank.md) addresses the latter end of the word.
