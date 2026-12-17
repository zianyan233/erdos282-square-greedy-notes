# No first algebraic approximation at any fixed depth

This is a paper deduction from the same [bounded-degree truncated Vojta statement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292) as the [saturation](saturation.md), [simple-prime](../height/fresh.md), and [small-function](../core/descent.md) arguments. The additional geometric inputs here are classical published results on stable curves and positivity of relative canonical bundles. There is no assertion of a Lean verification of these steps.

## Result

Use the singular family, \(z,x_1,\dots\) after [departure](departure.md), and \(H=\log z\). For every fixed \(j\ge1\), the root \(x_j\) exists for all sufficiently large indices \(b\). There is no infinite subsequence with a rational approximation \(y\) satisfying both
\[
 \log\operatorname{den}(y)=o(H),\qquad \log^+|y-x_j|=o(H)
\]
and a fixed algebraic equation over the earlier coordinates with nonzero leading coefficient. Equivalently for any fixed nonzero polynomial in \(z,x_1,\ldots,x_{j-1},y\), the equation cannot hold on such a subsequence. In particular every fixed number of these exact successive roots gives a Zariski-generic sequence together with \(z\).

We argue by contradiction at the first approximation index \(j=t+1\) among all subsequences, as in [differential descent](../core/descent.md). An exact stop at \(x_i\) is already an algebraic relation \(r_i x_i^2=1\) at that index. This justifies working in order and gives the existence claim by induction. The first index cannot be 1 by the [base of descent](../core/descent.md). Thus \(t\ge1\), and the earlier independent base is available. After taking a generic sequence write
\[
 K=\mathbb Q(z,x_1,\ldots,x_{t-1}),\quad x=x_t,\quad
 L=K(x,y),\quad K'=\text{the relative algebraic closure of }K\text{ in }L .
\]
The [residue obstruction](../height/fresh.md) gives \([L:K'(x)]>1\). Let \(C/K'\) be the smooth geometrically connected projective curve with field \(L\). The [generic-curve argument](generic_curve.md) shows that its genus is at least two. We will now preclude every such curve.

## Two local facts

Let \(\partial\) be the extension of \(d/dx\) over \(K\), also annihilating \(K'\) and all its algebraic extensions. Put \(Y\) equal to the normalization of the independent affine base in \(L\). Consider the following divisorial valuations of \(L\).

* All vertical divisors of \(Y\), lying over a polynomial in the earlier variables only, including the two marks \(z=\pm1\).
* The archimedean limiting valuation along a further subsequence, as in [the valuation construction](../height/fresh.md). It lies over the \(1/z\)-adic valuation with independent residues \(c_1,\ldots,c_t\).

For each such \(v\), **every** extension \(v'\) to a finite field extension of \(L\) satisfies
\[
                    v'(\partial u/u)\ge0\qquad(u\ne0).                 \tag{1}
\]
Indeed in [the local derivative calculation](generic_curve.md), the base parameter \(s\) still has positive order and the selected residue transcendence basis remains one on any finite extension. Its derivatives and \(\partial s/s\) are still integral. The logarithmic basis computation therefore applies unchanged. In particular \(v'(\partial u)\ge0\) whenever \(v'(u)\ge0\).

Second, any \(G\in L\) with nonnegative order at the above valuations and with horizontal affine poles only at ramified places of \(x\) must belong to \(\mathbb Q\). The finite-height argument of [the generic-curve lemma](generic_curve.md) used precisely these hypotheses. Simple isolated prime contacts with the images of the horizontal poles cannot hit a ramified sheet, leaving \(\log\operatorname{den}(G)=o(H)\) with multiplicities controlled. The limiting valuation controls \(\log^+|G|\). The [small-function theorem](../core/descent.md) applies to the resulting subsequence.

## A relative pluricanonical section after finite extension

We record why one may use a global section on a proper model regardless of variation over the earlier independent variables. Work over \(\overline{\mathbb Q}\) for the moduli construction. The stable genus-\(g\) stack with \(g\ge2\) admits a finite surjective cover by a projective scheme \(U\) carrying a stable family, by the [finite cover construction of Gabber, Liu and Lorenzini, p. 43](https://www.math.u-bordeaux.fr/~qliu/articles/Hypersurfaces_20130428.pdf#page=43). This cover is also finite over the coarse moduli space, since the composite is proper with finite geometric fibers. Equivalently one may use the [finite scheme-cover results for Deligne–Mumford stacks](https://stacks.math.columbia.edu/tag/04V1) and projectivity of the stable coarse space.

The point classifying \(C\) lifts to this scheme after a finite extension of \(K'\overline{\mathbb Q}\). Resolve the irreducible closure of this lifted point over \(\overline{\mathbb Q}\) to a smooth projective variety \(T\), with the lifted point over the generic point of \(T\). This closure has the dimension of its coarse moduli image by finiteness. Hence the pulled-back stable family \(p:X\to T\) has maximal variation, smooth generic fiber and relative dimension one. The general fibers are smooth curves of genus at least two, in particular klt with ample canonical bundle. Stable curves give a KSBA-stable family with no boundary, since they are nodal, relatively Gorenstein with ample relative dualizing line bundle, and its powers commute with base change.

There exists an \(m>0\) and a nonzero section
\[
                       \sigma\in H^0(X,\omega_{X/T}^{\otimes m}).
\]
If \(T\) is a point this follows from the genus. Otherwise use [Patakfalvi and Xu, Proposition 2.15, p. 34, in the klt general fiber case](https://content.algebraicgeometry.nl/2017-1/2017-1-002.pdf#page=6), which gives bigness of \(K_{X/T}\) on this maximal-variation family over a smooth projective base. In particular some positive power has a nonzero section. The total space is integral by flatness and geometric integrality of the generic fiber over the integral base. Hence this section is nonzero on the generic fiber. The use of the actual **moduli image** here avoids assuming maximal variation over the given field of earlier variables.

All these finite-presentation data descend to a number field and a finite extension \(E/K'\) inside an algebraic closure of \(K'\). More explicitly \(T,X,p,\sigma\) and the structural maps to the finite moduli cover use finitely many algebraic number coefficients. The coordinates of the generic lift and the isomorphism of the generic fiber with \(C\) use finitely many elements algebraic over \(K'\). Enlarge \(E\) to contain all of them. We obtain a nonzero regular \(m\)-differential \(\sigma_E\) on \(C_E\) pulled back from the projective family. Since \(K'\) is algebraically closed in \(L\) in characteristic zero, \(LE=E(C_E)\) is a field, with \([LE:L]=[E:K']\).

## Evaluation and descent by norm

Set
\[
           G_E=\frac{\sigma_E}{(dx)^{\otimes m}}\in LE^\times,\qquad
           G=\operatorname{Norm}_{LE/L}(G_E).
\]
On the generic curve this quotient can only have finite poles where \(dx\) vanishes, hence only at finite ramification. Moreover it **vanishes at every pole of \(x\)** since \(\sigma_E\) is regular and \(dx\) has a pole there. These properties descend to \(G\) on \(C\) by the valuation formula for norms.

We verify that every extension \(v'\) to \(LE\) of a valuation in (1) has \(v'(G_E)\ge0\). The valuation is trivial on number constants, and properness of \(X\) over its number field supplies a center of the generic point map to \(X\) on this valuation ring. The derivation kills all functions from \(T\) because they map into \(E\). At a smooth point of the family a generator of \(\omega_{X/T}\) is \(du\) for a local fiber coordinate \(u\). Evaluation of \(\sigma_E\) on \(\partial^{\otimes m}\) then gives a regular coefficient times \((\partial u)^m\), integral by (1). This evaluation is exactly \(G_E\) since \(dx(\partial)=1\).

At a relative node use the [étale local equation \(uv=a\) over the base](https://stacks.math.columbia.edu/tag/0H8M). A generator of the relative dualizing line there is \(du/u=-dv/v\) on the smooth generic fiber, by hypersurface adjunction applied to \(uv-a\) with partial derivative \(u\) in \(v\). Thus \(\sigma_E\) evaluates to a regular coefficient times \((\partial u/u)^m\), again integral by (1). For an étale chart we may pass to a further finite extension of the valued field admitting a lift with that center. Indeed choose a geometric lift of the center after finite separable residue extension and pass to the strict henselization of the valuation ring. The finitely many chart coordinates then lie in a finite extension of the fraction field, with the induced valuation. Functions from an étale base chart are algebraic over the base field in this construction, so are still killed by \(\partial\). The generic fiber is smooth and the nodal parameter \(a\) is nonzero there. Nonnegative order of the evaluated quotient in this further extension implies the same in the original one.

It follows by the norm formula that \(G\) has nonnegative order at every specified valuation. Its horizontal affine poles are confined to finite ramification. By the second local fact, \(G\in\mathbb Q\). But it is nonzero and vanishes at every point above infinity on \(C\). This contradiction proves the result. ∎

**Scope.** This is a fixed-depth statement. For any fixed number of steps after the specified departure, eventual termination within that many steps is impossible under the cited hypothesis. It does not exclude a different finite termination length tending to infinity with \(b\). All moduli spaces, resolutions and Vojta exceptional sets in this argument are fixed separately at each proposed first dependence.
