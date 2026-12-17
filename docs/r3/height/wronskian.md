# A Wronskian proof for every higher genus

This gives a second proof of the higher-genus step in [the fixed-index theorem](../audit/all_genera.md), with the same external truncated Vojta hypothesis in the earlier height lemmas. It works one divisorial valuation at a time. No global variation condition on the family of curves is needed.

## Geometric input

Let \(C/F\) be a smooth projective geometrically connected curve of genus \(g\ge2\) over a finitely generated field of characteristic zero. Put \(V=H^0(C,\omega_C)\). There are an integer \(h>0\) and an element
\[
                    0\ne \sigma\in(\det_F V)^{\otimes h}
\]
integral in the Hodge lattice on **every** stable model after finite extension of every divisorial valuation trivial on number constants. Indeed, the Hodge line on the stable stack is semiample. A positive power is the pullback of an ample line bundle under the extension of Torelli to the Satake compactification. See [the Hodge class argument of Coskun, p. 29](https://homepages.math.uic.edu/~coskun/utah-notes.pdf#page=29) and [the description of the Torelli linear system](https://msp.org/gt/2024/28-7/gt-v28-n7-p01-s.pdf#page=16). Here the equality of rational line bundle classes suffices, by clearing powers. One may work over the complex numbers for semiampleness, since global sections commute with field extension and generation descends by faithful flatness. Choose a global section over \(\mathbb Q\) of a generating power nonvanishing at the moduli point of \(C\). Pull it back. When passing to a valuation ring with stable reduction, this very section extends by its definition on the stack. The Hodge lattice is the determinant of the free module of sections of the relative dualizing sheaf. Its rank before taking determinants is \(g\), by duality and base change for connected stable curves. Existence of the stable model after finite extension follows from [stable reduction](https://stacks.math.columbia.edu/tag/0E8C).

## An explicit function on the cover

In the situation of [the generic curve](../audit/generic_curve.md), take \(F=K'\), \(L=F(C)\), \(\partial=d/dx\) over \(F\), and choose any basis \(\omega_j=f_j\,dx\) of \(V\). Write
\[
 \sigma=a(\omega_1\wedge\cdots\wedge\omega_g)^{\otimes h},\qquad
 G=a\left(\det(\partial^{i-1} f_j)_{1\le i,j\le g}\right)^h.
\]
This is independent of the basis, since changing basis over \(F\) multiplies the determinant by the determinant of the change, and \(a\) changes inversely to its \(h\)-th power. The assertion also holds after finite extension of \(F\). The Wronskian is nonzero. Its vanishing in characteristic zero would imply linear dependence over the constant field \(F\). To see this, divide the functions by the first one, an operation scaling the determinant by its inverse \(g\)-th power by Leibniz. Expand at the column of 1 and induct on the derivatives of the remaining quotients.

At every finite unramified place of \(x\) on \(C\), \(dx\) generates the regular differentials and \(\partial\) preserves regularity. At a pole of order \(e\) of \(x\), \(dx\) has order \(-e-1\), so each \(f_j\) vanishes and \(\partial\) increases the order of a vanishing function by at least \(e\). Thus the only possible finite poles of \(G\) are at ramified points and \(G\) vanishes at every pole of \(x\). In particular \(G\notin F\).

At every vertical valuation and the archimedean limiting valuation of [the local derivative calculation](../audit/generic_curve.md), one has
\[
                         v(\partial u/u)\ge 0\quad(u\ne0)
\]
even on any finite extension. The parameter and residue basis in that calculation still work by separability. Each such \(v\) restricts to a divisorial valuation on \(F\). For the vertical valuations the earlier base prime is the parameter before the finite extension. At infinity it is the order of \(1/z\) with \(c_1,\ldots,c_{t-1}\) as independent residue coordinates, again before the finite extension.

After stable reduction at this valuation of \(F\), choose an integral Hodge basis in the formula for \(G\). Then \(a\) is integral. Lift \(v\) to the extension and take its center on the stable curve by properness. At a smooth point a relative dualizing generator is \(du\) for a regular fiber parameter. At a node it is \(du/u\) in an [étale chart \(uv=b\)](https://stacks.math.columbia.edu/tag/0H8M), by hypersurface adjunction. An étale chart can be taken after a further finite valued extension, using the strict henselization as in [the stable-family proof](../audit/all_genera.md). Evaluating the differential on \(\partial\) gives \(\partial u\) or \(\partial u/u\) respectively, both integral. Consequently every \(f_j\) is integral. Since \(\partial\) preserves this valuation ring, every higher derivative in the determinant is integral too. Hence \(v(G)\ge0\) in the original field.

The finite denominator and real estimate of [the generic-curve argument](../audit/generic_curve.md) now give \(h(G(P))=o(\log z)\). By [differential descent](../core/descent.md), \(G\in\mathbb Q\), contrary to its vanishing at infinity and nonvanishing as a function. This rules out the remaining genera in the first-approximation argument. The two proofs use the same arithmetic input and different constructions of a relative differential. Neither makes the exceptional sets uniform in the index.
