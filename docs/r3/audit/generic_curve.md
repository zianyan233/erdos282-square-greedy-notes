# A genus obstruction on the generic curve

This paper argument assumes the same [truncated Vojta statement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292) as the [simple-prime theorem](../height/fresh.md) and the [small-function theorem](../core/descent.md). The point is that **vertical divisors on the full normalization are harmless for the logarithmic derivative in the last variable**. This allows use of the generic curve alone.

Use the first approximation index \(t+1\) and rational lifts of [the descent argument](../core/descent.md), with \(t\ge1\). Write
\[
  K=\mathbb Q(z,x_1,\ldots,x_{t-1}),\quad x=x_t,\quad H=\log z.
\]
Take any finite extension \(L/K(x)\) carrying generic rational lifts of the independent base points. Let \(K'\) be the relative algebraic closure of \(K\) in \(L\). Write \(C/K'\) for the smooth projective curve of \(L\) and \(x:C\longrightarrow\mathbb P^1\) for its map of degree \(d=[L:K'(x)]\). All genera and ramification indices on this curve are geometric. Let \(S\) be the union of the places over infinity and the finite ramification points of \(x\).

**Theorem.** A function \(f\in L^\times\) with divisor on \(C\) supported on \(S\) belongs to \(K'^\times\). In particular whenever \(d>1\), the genus of \(C\) is at least **two**. This applies to the first algebraic approximation by [the obstruction to rationality over the earlier algebraic closure](../height/fresh.md). It also applies to any intermediate cover of positive relative degree greater than one in the last variable.

## The local derivative calculation

Let \(\partial\) be the extension of \(d/dx\) over \(K\) to \(L\) and put \(g=(\partial f)/f\). We use the following fact about a divisorial valuation in characteristic zero. On a normal model at the generic point of a prime divisor \(E\) suppose \(s\) is a rational function of positive order \(e\), and \(b_1,\ldots,b_t\) are units whose residues form a transcendence basis for the residue field over \(\mathbb Q\). Then
\[
                    d\log s,\ db_1,\ldots,db_t
\]
are a basis for the lattice of differentials logarithmic at \(E\). Indeed the model is regular, hence smooth, at the generic point. For a local parameter \(\pi\), the \(db_i\) give a basis of residue differentials by separability and \(d\pi\) spans the conormal line. Thus \(d\log\pi,db_i\) form a logarithmic basis. In \(s=\pi^e u\) the term \(d\log u\) is regular, so the coefficient of \(d\log\pi\) in \(d\log s\) reduces to \(e\ne0\). For any \(f\), \(d\log f\) belongs to this lattice by writing \(f\) as a uniformizer power times a unit. Consequently if \(\partial s/s\) and all \(\partial b_i\) are integral at \(E\), so is \(g\).

On the normalization \(Y\) of the affine base in \(L\), every prime divisor maps to a prime divisor by finiteness. Consider first a vertical divisor, meaning one whose equation on the base is \(P(z,x_1,\ldots,x_{t-1})=0\) independent of \(x\). Take \(s=P\), and take the \(b_i\) to be \(x\) and a transcendence basis chosen from the earlier variables modulo \(P\). These have derivatives \(1\) or \(0\), and \(\partial P=0\). Hence \(g\) is regular there, **even at vertical ramification and over the two marks \(z=\pm1\)**. For a horizontal prime divisor, work on the generic curve. At a finite unramified place \(f\) is a unit and \(dx\) generates the ordinary differential lattice by separability of the residue extension and ramification index one. Hence \(df/f=g\,dx\) there implies regularity of \(g\). The only possible affine poles of \(g\) are therefore above unmarked horizontal base divisors with ramification index at least two.

At infinity use the normalized archimedean valuation of [the independent-base proof](../height/fresh.md), extracting a subsequence for the countably many functions if necessary. Its restriction to \(\mathbb Q(z,c_1,\ldots,c_t)\) is the \(1/z\)-adic valuation, since the residues of the \(c_i=x_i-1/(r_i x_i)\) are algebraically independent. The full field \(L\) is a finite extension of this field by the triangular quadratics and the finite lift. The valuation on \(L\) is therefore divisorial, represented by a prime divisor on the normalization of the chart with coordinates \(1/z,c_1,\ldots,c_t\). Take \(s=1/z\), \(b_i=c_i\) in the calculation above. Here \(\partial s=0\), \(\partial c_i=0\) for \(i<t\), and
\[
              \partial c_t=1+\frac{1}{r_t x^2}\in[1,2]
\]
at the sequence points, so its valuation is nonnegative. Thus \(g\) has nonnegative valuation at infinity, giving \(\log^+|g|=o(H)\) along this subsequence.

## Finite heights and the conclusion

The [simple-prime estimates](../height/fresh.md) force \(\log\operatorname{den}(g)=o(H)\). To see the multiplicity control explicitly, choose an integral polynomial \(A\), a constant times a product of powers of the finitely many base primes under the affine poles of \(g\), such that \(Ag\) is regular on \(Y\). This is possible by normality and the valuation bound at each pole. On rational lifts with integral base coordinates, \((Ag)(P)\) has bounded denominator, since a fixed integer multiple is integral over the integral polynomial ring by a monic equation after scaling. At good primes where one of those base factors has simple contact away from a fixed proper closed exceptional subset of its divisor, the lift cannot meet any ramified sheet. Locally the pullback of that factor would have order at least two as in the [finite-cover test](../height/fresh.md). The lift therefore meets the regular locus of \(g\), and \(g(P)\) has no denominator there. The excluded closed set and bad primes are fixed by spreading out the finite normalization and the open regular charts, exactly as in that test. The remaining prime factors of \(A(P)\) have total logarithmic size \(o(H)\) counted with multiplicities by the simple-prime theorem. This proves the denominator bound.

If \(g\ne0\), the archimedean and finite bounds show \(h(g(P))=o(H)\). The [small-function theorem](../core/descent.md) gives \(g\in\mathbb Q\). A nonzero such constant would give \(df/f=g\,dx\) on \(C\), impossible since the logarithmic differential has at most simple poles and \(dx\) has poles of order at least two at infinity. Thus \(g=0\), and separability yields \(f\in K'\).

Finally let \(R\) be the ramification divisor of \(x\) and \(B=x^*(\infty)\). The divisor of \(dx\) on \(C\) is \(R-2B\). For genus one a nonzero regular differential over \(K'\) is nowhere vanishing, so \(R-2B\) is principal. For genus zero the degree-zero divisor \(dR-(2d-2)B\) is principal over \(K'\) by Riemann–Roch, with no rational point hypothesis. In both cases \(d>1\) implies the existence of finite ramification by Riemann–Hurwitz, since ramification at infinity contributes at most \(d-1\). The displayed principal divisor is then nonzero and supported on \(S\), contradicting the theorem. ∎

The theorem excludes low **genus**, without bounding the degree. Curves of degree three over the line can have arbitrarily large genus. A degree-zero divisor supported on \(S\) need not be torsion on a higher-genus curve, and the theorem only concerns functions over \(K'\).
