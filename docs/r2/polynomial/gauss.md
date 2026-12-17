# Logarithmic derivatives on terminal subvarieties

This note applies [truncated Vojta in bounded degree](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292) as an external theorem in the sense of the [OpenAI formalization scope](https://github.com/openai/math/blob/main/lean/docs/383.md). The arguments here are paper proofs. The statements on algebraic dependence concern the function fields of Zariski closures of families, since any single rational point is algebraic.

## A height bound for every collection of exchanges

Take a fixed number \(k+1\) of positive integer roots in forward order \(n_0,\ldots,n_k=N\), and let
\[
  r=a/b=\sum_{j=0}^k n_j^{-2},\qquad (a,b)=1,\qquad
  L=\operatorname{lcm}(n_0,\ldots,n_k).
\]
Let the tuple of functions \(y=(r,n_0,\ldots,n_k)\) on an irreducible subvariety \(Z\) of this torus satisfy the same sum identity. Use \(*\) for the \(r\) index. Consider a Zariski-dense sequence of such rational points, \(N\to\infty\), of total height \(O(\log N)\). We can require it to be *generic*, meaning every proper closed subset contains only finitely many terms, by taking a subsequence avoiding proper subvarieties successively over \(\overline{\mathbb Q}\). Alternatively, the bounds with an arbitrary positive \(\epsilon\) in place of the \(o(1)\) hold off a proper closed subset depending on \(Z,\epsilon\).

In the function field of \(Z\), let \(B\) be any basis of the differential space chosen from \(\omega_i=d\log y_i\). Such bases exist because the coordinates generate the function field in characteristic zero. Let \(F\) denote its complement. For any nonempty subset \(B'\subseteq B\) put
\[
 F'=\{j\in F:\ (B\setminus\{i\})\cup\{j\}\text{ is a basis for some }i\in B'\}.
\]
These are precisely the columns outside \(B\) needed to solve for coefficients indexed by \(B'\). Define the coefficient tuple \(c_*=-r,\ c_i=-2/n_i^2\) for the differential of \(r-\sum n_i^{-2}=0\), up to global sign. In particular \(\sum c_i\omega_i=0\). For every such \(B'\), \(F'\) is nonempty and
\[
 \boxed{\displaystyle
 h(c_{B'\cup F'})\le h(c_{F'})+\log\operatorname{rad}(aL)+o(\log N).} \tag{1}
\]
Here \(h\) denotes ordinary logarithmic projective height. Multiplying any individual coefficient by a fixed nonzero rational only changes these heights by \(O(1)\).

**Proof.** Take a smooth projective resolution of the closure with simple normal crossings boundary \(D\) supporting every zero or pole of every \(y_i\). It suffices to work on a fixed dense open on which the resolution is an isomorphism. One can resolve the graph in \((\mathbf P^1)^{k+2}\) so each coordinate extends to a morphism to \(\mathbf P^1\), and take \(D\) to be the reduced inverse image of the coordinate boundary. The exceptional sets and constructions can be defined over a fixed number field. Outside a finite set of bad primes the support of the boundary is still the inverse image of the union of coordinate zeros and poles, by spreading out the morphisms and the support identities. Thus its truncated counting function for these rational coordinates is bounded by \(\log\operatorname{rad}(aL)+O(1)\), since \(b\mid L^2\). Fixed number field weights sum to one above each rational prime. The pullback of the product ample line bundle is big, and its height is the sum of the coordinate heights up to \(O(1)\).

Every exterior product of \(\dim Z\) logarithmic coordinate differentials is a section of \(K+D\), since locally each function is a unit times a Laurent monomial in the boundary parameters. Their values in a common trivialization form the Plücker vector of the coordinate differential matrix. Its projective height \(h_{\rm G}\) is bounded by \(h_{K+D}+O(1)\) wherever defined, by the height inequality for a system of sections. Explicitly this follows by bounding the norms of all sections at each place, with the bound one outside finitely many places. The truncated Vojta inequality with degree one over the fixed field gives
\[
 h_{\rm G}\le\log\operatorname{rad}(aL)+o(\log N).
\]
Indeed each fixed positive error coefficient works off its own proper closed set, which the generic sequence eventually avoids.

Cramer's rule in the differential relation expresses each \(c_i\) for \(i\in B'\) as a signed sum of the \(c_j\) for \(j\in F'\) times ratios of exchanged minors to the fixed basis minor. This also proves \(F'\ne\varnothing\). Multiply the **entire** tuple \(c_{B'\cup F'}\) by the basis minor. Every coordinate is a sum of products of one Plücker entry and one \(F'\) coefficient. The local maximum estimate followed by the product formula gives \(h(c_{B'\cup F'})\le h_{\rm G}+h(c_{F'})+O_k(1)\). The equation uses one common denominator, giving (1). ∎

For direct computation set \(L_J=\operatorname{lcm}\{n_j:j\in J,\ j\ne *\}\), with empty lcm 1. Up to \(O(1)\) from the factor 2 the exact heights are
\[
 h(c_J)=
 \begin{cases}
    2\log L_J-2\log\min_{j\in J}n_j, & *\notin J,\\
    \log\operatorname{lcm}(b,L_J^2)+\log r, & *\in J,\ |J|\ge2,\\
    0, & J=\{*\}.
 \end{cases} \tag{2}
\]
For the second case, clear by \(b L_J^2\). The gcd of the nonstar coordinates is \(b\), since the stripped \(L_J/n_j\) have gcd one. The common gcd is \(\gcd(b,L_J^2)\), and \(r\ge n_j^{-2}\). In particular \(h(c)=2\log L+\log r+O(1)\).

Taking \(B'=B\) and allowing all of \(F\) on the right gives the restriction
\[
 \begin{split}
 2\log L-\log\operatorname{rad}(aL)\ \le\ 
 2\log L_F+
 \begin{cases}
 -\log(r\min_{j\in F} n_j^2),& *\notin F,\\
 \log(b/\gcd(b,L_F^2)),&*\in F
 \end{cases}
 +o(\log N).
 \end{split} \tag{3}
\]
For \(F=\{*\}\) the right-hand correction \(\log b\) can be reduced to \(-\log r\). Indeed this is the singleton case in (2). A star column having identically zero differential contributes a constant coefficient and can be retained on the right. Equations (1)–(3) give simultaneous constraints for every basis, including on the exceptional loci that a single application of higher abc would leave.

## Dependence of the last root on a bounded number of predecessors

Fix compact subwindows of the admissible intervals by removing a positive margin at both upper endpoints. Let \(p/q\) be a terminating input and take its last \(k+1\) roots in the notation above. Assume \(q\le N^{O(1)}\), \(N\to\infty\). Put \(\rho=(2/3)^k\),
\[
 s(q)=\prod_p p^{\lfloor v_p(q)/2\rfloor},\qquad
 t(q)=\prod_{\substack{p\equiv3\bmod4\\v_p(q)\ {\rm odd}}}p.
\]
If, for some fixed \(\delta>0\),
\[
 \boxed{\displaystyle
      4\rho+\frac{\log q+\tfrac12\log s(q)-\tfrac12\log t(q)}{\log N}
       \le \frac12-\delta ,}                                         \tag{4}
\]
then outside a bounded set these words belong to finitely many strata on each of which \(N\) is algebraic over \(n_0,\ldots,n_{k-1}\). In particular **there is a uniform constant bounding the number of possible final roots for each fixed list of the preceding \(k\) roots**, independent of the input denominator in this range. The proof gives no numerical constant.

To prove this, use the [reverse growth bounds](../../global/findings.md) to obtain \(\log n_0\le \rho\log N+O(1)\) and
\[
  \log b\le \log q+4\log n_0+o(\log N).
\]
Here \(b\) divides \(q\) times the square of the prefix lcm. The sum of logs of the prefix roots is at most \(2\log n_0+o(\log N)\), also when \(n_0\) stays bounded.

Let \(L_{\rm all}\) be the global lcm. Prime by prime,
\[
                L_{\rm all}^2 t(q) \mid s(q)\prod_{\rm all} n_i .
\]
Indeed a unique maximal exponent \(e\) requires \(v_p(q)=2e\), whereas an odd denominator valuation for \(p\equiv3\bmod4\) requires at least three maxima, since two would require a square root of \(-1\bmod p\). Thus
\[
  \log L\le \log L_{\rm all}\le
           \tfrac32\log N +\tfrac12\log(s(q)/t(q))+o(\log N).
\]
If the final root were transcendental over the preceding \(k\) coordinates on the closure, choose a differential basis from the predecessors and adjoin \(d\log N\). It is a basis of the full differential space since \(r\) is a function of all roots. In (1), for \(B'=\{N\}\) in index notation only the star column can enter \(F'\), as all earlier columns lie in the span of the chosen predecessor basis. Thus, by (1) and (2),
\[
  \log \operatorname{lcm}(b,N^2)+\log r
     \le \log\operatorname{rad}(aL)+o(\log N)
     \le \log b+\log r+\log L+o(\log N).
\]
In particular
\[
         2\log N\le\log\gcd(b,N^2)+\log L+o(\log N).                 \tag{5}
\]
Replacing the gcd by \(b\) gives a contradiction to (4). This argument concerns independence over the predecessors irrespective of dependencies among those predecessors.

For the uniform assertion, take the Zariski closure of the family in question. On each irreducible component with unbounded \(N\) and a dense family, the generic sequence argument gives algebraic dependence. A polynomial equation for \(N\) over the preceding coordinates gives a bound by its degree outside the vanishing of its leading coefficient. The latter cuts a proper closed subset, to which the same argument applies by Noetherian induction. Bounded \(N\) permits finitely many values. This proves the finite-strata statement.

Here are sufficient choices for \(k\), leaving a strict margin as in (4).

* If \(\log q=o(\log N)\), \(k=6\) works.
* If \(N\ge q^{A}\) for fixed \(A>5/2\), a large enough fixed \(k=k(A)\) works for all denominators.
* For squarefree \(q\), \(A>2\) suffices. For squarefree \(q\) supported on primes \(3\bmod4\), \(A>1\) suffices. These statements include the prime slices.

When a word has fewer than \(k+1\) roots, the same argument uses all available roots with \(b=q\), giving (4) with \(\rho=0\). There are finitely many lengths below \(k+1\).

The count per predecessor list does not directly bound the number of possible lists. In particular, the two or three last multiples used in the [prime numerator argument](../../PRIME_SLICE.md) can be preceded by many choices of earlier roots. Multiplying their raw ranges would lose more than the saving from bounding \(N\) given the full list.
