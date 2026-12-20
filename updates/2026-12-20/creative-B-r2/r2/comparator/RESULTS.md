# Strict resets, the four-term comparison and a height saving

These are paper results. The infinite hypothesis in StrictOrbit remains open. The two external statements used below are the [bounded-degree truncated height inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292) (TV) and [sharp higher abc](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/SharpHigherABC.lean#L50-L63) in the [family 383 specification](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/383.md). Both are used over the rationals, and only on a fixed variety or in a fixed arity at a time. No relative discriminant or unbounded-degree estimate is needed. The [interface probe](../../sq-repo/docs/r3/lean/probe.sh) has the same SHA-256 hashes as the two comparator sources examined for this argument.

## 1. A power saving immediately after every reset

Suppose the strict process reaches \(1/k^2\) with \(k\ge4\). Its next chosen root is \(k+1\). Put
\[
 S=2k+1,\quad M=k(k+1)=(S^2-1)/4,\qquad a=1+\lfloor M/\sqrt S\rfloor.
\]
After \(k+1\) the remainder is \(S/M^2\). It cannot be a unit reciprocal square, since \(S>1\) and \((S,M)=1\). After \(a\) the remainder is \(P/(Ma)^2\), where
\[
 P=S a^2-M^2>0,\qquad
 c=\frac{16P+1}{S}\in\mathbb Z_{>0},\qquad
                    (4a)^2=S^3-2S+c.
\]
The divisibility in the formula for \(c\) follows from \(16M^2=(S^2-1)^2\).

**Conditional theorem.** There is an absolute \(\delta>0\) such that \(c\gg S^\delta\). Consequently the next strict root \(b=1+\lfloor Ma/\sqrt P\rfloor\) satisfies
\[
                         b\ll k^{3-\delta/2}.
\]
At a three-term return the last ordinary root is \(b-1\), so the same upper bound holds for it. This theorem applies even if no subsequent equality occurs. The direct integer lower bound \(c\ge1\) alone gives exponent 3.

**Proof by the two comparisons.** Otherwise there is a sequence with \(S\to\infty\), \(c=S^{o(1)}\). Apply sharp higher abc at \(n=3,\epsilon=1/10\), base field and point field \(\mathbb Q\), degree bound 1, to
\[
                      (S^3,-2S,c,-16a^2).
\]
These four entries are nonzero and sum to zero. Their primitive logarithmic projective height is at least \(3\log S-\log c\). The logarithmic radical is at most \(\log(2Sac)=(5/2+o(1))\log S\). Since \((11/10)(5/2)<3\), there must be a fixed nonzero polynomial vanishing at \((-2/S^2,c/S^3)\). Indeed the exceptional polynomial is homogeneous in the first three entries, so setting its first variable to one preserves nonzeroness.

Clear powers of \(S\) and coefficient denominators. The resulting polynomial \(Q(S,c)\in\mathbb Z[S,c]\) is nonzero because the monomials in the substitution have distinct exponent pairs. Unless \(Q(X,c)\) is identically zero, the integer root bound gives \(S\ll_Q (1+c)^{O_Q(1)}\), impossible. There are only finitely many \(c\) making it identically zero. Fix one on a subsequence.

The cubic \(X^3-2X+c\) has nonzero discriminant \(32-27c^2\). On the projective line take the reduced divisor of its three roots and infinity. TV with the degree-one ample height and \(\epsilon=1/4\) gives
\[
      \tfrac74\log S\le\log\operatorname{rad}(16a^2)+O_c(1)
                           \le\tfrac32\log S+O_c(1),
\]
since the exceptional set on the line is finite, \(S\) is integral and the cubic value is a square. This is impossible. Finally \(Ma\ll S^{7/2}\) and \(P\gg S^{1+\delta}\) give the claimed bound.

**TV alone also suffices.** If the pairs \((S,a)\) are generic in the affine plane, take a smooth proper resolution of the graph of \(S,a,c\) with reduced normal crossings boundary above their poles. The integral coordinates have bounded truncated count. Use \(\omega=dS\wedge da\) at the finite places. On the real chart, where \(S,a,c\ge1\), the exact relation gives
\[
       \omega=\frac{S c}{32 a}\,d\log S\wedge d\log c .
\]
The latter logarithmic wedge has bounded log canonical norm on the compact inverse image of the reciprocal-coordinate chart. Thus \(\log a-\log S-\log c\le o(\log S)\) by the same local-height argument as in Section 3. This contradicts \(c=S^{o(1)}\). On a proper irreducible curve, any nonconstant \(c\) makes \(S\) algebraic over \(\mathbb Q(c)\), again contradicting the polynomial root bound. Constant \(c\) was excluded above.

## 2. Three-term returns need extra denominator growth

Now assume
\[
 \frac1{k^2}=\frac1{(k+1)^2}+\frac1{a^2}+\frac1{N^2},\quad N=b-1,
 \qquad
 u=a/\gcd(a,N),\quad v=N/\gcd(a,N).
\]
By coprimality of \(uv\) and \(u^2+v^2\) we have \(M=tuv\). From \(S\gcd(a,N)^2=t^2(u^2+v^2)\) and \((S,t)=1\) it follows that \(t\mid\gcd(a,N)\). Write \(z=\gcd(a,N)/t\). Then
\[
              u^2+v^2=S z^2,\qquad a=tuz,\quad N=tvz.
\]
The three numbers \(u,v,z\) are pairwise coprime. Necessarily \(k\) is even, since a primitive sum of two squares with odd squarefree part \(3\bmod4\) is impossible. Also \(\operatorname{lcm}(k,k+1,a,N)=Mz\), by taking the lcm first of \(a,N\) and then of \(k,k+1\).

**Unconditional theorem.** At three-term returns,
\[
               z\gg k^{3/10},\qquad
               \operatorname{lcm}(k,k+1,a,N)\gg k^{23/10}.
\]
The simpler bound from \(aN\ge a^{5/2}/2\) and the size of \(v\) is \(z\gg k^{1/4}\).

To prove the improvement use \(v\mid S^2-1\) and \(u^2\equiv S z^2\bmod v\). For large \(k\) the following are positive integers,
\[
                  v_1=(z^4-u^4)/v,\qquad e=(v_1^2+u^6)/z^2 .
\]
For the second, modulo \(z^2\) we have \(v^2\equiv-u^2\), \(v^2v_1^2\equiv u^8\), so \(v_1^2\equiv-u^6\). Now \((u,v_1)=1\) and reduction modulo \(v_1\) gives
\[
             e^2 z^4\equiv u^{12},\qquad z^4\equiv u^4,
                 \qquad\text{hence } v_1\mid e^2-u^8 .
\]
Equality \(e=u^4\) would give \(v_1^2=u^4(z^2-u^2)\). Then \(u=1\) and \(v_1^2+1=z^2\), impossible for positive \(v_1\).

As \(a\ge S^{3/2}/5\), the greedy bound \(N>a^{3/2}/2\) yields \(u/v<5 S^{-3/4}\) and \(u<5z S^{-1/4}\). For \(S\ge 10^4\), \(u\le z/2\), \(v\asymp z\sqrt S\). Thus \(v_1\asymp z^3/\sqrt S\) and \(e\ll z^4/S\). The nonzero divisibility just proved gives
\[
                 z^3/\sqrt S\ll v_1\le |e^2-u^8|\ll z^8/S^2,
\]
as required.

**Conditional curve reduction.** Clearing the four reciprocal squares by \((Mz)^2\) gives a primitive zero-sum tuple of height \(2\log(Mz/k)\) and radical at most \(\log(Mz)\). The excess is at least \(\log z\gg\log k\), so sharp higher abc with \(\epsilon=1/10\) forces an exceptional equation for large \(k\). For example, after normalizing the first coordinate to one, the next two are \(-(k/(k+1))^2,-(k/a)^2\). They are algebraically independent as functions of free \(k,a\), so the exceptional equation gives a genuine curve. The third root \(N\) is algebraic over \(k,a\). The integral points of unbounded height can only occur on curves of genus zero with at most two geometric poles in total for \(k,a,N\), by TV on each smooth projective model with the union of poles marked. Indeed a positive log canonical degree would force an unbounded height, whereas the finite contacts are bounded by integrality. Neither the lower bound nor this reduction by itself rules out such curves.

[returns.py](returns.py) checks the identities and scans all even \(4\le k\le 20{,}000{,}000\). The [six examples](returns.log) include \(k=53618\) with \(u=2,v=5567,z=17\). These are actual equalities, so a test that purports to rule out all three-term returns would fail.

## 3. A bound at any fixed offset after a reset

Keep \(k,S,M\) as in Section 1. Let \(a_1=a,a_2,\ldots\) denote the subsequent strict roots. Define
\[
 C_0=M,\quad P_0=S,\quad C_i=C_{i-1}a_i,\qquad
 P_i=P_{i-1}a_i^2-C_{i-1}^2 .
\]
Each \(P_i\) is a positive integer, with remainder \(P_i/C_i^2\). There is no requirement that the process actually returns again. For every fixed \(j\), all these coordinates through \(j\) have log height \(O_j(\log k)\), by \(a_i\le C_{i-1}+1\).

**Conditional theorem (TV).** Fix \(j\ge2\) and pass to an infinite generic sequence on an irreducible closure of these tuples with \(k\to\infty\). Put \(p=P_j,\ B=a_j,\ X=a_{j-1}\). If \(X\) is transcendental in the function field over \(\mathbb Q(k,p,a_1,\ldots,a_{j-2})\), then
\[
             \log B\le\log k+\tfrac32\log p+o(\log k).
\]
If \(p\) is algebraic over \(\mathbb Q(k)\), one may replace \(3/2\) by 1. In particular, if \(p=k^{o(1)}\) then **both last roots** must be algebraic over \(\mathbb Q(k,p,a_1,\ldots,a_{j-2})\). The result concerns an unreduced coefficient at a fixed distance from a reset. In a possible terminal family, unreduced coefficients can be enormous even when the reduced numerator is 1.

**Proof.** Write \(C=C_{j-1}\) and \(Q=P_{j-1}\), so \(p=B^2 Q-C^2\). Choose a transcendence basis starting with \(k\), then \(p\) if independent, then \(a_1,\ldots,a_{j-2}\) in chronological order retaining a root only if independent of previously retained coordinates. Include \(X\) last, under the hypothesis. All other coordinates are algebraic over this basis, including \(B\) by the displayed equation. Denote the wedge of ordinary differentials before \(X\) by \(\alpha\), and put
\[
              \eta=\alpha\wedge dX,\qquad \theta=\eta/B.
\]
We have \(\alpha\wedge dC=(C/X)\eta\). The polynomial \(C^2\) apparently presents a denominator for \(\theta\), which must be treated where \(C\) and \(B\) vanish together.

On the affine chart with all integral coordinates finite, we first treat the independent case. When \(p\) belongs to the basis, write \(\alpha\) with \(dp\) in the last position up to sign. In \(\alpha\wedge dC\) the term \(-2C\,dC\) in \(dp\) disappears. Both remaining terms \(2BQ\,dB+B^2\,dQ\) are divisible by \(B\). Since \(C\theta=X\alpha\wedge dC/B\), this proves regularity of \(C\theta\). When \(p\) is algebraic over \(k\), \(\alpha\wedge dp=0\), so \(2C\,\alpha\wedge dC=B\,\alpha\wedge (2Q\,dB+B\,dQ)\). In this second case the immediate conclusion is regularity of \(C^2\theta\), which is all that will be used in that case.

In the independent case use the regular tensor
\[
      p\,\theta^{\otimes2}= Q\,\eta^{\otimes2}-(C\theta)^{\otimes2}.
\]
In the dependent case use the regular form \(p\theta=B Q\eta-C^2\theta\). These identities avoid any assumption about the gcd of the coefficients.

On a smooth proper resolution carrying all coordinate maps and the bounded defects, mark the reduced union of poles of the integral coordinates, resolved to simple normal crossings. All finite counts are \(O_j(1)\). At infinity replace each retained root \(n\) in the wedge by its defect \(c_n=n-1/(rn)\), where \(r\) is the incoming remainder. The factor in the triangular Jacobian is \(1+1/(rn^2)\in[1,2]\), since \(r\) is algebraic over the earlier basis coordinates. The defects are in \([0,2]\), so these differentials on the finite defect charts have bounded norm. Replace \(dk\) by \(k\,d\log k\) and \(dp\), if present, by \(p\,d\log p\). Both logarithmic differentials are regular as log forms on the corresponding reciprocal charts. The actual points lie over compact intervals \(1/k,1/p\in[0,1]\).

It follows in the independent case that the real norm of \(p\theta^{\otimes2}\) is \(O(k^2p^3/B^2)\). In the dependent case that of \(p\theta\) is \(O(kp/B)\). The common nonzero fiber vector is bounded at every finite place and integral at all good places by the chart identities and spreading out the model. Thus the log canonical height is at least \(\log B-\log k-\tfrac32\log p-O(1)\) or \(\log B-\log k-\log p-O(1)\), respectively. TV bounds the height from above by \(o(\log k)\) on the generic sequence, by taking arbitrarily small fixed error coefficients with a big height pulled back from the fixed generating coordinates. This proves the assertion. This argument uses the same [finite-place chart and height convention](../../sq-repo/docs/r3/height/chronological.md) as the earlier chronological comparison.

The distinction between the two cases above is important. Regularity of \(C\theta\) at a simultaneous zero is used only when \(dp\) occurs in \(\alpha\). For a dependent \(p\), only the claim for \(C^2\theta\) follows in general.

## 4. What is missing

At a genuine equality \(r_{i+1}=1/K^2\), taking \(n=n_i\), \(g=\gcd(n,K)\), \(u=n/g,\ v=K/g\), and \(M_i=tuv\) gives \(A_i g^2=t^2(u^2+v^2)\). Applying [ordinary effective abc](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/EffectiveABC.lean#L59-L69) to \(u^2+v^2\) yields
\[
 v^{2/(1+\epsilon)}\ll_\epsilon
                  \operatorname{rad}(uv A_i g)\le uv A_i g.
\]
Even \(v\le g\sqrt{A_i}\) holds elementarily from the identity. Thus replacing the radical by this crude product makes the comparison weaker. The three divisibility and size tests alone also need not imply equality.

The power saving in Section 1 is uniform in the index of an actual reset, and Section 3 controls each fixed later offset. A length bound for the next return does not follow. Neither the geometric exceptional equations for fixed words nor the cited effective bounds supply an estimate uniform over growing word length. There is no inference here from the comparator statements alone to the requested disproof.

