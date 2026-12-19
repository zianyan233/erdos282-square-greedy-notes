# True denominator losses, separated quartering runs and late bins

**OPEN_PARTIAL.** The accounting and numerical counterexamples below are unconditional. [R2Height.lean](proofs/R2Height.lean) checks the explicit two-step family with the upstream greedy recursion, coprimality and cubic size bounds. It also checks the elementary maximum and contraction inequalities with the lower bound in (4) supplied as a premise. The rest of the accounting is on paper. The main separation and density results use the [external truncated Vojta comparison](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292), abbreviated TV, with the geometric arguments in the linked Round 3 notes. The external comparison, geometric arguments, asymptotic claims and full counting statements have no Lean verification here. [Exact finite checks](experiments/r2_height/checks.py) cover arithmetic identities and examples.

## Main results

Use ordinary greedy roots \(n_i=\lceil r_i^{-1/2}\rceil\) with incoming \(r_i=a_i/b_i>0\) reduced and \(r_{i+1}=r_i-n_i^{-2}\). A **quartering** at \(i\) means three positive incoming remainders and
\[
 s_{i+1}=s_i/4,\qquad s_i=n_i^2-1/r_i.
\]
Recall from [Theorem H](repo-latest/docs/r2/height/POWER.md) and the [departure proof](REACHABILITY.md#reduction-to-a-single-departure) that this forces \(Q_i=\sqrt{s_i}\) to be a positive even integer, \(Q_{i+1}=Q_i/2\), \(n_{i+1}=n_i^2/Q_i-Q_i/2\), and **both** \(a_i=a_{i+1}=1\).

* **A moving endpoint.** Under TV, the [Round 3 moving-stop algebraicity theorem](repo-latest/docs/r3/height/backwards.md) remains valid if the endpoint is a positive residual fraction whose reduced numerator has negligible logarithmic height. This includes an arbitrary positive unit return. The argument works in every rank. Even the weaker condition \(a_{\rm out}/a_{\rm in}\le n^{1-\delta}\) at a late step, for fixed \(\delta>0\), forces unbounded codimension in the preceding root windows under TV.
* **Separation after a long run.** Index the first failure of quartering by 0, with quarterings at \(-r,\ldots,-1\) and \(r\to\infty\). Write \(x=n_0\). For any fixed \(k\ge3\), assuming TV, there is \(\delta_k>0\) such that if \(r\) is sufficiently large and \(r_k>0\), then
\[
                   a_k\ \ge\ x^{\delta_k}.             \tag{1}
\]
In particular **no quartering can restart within any fixed number of steps after the run**, including steps 1 and 2 by separate arithmetic checks. This conclusion concerns the actual word after the run, even if no termination is assumed.
* **A growing allowance in the late bins.** Retain the notation \(L_\ell=\log_{3/2}\log\ell\), \(x_j=7/3+j/\log_2\ell\), \(m\) and \(E_\ell(j;D)\) from [LATE_BINS.md](LATE_BINS.md). Write \(T(Y)=8Ye^Y\) and
\[
     Z(\ell,x)=\min\{s\ge0:T^{\circ s}(2\log\ell)\ge x\log\ell\},
     \qquad s\text{ integral}.
\]
Then TV implies, for every fixed real \(D\),
\[
 \boxed{\displaystyle
 \lim_{A\to\infty}\limsup_{\ell\to\infty}
 \frac1\ell \sum_{j:\, x_j\ge A}
        E_\ell\big(j;D(1+Z(\ell,x_j))\big)=0 .}                       \tag{2}
\]
Thus the excess \(m-L_\ell-\log_2 x_j\) covered in a single union can grow unboundedly with the bin. The allowance grows extremely slowly and can remain bounded when \(\ell\) varies. If all quartering runs are bounded by a fixed \(R\), the stronger allowance \(D_R\log_2 x_j\) with some \(D_R>0\) is available on that subclass by (8) below. There is no conclusion about all lengths.

## 1. What true denominators measure

All logarithms without a base are natural. Put \(w_i=\log n_i\), \(M_i=\tfrac12\log b_i\). At a positive step put
\[
  g_i=(b_i,n_i^2),\quad d_i=(a_i n_i^2/g_i-b_i/g_i,g_i),\quad
  c_i=\tfrac12\log(g_i d_i).
\]
Here \(c_i\) denotes a denominator loss, distinct from the bounded greedy defect used in the Round 3 differential argument. The [exact transfer](repo-latest/docs/PAUSE_CHECKPOINT_2026-12-19.md) gives
\[
           M_{i+1}=M_i+w_i-c_i.
\]
The proposed ratio \(w_i/M_i\) can exceed 1. For instance \(r_i=1/17\) selects 5. For \(0<r_i<1\) one can use
\[
  u_i=-\tfrac12\log r_i=M_i-\tfrac12\log a_i,\qquad
  0<u_i\le M_i,\quad 0\le w_i-u_i\le\log(n_i/(n_i-1)).
\]
At a last root \(N\), \(u_m=w_m=M_m=\log N\). The exact total loss from any index \(h\) is
\[
         \sum_{i=h}^{m-1}c_i=M_h+\sum_{i=h}^{m-1}w_i-\log N .          \tag{3}
\]
If the whole approach has growth bounded above by a fixed \(\rho<2\), (3) indeed forces large loss. For example \(m-h\to\infty\) and \(w_{i+1}\le\rho w_i\) for \(h\le i<m\), \(1<\rho<2\), give
\(\sum c_i\ge((2-\rho)/(\rho-1)-o(1))\log N\).
But H bounds the **primitive triple height** at a failure of quartering. Its liminf consequence does not furnish a pointwise upper bound on successive root growth. Even the ordinary greedy triple \(x,x^3,x^6\), obtained by summing their reciprocal squares for \(x\ge2\), has a cubic jump with all three incoming remainders positive. Greediness follows by comparing the tail after \(v\) to \((v-1)^{-2}-v^{-2}\).

There are genuine terminal pairs with precisely the proposed change in ratio and no cancellation at that step. Take even \(t\ge2\),
\[
     x=t^2+1,\qquad L=x^2+(t^3+3t)/2,\qquad N=xL .
\]
Then \(4(((t^3+3t)/2)^2+1)=x^2(t^2+4)\), so \(x^2\mid L^2+1\) and \((x,L)=1\). The reduced incoming value is
\[
               x^{-2}+N^{-2}=\frac{(L^2+1)/x^2}{L^2}.
\]
The second summand is smaller than the skip gap at \(x\). The ratios tend to \(1/2,1\) and \(N\sim x^3\). The incoming denominator here is itself large. This does not produce a small original denominator.

A formal limiting profile illustrates the issue even with infinitely many positive losses. Normalize all logs by \(\log N\), use offset 0 at the stop, and denote the limits of root and denominator logs by \(w_i,H_i\) as in [REACHABILITY.md](REACHABILITY.md). For \(0\le\epsilon<1\) set
\[
 w_0=1,\quad H_0=2,\qquad
 w_{-k}=a(2/3)^{k-1},\quad H_{-k}=(4-\epsilon)w_{-k}\quad(k\ge1),
 \qquad a=\frac{2}{6-\epsilon}.
\]
Then \(C_i=H_i+2w_i-H_{i+1}=\epsilon w_i/2\) for \(i<-1\), \(C_{-1}=0\), \(\sum C_i=\epsilon a\). All primitive triple lower bounds from H with \(\eta\le10/79\) are numerically compatible since the incoming numerator already has limiting log \((2-\epsilon)w_i\). For every positive \(\epsilon\) there are infinitely many positive \(C_i\), and their total can be arbitrarily small. These are formal height constraints only. They give neither a reachable orbit nor a construction of a tower of function fields.

## 2. A uniform cost per failure of quartering

Use forward indices \(1,\ldots,m\) and only ordinary steps with \(n_i\ge2\). Define
\[
 U_i=M_i+\log 2,\qquad D_i=U_i-w_i+c_i=2U_i-U_{i+1}.
\]
For bookkeeping at the stop take \(c_m=0,\ U_{m+1}=U_m+w_m\). We have \(U_i-w_i\ge\tfrac12\log a_i\ge0\) by the ceiling bound. For \(i\le m-2\) the primitive coefficients of H are exactly
\[
 a_i,\qquad a_i s_i=a_{i+1}e^{2c_i},\qquad
 a_i s_i s_{i+1}=a_{i+2}e^{2(c_i+c_{i+1})}.
\]
Consequently the log of their maximum is at most \(2\sum_{v=i}^{i+2} D_v\).

Use H with \(C n_i^\eta\) as the lower bound away from quarterings. This step only needs the qualitative form, which follows from TV by [the genus-one comparison](REACHABILITY.md#a-finite-window-consequence-in-every-rank) in the finite-window argument. Indeed the logarithmic heights of \(s_i,s_{i+1}\) are bounded by the log of the primitive maximum. One could instead use the external four-term hypothesis of H for this section alone.

Writing \(S=\sum_{v=i}^{i+2}D_v\), we have \(2S\ge\eta w_i+\log C\) and \(S\ge U_i-w_i\). For all sufficiently large \(n_i\) at a failure,
\[
 S\ge\frac{\eta U_i+\log C}{2+\eta}\ge \nu U_i,\qquad
 \nu=\frac{\eta}{4+2\eta},\qquad U_{i+3}\le(8-\nu)U_i .             \tag{4}
\]
The last bound uses the exact weights \(4D_i+2D_{i+1}+D_{i+2}\) in \(8U_i-U_{i+3}\). For the tail \(t+1,\ldots,m\), suppose every root there exceeds the threshold and let \(d\) count failures at \(t+1\le i\le m-2\). Taking the first remaining triple each time selects at least \(d/3\) disjoint triples. Applying ordinary doubling elsewhere gives
\[
 \log N\le U_{m+1}\le 2^{m-t-\gamma d} U_{t+1},
 \qquad \gamma=-\tfrac13\log_2(1-\nu/8)>0.                          \tag{5}
\]
This controls the entire post-prefix tail. It charges each failure of quartering even if the corresponding single step has growth above 2. The remaining issue is the number and length of exact runs.

## 3. Moving-stop algebraicity with a positive residual fraction

Assume TV. Consider ordinary finite segments with final selected root \(n_0\), \(W=\log n_0\to\infty\), and starting denominator \(q\) satisfying \(\log q=o(W)\). Offset the other roots by negative indices. Allow an outgoing residual
\[
 r_1=A/B>0\quad\text{reduced},\qquad \log A=o(W).
\]
Adjoin \(A,B\) as integer coordinates. We may include finitely many extra coordinates of height \(o(W)\). As in [Round 3](repo-latest/docs/r3/height/backwards.md), take a diagonal field \(F\) of the coordinates over all fixed offsets and the subfield \(E\) of height \(o(W)\). The usual growth and denominator bounds are unchanged. Specifically
\[
 h(r_h)\le4\log n_h+o(W),\quad \log n_h\le (2/3)^{-h}W+O_h(1)
 \quad(h\le0),\qquad h(B)=O(W).
\]
Here \(h(\cdot)\) on rationals denotes logarithmic height. The first estimate follows from \(b_h\mid q\prod_{i<h} n_i^2\) over the actual preceding word and reverse greedy growth. The last follows from \(B\mid b_0n_0^2\). Each fixed offset has \(\log n_h\gg_h W\) by the same denominator and ceiling bounds.

**Lemma.** For every fixed \(i\le0\), \(n_i\) is algebraic over \(A_i=E(r_i,n_j:j<i)\).

**Proof.** Suppose \(i\) is the largest exception to the lemma, with \(x=n_i\). As in the [reduction to a curve](repo-latest/docs/r3/height/backwards.md#reduction-to-a-curve), choose a finitely generated \(K\subset A_i\) containing \(r_i,A\), large enough that all later roots are algebraic over \(K(x)\). The function \(B=A/(r_i-\sum_{j=i}^0 n_j^{-2})\) is then algebraic too. Let \(L=K(x,n_{i+1},\ldots,n_0,B)\), take the relative algebraic closure \(K'\) of \(K\) in \(L\), and consider its curve over \(K'\).

We specify why the same differential test applies. At an earlier cut \(h<i\), the base field in the [comparison at earlier cuts](repo-latest/docs/r3/height/backwards.md#extending-the-comparison-to-earlier-cuts) has the form \(B_h=\mathbb Q(e,r_h,n_h,\ldots,n_{i-1})\) with \(e\) a fixed finite tuple from \(E\), so \(K\subset B_h\) for all sufficiently early fixed cuts. Include the poles of the integer \(B\) in the resolved boundary and require \(B\) finite on the finite-place chart. These additional poles cost zero truncated contacts outside fixed bad primes. Use the positive residual in the formula for \(r_h\). The bounded greedy coordinates, their triangular derivative factors, and the estimate
\[
    h_{K_X+D}\le 2h(r_h)+o_h(W)
\]
are unchanged. In particular no terminal identity for \(n_0\) is needed here. In the notation of that comparison, if \(G\in L^\times\) passes its two chart tests (4) at a fixed tensor power, then \(h(G)=o(W)\) by first fixing \(h\), then sending \(h\) to \(-\infty\). A \(G\) nonconstant on the curve would put \(x\) algebraic over \(K'(G)\), contrary to \(G\in E\) and the choice of \(i\).

For degree greater than one over \(K'(x)\), exactly the [genus zero and one](repo-latest/docs/r3/height/backwards.md#genus-zero-and-one) and [higher genus](repo-latest/docs/r3/height/backwards.md#higher-genus) constructions provide such a \(G\). They use the curve, the earlier base differentials and the bounded defect at \(x\), all available here.

There is an additional case. Suppose \(L=K'(x)\). If any later integer coordinate \(n_j\) or \(B\) has a pole over a finite place of the \(x\)-line, take the irreducible polynomial \(f\in K'[x]\) cutting out that place. The logarithmic derivative \(G=f'(x)/f(x)\) is nonconstant. The [genus zero test](repo-latest/docs/r3/height/backwards.md#genus-zero-and-one) applies with an enlarged set of allowed poles. For clarity, for either earlier top form \(\beta=\alpha,\alpha_c\) the tensor identity is
\[
            G(\beta\wedge dx)^2
                  =(\beta\wedge d\log f)(\beta\wedge dx).
\]
On the real chart multiply the second factor by \(1+1/(r_i x^2)\) to replace \(dx\) by the differential of the bounded greedy defect \(x-1/(r_i x)\), as in that test. The scalar lies in \([1,2]\) at the sequence. Along the boundary the first factor is logarithmic. Outside the boundary a valuation nontrivial on \(B_h\) has zero residue for this first wedge, since all the earlier logarithmic arguments are units there and the earlier differentials restrict dependently. For a valuation trivial on \(B_h\), a zero or pole of \(f\) on the curve lies either at infinity of \(x\) or at the marked pole of a later integer coordinate. Both are in the boundary, so no horizontal pole outside it remains. This proves both chart tests and gives the contradiction.

All later roots and \(B\) are therefore polynomials in \(x\) over \(K'\). In the identity
\[
             r_i=x^{-2}+\sum_{j=i+1}^0 n_j^{-2}+A/B
\]
move every term constant in \(x\) to the left. At \(x=\infty\) the right side is zero. At the actual specializations it is strictly positive since \(x^{-2}\) remains and all terms are positive. This is impossible. \(\square\)

The same argument permits marking additional poles of coordinates integral at the specializations. For example, when \(r_j=a_j/b_j\) also has \(\log a_j=o(W)\), include \(a_j\) in the small field and \(b_j=a_j/r_j\) as an integer coordinate. This introduces no additional transcendence over the existing fields and no new contact budget.

An immediate consequence in any rank is a restriction at a cut ending just before a unit return. As for a terminal cut, the suffix is algebraic over the input at that cut and the fixed-offset past, together with \(E\). There is still no earliest offset for an induction in that past.

### Unbounded codimension from a single loss or jump

A different conclusion holds with a much weaker numerator test, now over the rational field. Keep the same ordinary segments and \(W=\log n_0\), with a positive outgoing remainder, but drop the hypothesis on \(A\). Suppose only that, for some fixed \(\delta>0\),
\[
                        a_1/a_0\le n_0^{\,1-\delta}.                \tag{5a}
\]
For every positive integer \(s\) there are a length \(l\), an exponent \(A_*>0\) and a threshold \(N_*\) such that all such segments with \(n_0>N_*\), \(n_0\ge q^{A_*}\) have their last \(l\) roots, including \(n_0\), in a fixed finite union of varieties of dimension \(\le l-s\).

First take a diagonal segment sequence with \(\log q=o(W)\), adjoining \(r_0\) along with the roots. Work with \(K_i=\mathbb Q(r_i,n_j:j<i)\), whose union with the last root now generates the entire diagonal field. Suppose \(n_0\) is independent over \(K_0\). Fix any earlier cut \(h<0\) and apply the [chronological inequality](repo-latest/docs/r3/height/chronological.md) on \(r_h,n_h,\ldots,n_0\), retaining \(n_0\) and using its single-index bound. Here are the changes for the positive endpoint. Include the final root among eligible independent indices, using the **positive** last defect \(v=n_0-1/(r_0 n_0)\in(0,2)\). Its triangular factors and the local forms are the same as at every other positive index. The earlier-factor principalization still only involves variables through the selected index. The terminal identity used to bound initial height in that proof is replaced by \(h(r_h)\le4\log n_h+o(W)\), which suffices to bound all fixed graph heights by \(O_h(W)\). No last-pair assertion from that note is used.

Writing \(R\) for the product of distinct primes of \(n_0\) absent from the numerator and denominator of \(r_h\) and all earlier roots in the segment from \(h\), the inequality gives
\[
          \log(n_0/R)+\log(2/v)\le2h(r_h)+o_h(W).
\]
Indeed the full single-index factor includes also the positive numerator of \(r_0n_0^2-1\), which can only increase the loss. Every prime of \(b_0\) divides the denominator of \(r_h\) or an earlier root, so \(\log g_0\le 2\log(n_0/R)\). As \(d_0\mid g_0\), the identity \(a_1/a_0=n_0v/(g_0d_0)\) gives \(\log(a_1/a_0)=W+o(W)\) by sending the fixed cut to the past after taking the sequence limit. This contradicts (5a).

Thus \(n_0\) is dependent over \(K_0\). [Degree descent](repo-latest/docs/r3/height/degree.md) now gives infinitely many dependent offsets. In detail, if there were an earliest dependent \(i\), its own root would be an algebraic approximation of some finite degree \(d\). Consecutive independent predecessors would force \(d\ge2^a\) for every \(a\). The local comparison, residue and trace steps in that argument require only the growing past with its small incoming height, the bounded defects and integrality of roots. They are unchanged on adjoining \(r_0\), which is expressible from the incoming value at every earlier cut and the roots there. In particular no condition at \(r_1\) enters those steps. At a sufficiently early cut \(h\), the relations of \(s+1\) dependent offsets use only \(r_h\) and earlier roots since that cut. Adjoining \(r_h\) costs at most one transcendence degree, giving dimension at most \(1-h-s\) for this root window. The [same finite-window diagonal argument](repo-latest/docs/r3/height/degree.md#from-offsets-to-finite-varieties) now applies to the class of segments satisfying (5a), proving the finite-union assertion.

For interpretation, when the following root \(n_1\) is taken, \(v=n_0^3 r_1/(1+n_0^2 r_1)\). Consequently
\[
 \log(a_1/a_0)=4\log n_0-2\log n_1-\log(g_0d_0)+O(1).
\]
Either \(g_0d_0\ge n_0^\epsilon\) or \(n_1\ge n_0^{3/2+\epsilon}\) implies (5a) for some fixed \(\delta>0\) at large \(n_0\), by ordinary greedy growth. This conclusion does not require a terminal word, a rank-one condition or a quartering past.

## 4. Excluding a small numerator after a long quartering run

We prove (1). The index convention now places 0 at the **departure**, with \(x=n_0,\ Q=\sqrt{s_0}\), and \(u=x/Q\). Suppose there are runs of lengths tending to infinity, with fixed \(k\ge3\) reached and \(\log a_k=o(\log x)\). Use the preceding lemma up to the root \(n_{k-1}\), with outgoing \(A/B=r_k\). Include \(a_k\) in the negligible field and \(b_k\) among the integer coordinates.

To check the scales, start the segment inside the run with a number of quarterings tending to infinity before the departure. Its incoming denominator is at most the square of that first root, hence has log \(o(\log x)\) by reverse greedy growth. Also \(\log n_{k-1}\asymp_k\log x\) by the fixed number of ceiling and denominator bounds from \(r_0=1/(x^2-Q^2)\). As in the [departure reduction](REACHABILITY.md#reduction-to-a-single-departure), \(Q\in E\) since \(Q_{-h}=2^hQ<n_{-h}\) for every fixed \(h>0\). Thus every predecessor belongs to an algebraic extension of \(E(x)\) by \(u_{i+1}=2u_i^2-1\) with \(u_i=n_i/Q_i\) for \(i<0\). The lemma applied successively shows that the entire field has rank one over \(E\).

Use the [rank-one curve reduction](repo-latest/docs/r3/core/backward.md) with all integer coordinates, including \(b_k\). It only uses their integrality, bounded heights and TV, and supplies the same one- or two-pole alternatives. We explain the sign issue created by a positive endpoint. A single coordinate \(b_k\) at the end would not automatically have positive leading sign at the opposite pole.

On the earlier curves the argument in [the two models at departure](REACHABILITY.md#reduction-to-a-single-departure) applies to \(u\) and to \(u_{-1}\). Indeed in the two-pole case both poles are conjugate over \(E\), by the same integral-coordinate argument, and the Chebyshev recursions force the same representation \(u=(T+T^{-1})/2\), with \(T\) a positive constant times a positive integral power of the oriented parameter. The degree argument proving \(u^2-1\) square after base change only needs the past roots. In the one-pole case all the selected roots through \(n_{k-1}\) can be expressed polynomially in a sufficiently early \(u_h\) by the polynomial-part induction there. The coordinate \(b_k\) is then rational in \(u_h\), with no finite poles since \(u_h\) has only the single pole and all these integer coordinates have their poles there. Thus it too is a polynomial. We may work on the real ray \(u_h>1\) in this case and on the positive parameter ray in the two-pole case, over the ordered real closed coefficient field used in that reduction.

At the selected pole, \(b_k\) is positive by specialization. Consider
\[
      \frac1{Q^2(u^2-1)}=\sum_{h=0}^{k-1}\frac1{n_h^2}+\frac{a_k}{b_k}.
                                                                  \tag{6}
\]
On the component \(u_h>1\) or \(T>1\) starting at the selected pole, the left side is finite at every interior point. If \(b_k\) or any of the displayed roots first vanishes there, approaching that point from the end all terms are positive and at least one becomes unbounded, a contradiction. There are only finitely many candidate zeros. This argument uses only signs of rational functions at a point and on one adjacent interval. Hence no displayed root can vanish on this component.

**An opposite-pole test.** In the two-pole model use \(T\) as above, or the corresponding \(T'\) for \(u_{-1}\). Suppose a step \(l<k\) satisfies the following conditions on the opposite component \(0<T<1\) (respectively \(0<T'<1\)).

* The incoming \(r_l\) is finite and positive throughout, tending to positive infinity at \(1\), and \(n_l\) has a nonzero finite value there.
* The outgoing \(r_{l+1}\) is negative near \(0\).

These conditions are impossible. If \(l+1<k\), the greedy bound \(0\le n_{l+1}^2-1/r_{l+1}<2n_{l+1}\) at the actual points forces the pole order of the difference at the selected pole to be at most that of \(n_{l+1}\). The same order bound holds at the opposite pole by conjugation, since all functions are over \(E\). The root has a pole at both ends. Thus \(1/r_{l+1}\) has leading term \(n_{l+1}^2\) and is positive near the opposite pole. If \(l+1=k\), the residual fraction \(a_k/b_k=r_l-1/n_l^2\) is positive near \(1\) on that component. Starting there in \(r_l=1/n_l^2+a_k/b_k\), the first-zero argument from (6) excludes every zero of \(b_k\) and \(n_l\) in the open interval, so \(a_k/b_k\) stays positive. This proves the test. In particular we never assume a sign at the conjugate pole for the final integer \(b_k\).

**Third root.** Use the expansions from [the second- and third-root calculation](REACHABILITY.md#the-second-and-third-roots). They rely only on the past, the pole models and the greedy bounds up to the stated root. Write \(y=n_1,\ z=n_2,\ e=y-Q(u^2-1/2),\ K=2e/Q,\ c=(K-1)/2,\ \lambda=c^2/K\). We have \(0<e<1,\ 0<K\le1\). If \(\sqrt K\notin E\), that calculation forces the two-pole model and
\[
  z=\frac Q{\sqrt K}v(u^2+c-\lambda/2)+f,\qquad
  r_2=\frac{Ku^2+c^2}{Q^2u^2(u^2-1)(u^2+c)^2},\quad
  v=(T-T^{-1})/2,\quad f\in E.
\]
Here \(c<0\). At large \(u\), the positive inverse root has expansion on either ray
\[
    r_2^{-1/2}=\frac Q{\sqrt K}|v|
      \big(u^2+c-\lambda/2+(3\lambda^2/8-c\lambda/2)u^{-2}
                                 +O_E(u^{-4})\big).
\]
The first omitted coefficient in \(z-f\) is strictly positive. On the selected ray greediness therefore forces \(f>0\), including exclusion of equality. On the opposite ray near \(T=0\), \(z\) is negative and \(|z|<r_2^{-1/2}\), giving \(r_3<0\). But \(z=f\ne0\) at \(T=1\), and \(r_2\) is positive and finite for \(0<T<1\) with a pole at 1. This violates the opposite-pole test with \(l=2\).

Hence \(\sqrt K\in E\). The remaining calculation in the linked proof, from its formula (12) onward, only needs exclusion of a zero of \(z\) on the **selected** component with \(u>1\). It gives \(Q=1,\ y=x^2,\ z=x^3-(x-1)/2\) with \(x\) odd. Now
\[
 r_3=\frac{4x^2-3x+1}{4x^4(x-1)z^2},\qquad
 2z=(x+1)(2x^2-2x+1).
\]
The numerator polynomial is coprime over \(\mathbb Q\) to \(x(x-1)(2z)\), so reduction removes at most a bounded factor by Bézout. Hence \(\log a_3=(2+o(1))\log x\), settling \(k=3\).

**Fourth root.** For \(k\ge4\), [the fourth-root calculation](REACHABILITY.md#the-fourth-root) forces the two-pole model, with \(u'=u_{-1}=(T'+(T')^{-1})/2,\ v'=(T'-(T')^{-1})/2,\ x=2(u')^2-1\). In its notation,
\[
 n_3=\sqrt2\,v'P(x)+g,\qquad
 r_3^{-1/2}=\sqrt2\,|v'|\left(P(x)+\frac{9005}{262144x}+O_E(x^{-2})\right)
\]
near the two ends, with \(P\) monic of degree four and \(g\in E\). The positive omitted coefficient again forces \(g>0\) at the selected end and \(r_4<0\) near \(T'=0\). Yet \(n_3=g\ne0\) at 1 and the formula for \(r_3\) above shows it is finite and positive throughout \(0<T'<1\) and has a pole at 1. The opposite-pole test with \(l=3\) finishes the contradiction. This proves (1) by taking a diagonal sequence with normalized log numerator tending to zero if no uniform positive exponent exists.

### The first two possible restarts

For completeness these require only arithmetic. During a departure after arbitrarily long runs \(Q=x^{o(1)}\), and the greedy root \(y\) following \(x\) satisfies
\[
      y=x^2/Q-Q/2+e,\qquad 0<e<1 .
\]
The inverse root is \(x\sqrt{x^2-Q^2}/Q=x^2/Q-Q/2-O(Q^3/x^2)\), strictly below the displayed main term. A negative \(e\) is impossible by its denominator \(2Q\), zero would give another quartering, and a terminal equality at \(y\) is impossible as well. Put \(M=2Qe\in\mathbb Z,\ K=M/Q^2,\ c=(K-1)/2\). In particular \(0<M<2Q\). Directly,
\[
         s_1=Kx^2+Q^2c^2,\qquad 4Q^2s_1-4QM y=Q^4-M^2.               \tag{7}
\]
A quartering at 1 would give \(s_1=R^2,\ R\mid y^2\), whence \(s_1\mid y^4\) and \(\gcd(s_1,y)\ge s_1^{1/4}=x^{1/2+o(1)}\). By (7) the gcd divides \(Q^4-M^2\), of size \(x^{o(1)}\) unless zero. Equality \(M=Q^2\) forces \(Q=1\). Then \(s_1=x^2\) with \(x=n_{-1}^2/2-1\) odd, impossible since its square root must be even.

For a quartering at 2 we need \(a_2=1\). The expression
\[
 r_2=\frac{Ku^2+c^2}{Q^2u^2(u^2-1)(u^2+c)^2}
\]
has coprime numerator and denominator polynomials if \(K\ne1\). Indeed the numerator root in \(u^2\) is different from \(0,1,-c\). Substitute \(u=x/Q\) and clear coefficient denominators using \(Q,M\). The integer polynomials have bounded degree and coefficients \(x^{o(1)}\), so their nonzero resultant has size \(x^{o(1)}\) and bounds the common factor at \(x\). The unreduced numerator has size \(x^{2+o(1)}\). This rules out \(a_2=1\). If \(K=1\), then \(Q=1,\ y=x^2,\ z=x^3-(x-1)/2\) by the [explicit arithmetic at departure](repo-latest/docs/r3/audit/departure.md), using only oddness of \(x\) for this ceiling. In this case
\[
       4s_2=(x+1)(4x^2-3x+1).
\]
A quartering would force \(s_2\mid z^4\), impossible since \(4x^2-3x+1\) is coprime as a polynomial to \(2z\) and is unbounded.

For any fixed \(j\ge3\) a restart gives \(a_j=1\) and contradicts (1). This proves the stated separation for every fixed gap. Equivalently, given \(B_0\ge1\) there exists \(R(B_0)\) such that after any maximal run of at least \(R(B_0)\) quarterings the next run, if present, is separated by at least \(B_0\) failures. Otherwise some fixed forbidden gap would recur along arbitrarily long runs.

## 5. Paying for long runs and proving (2)

Fix a large real \(K_0\), set \(t=\lfloor L_\ell-K_0\rfloor\), and discard exactly the common overshoot exception of [the prefix estimate](LATE_BINS.md#the-common-prefix-estimate). Its cost over **all bins together** is \(O(\ell\exp(-(3/2)^{K_0}))\), with an absolute constant. All remaining stops in these bins have \(m>t\) and \(U_{t+1}\le2\log\ell\), since true denominators are bounded by the product denominators there. Every root in this tail tends uniformly to infinity with \(\ell\) for fixed \(K_0\). By (5),
\[
             m-L_\ell-\log_2 x_j\ \ge\ \gamma d-K_0-2.               \tag{8}
\]

This already gives a larger allowance on words with frequent failures. If \(d\ge\rho(m-t)-O(1)\) for fixed \(0<\rho\le1\), then (5) gives
\[
 m-L_\ell-\log_2 x_j\ \ge\
    \frac{\gamma\rho}{1-\gamma\rho}\log_2 x_j-O_\rho(1)-K_0
\]
with the bounded error also depending on the one in the hypothesis. Hence (2) holds on this subclass with \(D(1+Z)\) replaced by any smaller fixed positive multiple of \(\log_2 x_j\) than the displayed coefficient. For example a bound \(R\) on all runs implies the frequency condition with \(\rho=1/(R+1)\), by \(m-t-2\le d+R(d+1)\). This restricted estimate only uses H and the common prefix bound. When applying the frequency condition to a fixed subclass for all choices of the prefix parameter, the bounded error may depend on that parameter.

Now remove the frequency restriction and consider any sequence of stops outside the common prefix exception, with \(\ell,x_j\to\infty\). We have \(d\to\infty\). Otherwise the tail length still tends to infinity by (5). Extracting a diagonal subsequence at the terminal root would give only boundedly many failures in all fixed negative offsets where three remainders are available. Hence there would be an infinite past of quarterings, excluded by [the moving-stop proposition](REACHABILITY.md#no-infinite-past-of-exact-quarterings), since \(\log\ell=o(\log N)\).

We claim the stronger relation
\[
                         Z(\ell,x_j)=o(d).                           \tag{9}
\]
A run of \(r\) quarterings starting at \(i\) obeys \(2^r\mid Q_i\) and \(Q_i^2<2n_i\), so
\[
                 U_{i+r}\le 2^r U_i\le\sqrt 2\, e^{U_i/2} U_i.
\]
Thus a single iteration of \(T\) bounds all the growth through one run. Fix \(B_0\) and take \(R=R(B_0)\) from separation. Divide the indices \(t+1,\ldots,m-2\) into runs and failures, allowing the first run to be a truncation of one starting earlier. The number \(s\) of runs of length at least \(R\) is at most \(1+d/B_0\), since each such run before another has at least \(B_0\) intervening failures. There are at most \(d+1\) runs of any length. The total number of other indices, including the final two steps through \(U_{m+1}\), is at most
\[
                        P=R(d+1)+d+2.
\]
Begin with \(Y=2\log\ell\) and inflate this upper bound by \(b=\lceil\log_2(P+1)\rceil\) iterations of \(T\). This reaches at least \(P\) since \(T(Y)\ge2Y\) for \(Y>0\). Whenever the current upper bound \(Y\) is at least \(P\), a stretch of at most \(P\) arbitrary steps costs at most one more iteration by \(2^P Y\le T(Y)\). There are at most \(s+1\) such stretches between and outside the long runs, plus \(s\) long runs. Monotonicity now gives
\[
          x_j\log\ell\le U_{m+1}\le T^{\circ(b+2s+1)}(2\log\ell),
   \qquad Z(\ell,x_j)\le b+2s+1.
\]
For fixed \(B_0\), \(b=O_{B_0}(\log(d+2))\). Thus the limsup of \(Z/d\) is at most \(2/B_0\). Only now let \(B_0\) tend to infinity. This proves (9) without uniform constants in the moving varieties.

By (8) and (9), on that sequence
\[
           \frac{m-L_\ell-\log_2 x_j}{1+Z(\ell,x_j)}
                         \longrightarrow+\infty .
\]
For each fixed \(D,K_0\) this excludes all nonexceptional witnesses when both \(\ell\) and \(x_j\) are sufficiently large, by contradiction along a sequence. The common exceptional bound gives (2) on taking first the indicated limits in \(\ell,A\), then sending \(K_0\) to infinity.

## 6. Scope for the singular family and remaining gap

The singular family has an explicit long initial run. Its existing [forward theorem](repo-latest/docs/r3/audit/all_genera.md) and [saturation estimates](repo-latest/docs/r3/audit/saturation.md) already give more detailed information at each **fixed** depth after that particular departure. The separation argument applies to arbitrary later long runs as well. It supplies no upper bound on the number of steps between them, so the lower bound \(\log N/(\sqrt q\log q)\to\infty\) on a hypothetical terminating subsequence remains compatible with this analysis.

The moving-endpoint lemma survives in high rank. The transition to a rank-one curve in (1) uses the entire fixed-offset Chebyshev past, which an arbitrary moving stop need not possess. In particular (1) says nothing about a small numerator first occurring at an offset drifting out of each fixed window. Equations (5) and (9) give lower bounds on excess. A word staying near growth exponent \(3/2\) for many steps may have far greater excess than (2) permits. No upper bound below \(1/30\) for the unrestricted normalized sum, unconditional disproof, or conditional disproof follows.
