# Which height comparisons detect a late termination?

All logarithms are natural except for the bit estimates in the first ATG manuscript. The three PDFs used here are the supplied [ATG](../../atg-ref/atg.pdf), [simultaneous adelic comparison](../../atg-ref/sim-adelic.pdf) and [absolute spectral heights](../../atg-ref/spec-height.pdf). The OpenAI collection [describes its verification scope](https://github.com/openai/math/blob/main/lean/docs/383.md) separately. The comparator challenges are specifications of the external results. We use the stated inequalities below as mathematical inputs, without treating the comparator declarations themselves as local Lean proofs. The [repository cautions about differing verification stages](https://github.com/openai/math). The elementary size calculations here can be checked independently.

## 1. Sharp higher abc forces an exceptional suffix at every large scale

Take a terminating reduced \(p/q\) in a fixed compact subinterval of the lower admissible window away from zero, for instance \(I=[1/20,1/12]\). Use the last \(m\) roots in **forward** order \(x=t_1<\dots<t_m=N\). Let \(r=a/b\) be their sum of reciprocal squares in lowest terms, \(L\) their lcm and \(L_-\) the lcm of all preceding roots. Set \(u_j=L/t_j\), \(S=\sum u_j^2=L^2r\). The integer vector
\[
                      (u_1^2,\ldots,u_m^2,-S)                       \tag{1}
\]
is primitive since the \(u_j\) have common gcd 1. Its projective log height and radical over \(\mathbb Q\) satisfy
\[
        h=\log S=2\log L+\log r,\qquad
        R\le \log\operatorname{rad}(La)\le\log L+\log a.             \tag{2}
\]
Indeed \(b\mid L^2\), so each prime dividing \(S\) divides \(L\) or \(a\). For the full word, \(r=p/q\), and (2) becomes \(h=2\log L+O_I(1)\), \(R\le\log L+\log q+O_I(1)\). Multiplying through by a redundant factor \(q\) would leave both projective quantities unchanged.

The [sharp higher abc statement](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SharpHigherABC.lean#L50-L63) gives, at fixed \(m\ge2,\ \epsilon>0\), a nonzero homogeneous polynomial \(P_{m,\epsilon}\) on the first \(m\) entries. Off its zero set \(h\le (1+\epsilon)R+O_{m,\epsilon}(1)\). Here both fields are \(\mathbb Q\), the relative degree is 1, the ramification charge is 0 and the base cost is 1. For \(m=2\) the polynomial is 1. For larger \(m\) even positivity of all first entries and absence of vanishing proper subsums do not remove the exceptional set. The implicit constant and polynomial depend on the length. In particular one cannot just put the full unbounded length into the inequality and discard that dependence.

**Fixing the length eliminates the latter problem.** Reverse growth on the preceding roots gives
\[
 b\le q L_-^2\le qx^{4+o(1)},\qquad a=br\le qx^{2+o(1)},\qquad
 x\le4N^{\rho},\quad \rho=(2/3)^{m-1}.
\]
We used \(x^{-2}\le r\le2x^{-2}\) for large \(x\). For a bounded first root the same estimates with an extra constant follow from finitely many preceding words. The suffix lies in the ordinary regime for \(I\), since the first root is at least 4 and the strict predecessor test propagates there. The bound by \(4N^\rho\) follows by iterating \(n_{\rm next}\ge n^{3/2}/2\).
Outside the hypersurface, (2) gives
\[
  (1-\epsilon)\log L\le(1+\epsilon)\log q+
                        (4+2\epsilon+o(1))\log x+O_{m,\epsilon,I}(1).
\]
Hence
\[
 \big(1-\epsilon-(4+2\epsilon)\rho-o(1)\big)\log N
                 \le (1+\epsilon)\log q+O_{m,\epsilon,I}(1).       \tag{3}
\]
The limiting cutoff exponents for \(m=5,6\) are respectively \(81/17,\ 243/115\). These are limits as \(\epsilon\downarrow0\), so use strict inequalities. At \(N\ge q^{7/3}\), \(m=6\), \(\epsilon=1/100\), the margin is
\[
             1-\epsilon-(4+2\epsilon)\frac{32}{243}
                         -(1+\epsilon)\frac37>0 .
\]
For every fixed length below six the number of possible inputs in \(I\) on a prime denominator is \(o(\ell)\), uniformly in \(N\), by the fixed-depth argument below.

Thus every sufficiently large instance in the tail with at least six roots obeys the **same exact polynomial equation**
\[
          P_{6,1/100}(t_1^{-2},\ldots,t_6^{-2})=0.               \tag{4}
\]
The substitution is nonzero as a rational function in independent variables. This also holds for any fixed longer suffix with its corresponding polynomial. For \(\ell\equiv3\bmod4\) the pointwise lower bound \(N\gg\ell^{9/4}\) suffices in (3) for \(m=6\) and the same \(\epsilon\). Equation (4) constrains all depths simultaneously. It has yet to give a saving for the count *inside* the exceptions.

**Fixed depth, no cutoff on the root.** Here is a direct quantitative argument, used also to avoid any ambiguity about short words. For fixed \(k\) and \(\ell\) put \(T_0=1\), \(T_j=\ell^{\gamma_j}\), \(1\le j\le k\). Take \(\gamma_j=2^{j-1-k}\), so \(\sum_{j=1}^k\gamma_j<1\) and \(2\gamma_j>\sum_{i<j}\gamma_i\). A word finishing within \(k\) steps whose roots obey these bounds has at most \(\prod_{j\le k}T_j\) choices at each possible length. If the first excessive root is at step \(j\) (one-based), there are at most \(\prod_{i<j}T_i\) earlier prefixes. The input is within \(O(T_j^{-2})\) of that prefix sum since a first excessive root far above its predecessor is ordinary. There are \(O(1+\ell T_j^{-2})\) fractions on that denominator in such an interval. The union bound gives \(O_k(\ell^{1-2^{-k}})\) inputs in all, with \(k\) fixed. This elementary argument holds for every denominator. It does not permit a summation over arbitrary lengths.

**What the two Vojta variants change.** Applying [truncated Vojta](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292) to the sum hyperplane in \(\mathbb P^m\) with boundary the \(m+1\) coordinate sections recovers the same main terms. The hyperplane is \(\mathbb P^{m-1}\), the sections are in general position and \(K+D\) has degree one. The finite counting term is \(R\) up to fixed bad primes, and the discriminant contribution is zero over \(\mathbb Q\). On an exceptional subvariety the reduced inverse boundary and its log canonical class have to be recomputed. [Relative truncated Vojta](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/UnboundedVojta.lean#L285-L299) allows a varying base field, still with a fixed variety, a bound on relative point degree, a proper exceptional set and an additive cost \(C[F:\mathbb Q]^u(1+\log|\Delta_F|/[F:\mathbb Q])\) in addition to relative ramification. For the same rational tuple the height is unchanged. Ramification can reduce the finite radical, and its cost matters. At a rational prime in the radical the local loss on passing to a field \(F\) is
\[
 \left(1-\frac{\sum_{v\mid p}f_v}{[F:\mathbb Q]}\right)\log p
   =\frac{\sum_{v\mid p}(e_v-1)f_v}{[F:\mathbb Q]}\log p.
\]
The sum of these losses is at most \(\log|\Delta_F|/[F:\mathbb Q]\) by the lower bound \(e_v-1\) for the different exponent. This is already within the base cost (the implicit constant can be taken at least one). Passing from \(F\) to a further extension charges the analogous relative losses directly in the relative ramification term. This base change gives no uniform saving from the stated comparison. The effective version can provide exceptional equations. Counting or excluding their solutions is a separate task. A case where this last step **does** work is [the four-term theorem H](POWER.md).

## 2. Effective abc on one step and on the final pair

We distinguish the two conventions for the question's symbols. Write \(r=a/M^2\) in minimal square-denominator form, \(n\) for the current root, \(g=(n,M)\), \(e=n/g,\ m=M/g,\ s=n^2-1/r\). At a nonterminal step with next minimal numerator \(b\) and cancellation \(d\), the [verified transfer](../../proofs/GreedyTransfer.lean) gives
\[
             ae^2=m^2+d^2 b,\quad d\mid g,\quad (d,me)=1,\quad
             as=(gd)^2 b.
\]
In the other convention, with \(L\) the preceding lcm, \(A=qL^2r\in\mathbb Z\) and \(D=An^2-qL^2=A s\). In fact \(qD=(qL/M)^2 (gd)^2 b\), since \(M\mid qL\). The gcd \((D,n^2 L^2)\) can include old factors from this representation. The pointwise conjecture uses \(s,g\) of the minimal representation.

Let \(f=(a,m^2)\). Minimality implies \(f\mid m\), and since \(e\) is coprime to \(m\) this is exactly the gcd in the triple. Also \(f\mid b\). Apply [EffectiveABC](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean#L14-L32) to \(m^2/f+d^2 b/f=C=ae^2/f\). For \(\delta>0,\ \tau=\delta/(1+\delta)\), the [explicit inequality](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean#L59-L69) gives
\[
 C^{1-\tau}\ll_\delta \operatorname{rad}\big((m^2/f)(d^2 b/f)C\big)
       \le m e (a/f)d(b/f).
\]
The constant in the unpowered inequality is \(3^H\), with \(\eta_0=\delta/(1+2\delta),\ w=2^{\lceil64000/\eta_0\rceil},\ D_0=2^{w^{50}},\ H=2^{D_0^3}\). The main issue is the direction of the size estimate even allowing ideal constants. Dividing by \(C\) and using \(m/e<\sqrt a\) gives
\[
                 g^2 d f\ll_\delta a^{3/2}s C^\tau .             \tag{5}
\]
But \(b\ge f\) already gives \(g^2 d^2 f\le a s\). Thus the conversion of radicals to sizes in (5) loses at least a factor \(\sqrt a\, d\) before the exponent loss. The true radical may be smaller, but uniform control of that gain is missing. At the illustrative sizes \(a\asymp n^2,\ s\asymp n,\ g=d=f=1\), the abc left side before the \(\delta\)-loss has size \(n^4\), the crude radical upper bound \(n^8\). Neither \(s^2\ge n\) nor \(g^8\le n\) follows by this comparison. At the terminal subtraction \(s=0\), a summand vanishes and the triple is inadmissible.

For the final two roots \(x<N\) let \(g=(x,N), A=N/g,B=x/g\). Their incoming remainder is
\[
      r=\frac{A^2+B^2}{g^2 A^2 B^2},\qquad
      P=\operatorname{num}(r)=\frac{A^2+B^2}{(A^2+B^2,g^2)}.
\]
Only primes of \(g\) can disappear from the numerator. The coprime triple \(A^2+B^2=C\) gives
\[
            N/x=A/B\ll_\delta A^{2\tau}\operatorname{rad}(gP).
\]
The rough substitution \(\operatorname{rad}(gP)\le gP\) loses even to the elementary \(A/B\le g\sqrt P/B\). There is no resulting upper bound for the largest root. No prime-by-prime conclusion about a new square congruence follows from an aggregate radical. In particular a maximal pair at prime \(r\nmid q\) gives a congruence modulo \(r^{2(e-f)}\) after stripping the maximal power \(r^e\), where \(f\) is the next outside valuation. The factor \(e-f\) comes from subtracting the other terms, with no abc input.

## 3. Explicit tensor tests

**ATG, two simultaneous errors.** Theorem 1.1 and Corollary 1.2 of [ATG, pp. 2–3](../../atg-ref/atg.pdf#page=2) test products of shared indices against a dyadic approximation, a modular error divisible by \(2^Q\), and a small Frobenius error. For a one-entry scalar the shared-index cost is zero. Tensoring copies of a scalar keeps that cost zero. Simply putting copies of the scalar on a nonzero shared diagonal charges the same shared dimension to the tensor and the target. The norm error in a greedy step relative to \(1/n^2\) is \(O(1/n)\), at most a constant times that size in the ordinary regime. The prime constraints are at many unrelated primes and give no large common dyadic precision. In particular a numerator with odd factors is not converted into a dyadic congruence by this operation.

The archimedean transfer theorem 16.4 needs additional archimedean places of positive weight with cheaper certificates. Over \(\mathbb Q\) there are none. For [Theorem 16.7, pp. 82–83](../../atg-ref/atg.pdf#page=82), the chosen finite place, low-cost approximations on complex sheets, and superpolynomial ratio of approximation bits \(Q\) to parameter \(P\), with height at most \(P\) times a polynomial in the auxiliary parameter, are all substantive. The ordinary nonzero congruence witnesses here are integers of \(O(\log N+\log q)\) bits for fixed-length suffixes. Their valuation bits cannot exceed their bit lengths. This gives no such precision-to-height separation or low-cost polynomial certificate. An exact zero witness alone carries no nonzero rank.

**Simultaneous comparison with diagonal data.** Use the matrix case of [sim-adelic, pp. 1–3, Theorem 1.3](../../atg-ref/sim-adelic.pdf#page=1) at scale \(\lambda>0\). For the diagonal matrix with entries \(u_i^2\) in (1), local Smith valuations are their sorted valuations. Jensen's inequality bounds the total loss by
\[
 \sum_p\log\frac{m}{\sum_i p^{-2\lambda v_p(u_i)}}
 \le 2\lambda\left(\log L-\frac1m\sum_i\log t_i\right).
\]
The allowed right side \(\lambda\log\|T\|_F\) is at least \(2\lambda(\log L-\log x)\). The difference is at least \(2\lambda\log(N/x)/m\). This encoding is insensitive to cancellation in \(S\).

**A matrix that does detect the whole sum.** To include all the cancellations, start with \(C_1=[u_1]\) and recursively form
\[
  C_{j+1}=
  \begin{pmatrix} C_j&u_{j+1}I\\-u_{j+1}I&C_j^\top\end{pmatrix}.
\]
Then \(C=C_m\) has size \(d=2^{m-1}\) and \(CC^\top=S I\). At every prime dividing \(S\), its rank modulo that prime is \(d/2\) for \(m\ge2\). The image is totally isotropic for a nondegenerate dot product, so the upper bound is \(d/2\) also in characteristic two. A unit last coefficient gives a unit block attaining the bound. If the last coefficient vanishes, the previous sum also vanishes and the two diagonal blocks give the rank by induction, since some coefficient is a unit by primitivity. For \(m=2\) at least one coefficient is a unit and both must be. Thus half the Smith valuations are zero. The inverse \(C^\top/S\) bounds each valuation by \(v_p(S)\), and the determinant forces every remaining valuation to equal that maximum.

Consequently the total loss is **exactly**
\[
 \sum_{p\mid S}\log\frac2{1+p^{-\lambda v_p(S)}}
   =\frac{\lambda}{2}\log S-
        \sum_{p\mid S}\log\cosh\!\left(\frac{\lambda v_p(S)\log p}{2}\right).
\]
The comparison allows \(\frac{\lambda}{2}(\log S+\log d)\). The slack is nonnegative for every scale, identically for every primitive vector. Extraordinary prime cancellations can only increase the convexity loss at fixed total \(\log S\). This is a direct test of a placed tensor capturing the entire norm square.

Finally [sim-adelic, §1.4 and Theorem 13.7](../../atg-ref/sim-adelic.pdf#page=6) give a full window increment when a nonconstant coefficient has rescaled valuation zero. The fresh variables in that theorem are independent over the full rings. The tuple of inverses of actual greedy roots subject to a sum congruence is not such a sample. Applying a product of independent local probabilities to these tuples would need a separate counting theorem.

## 4. Spectral height and the first two layers

[Theorem 1.1 of spec-height, pp. 1–2](../../atg-ref/spec-height.pdf#page=1) requires an algebraic **nonrational** mark. At an unramified place with nonzero order \(m\) in the integral chart, \(c=m\log p\), and \(d=(m-1)\log p\) if \(p\nmid m\), \(d=m\log p\) otherwise. At a ramified place \(d\) can be negative. Thus replacing \(d\) by \(c\) at every place would strengthen the left side without justification.

For a legitimate nonrational test of the last pair take \(z=\mathrm i(A/B)^2\) in \(\mathbb Q(\mathrm i)\). For coprime odd squarefree \(A,B\), the places over 2 see a unit and both layers are zero. Indeed the Teichmüller system for \(\mathrm i\) itself lifts the relation \(\mathrm i^2=-1\), so its first derivative vanishes. The odd rational unit has integral derivative already over \(\mathbb Q_2\), and one can use product lifts. Every prime dividing \(AB\) contributes \(\log p\) after summing local degrees, since \(b_2(2\log p,\log p)=\log p\). The comparison becomes
\[
           \log(AB)<\log(A^4+B^4)-0.8588 .
\]
For \(A\ge B\) the slack is at least \(2\log A-0.8588\). At an unramified simple zero the contribution would be zero. With higher powers the crude \(b_2\le c\) already gives upper size \(2\log(AB)\), compared with \(\log(A^4+B^4)\). This test sees the orders of the ratio, losing the common gcd. Introducing square roots at ramified primes can cost a negative second layer, as the paper's \(t^2=p\) example shows.

**A stable test with the rational mark itself, including metric optimization.** Use [Theorem 2.1](../../atg-ref/spec-height.pdf#page=7) with the single mark \(P=[B^2:A^2]\), order two on \([1,2)\) only, and \(A\ge B>0\) coprime. This time arbitrary prime powers are allowed. At primes of \(A\) use the flag \(\alpha=[1:0]\), at primes of \(B\) use \(\beta=[0:1]\), and use zero weights and a coordinate flag elsewhere. Write \(u,v\) for the respective sums of nonnegative weights. The mark mass is \(2\int_1^2 z^{-2}dz=1\), so stability means \(u+v\ge1,\ |u-v|\le1\). In particular the unconstrained attempt \(w_p=\log p\) at every prime of squarefree \(AB\) violates balance when \(\log(A/B)>1\).

There are no interactions between slots at \(z\) and \(p^j z\), \(j\ge1\), on this half-open interval. By the paper's Lemma 2.4 the local integrand is \(\min(z w_p,d_p,2c_p-z w_p)\) against \(dz/z^2\). Use the first piece at primes of \(A\) and the third at primes of \(B\), where \(\sum c_p=2\log B\). The total finite gain is at most
\[
                     2\log B+(\log 2)(u-v).                     \tag{6}
\]
With a common real determinant-one metric \(L\), the three height terms total \(h_L(P)+u h_L(\alpha)+v h_L(\beta)\). By the determinant inequality for pairs of rows this is at least
\[
         (1+u-v)\log A+(1+v-u)\log B .                          \tag{7}
\]
In fact multiply the three log determinant inequalities for \(P,\alpha\), \(P,\beta\), \(\alpha,\beta\) by \((1+u-v)/2,(1+v-u)/2,(u+v-1)/2\), respectively, all nonnegative. The primitive integral representatives have no finite contribution to their heights. The archimedean interaction terms in Theorem 2.1 are fixed constants independent of \(A,B,u,v,L\) for this profile.

The lower bound (7) minus (6) equals
\[
       \log 2+(1+u-v)\big(\log(A/B)-\log 2\big).
\]
It is at least \(\log2\) for \(A/B\ge2\). This proves no positive logarithmic excess of the finite gains over the height cost is available from this profile, even with optimized metric and arbitrary stable choices of the weights. The calculation does not rule out other marks, other profiles, or a higher tensor construction.

## 5. Consequence for the all-depth question

For fixed \(q=\ell\), (4) is an algebraic restriction for every sufficiently late endpoint under the stated six-root hypothesis. No count of points on that hypersurface is implicit in (3). In particular, even an estimate of the form \(C\ell^{-c}N^\gamma\), \(\gamma>0\), cannot be summed at \(N=2^j\ell^{7/3}\). The matrix and spectral tests above supply no factor decaying in \(j\). The [valuation counts](../slices/findings.md) and their audit give the distinct finite-cutoff results. Algebraic independence statements about exponentials of linearly independent logarithms, such as Schanuel's conjecture, would also require a new connection to this rational additive identity and its rounding rule. No such implication is assumed.
