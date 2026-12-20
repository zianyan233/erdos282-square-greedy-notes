# Counting with a residue test at each cut

**Open.** I obtained two restricted counts and a stronger lower bound at the long consecutive prefix. The unrestricted sum over all terminal heights remains uncontrolled. The arguments below are on paper. The [replay](counting/check.py) and [saved output](counting/check.log) check finite arithmetic.

* For \(p/q\in I=[1/20,1/12]\), one may sum over **every** terminal height while bounding the part of the product of roots supported outside a small, prescribed set of primes. With that part at most \(q^c\) the number of terminating numerators is at most \(q^{c/3+o(1)}\). The set may grow slowly and must include all input primes. A stronger version counts each large prime just once in a weighted lcm, even with arbitrarily many occurrences.
* At a consecutive prefix \(2,\ldots,K\) near the upper endpoint, \(\log q=o(K)\) forces \(\log N\ge(1/2-o(1))K\) at every finite stop. This strengthens the coefficient \(1/3\) in [R3_CONDITIONAL, Part II](refs/main-sq/R3_CONDITIONAL.md). For inert prime denominator \(\ell>K\) there is also a counting gain beyond the resulting height bound.
* Genuine greedy words in \(I\) with dyadic reduced denominator allow arbitrarily many distinct solitary inert debts to wait arbitrarily long and all be paid by the **same final two roots**, with no fresh inert primes at either payment. Their original denominators are large. A separate limiting model explains why adding the late growth and recurrence inequalities still leaves delayed returns.

## 1. A stronger ledger from the actual remainder

Let \(r=a/b>0\) be reduced, equal to the sum of reciprocal squares of a finite suffix. For each prime \(p\), put \(t=v_p(b)\), \(e=\lceil t/2\rceil\), and \(f=\max_{n\text{ in suffix}}v_p(n)\). Necessarily \(f\ge e\). Define
\[
 \lambda_p=\begin{cases}
 4 &p=2,\\
 3 &p\equiv3\bmod4,\\
 2 &p\equiv1\bmod4 .
 \end{cases}
\]
Define \(d_p=0\) at \(t=0\). For odd \(t\), take \(d_p=3\) at inert primes and \(2\) otherwise. For positive even \(t\), put \(u=a(b/p^t)\). For odd \(p\), take \(d_p=1\) for a square \(u\bmod p\) and \(2\) for a nonsquare. For \(p=2\), take \(d_2=u\bmod4\), either \(1\) or \(3\).

Every suffix satisfies
\[
 \boxed{\quad \prod_p p^{e d_p+(f-e)\lambda_p}
       \ \bigm|\ \prod_{n\text{ in suffix}} n .\quad}                 \tag{1}
\]
Here \(e,f\) in each factor refer to that prime. Multiply the identity by \(p^{2f}\). When \(f=e\) and \(p\) is odd, exactly the maximal terms are units modulo \(p\). If \(t\) is odd their inverse squares sum to zero, requiring at least two, or three when \(-1\) is nonsquare. For even positive \(t\), one term would force \(a/(b/p^t)\) to be a square, equivalent to the test above. At 2 each maximal term contributes 1 modulo 4 and every other term contributes zero. If \(f>e\), the left side vanishes modulo \(p^2\), forcing at least \(\lambda_p\) maximal terms. Now \(d_p\le\lambda_p\) proves (1).

For a solitary maximal occurrence at inert \(p\nmid q\) in the past, the remaining unit is a negative square, hence \(d_p=2\). After two maximal occurrences it is a nonzero negative sum of two squares. The test can still give \(d_p=2\), for instance for \(-1-1\bmod7\). In particular two occurrences do not always reduce the obligation by one.

### Applying the ten-step inequalities

Index roots forward by \(i\), with incoming reduced denominator \(b_i\) and \(w_i=\log n_i\). Suppose the step at \(i\) is positive. For \(i-10\le s<i\), set
\[
 G_{i,s}=\gcd(b_{s+1},\ldots,b_{i+1}),\qquad
 C_{i,s}=\frac{G_{i,s}}{\gcd(G_{i,s},\operatorname{lcm}(b_s,n_i^2))}.
\]
For the two-step version include \(b_{i+2}\) in the gcd. These are precisely the counts of denominator layers born at \(s\) that survive continuously through the indicated steps and lie above \(n_i^2\) at their prime. For a fixed prime the layers represented at different \(s\) are disjoint. With \(d_p\) computed at the **outgoing** cut \(z=i+1\), or \(i+2\) for two steps, it follows from (1) that
\[
 \prod_p p^{\,d_p\lceil (\sum_s v_p(C_{i,s}))/2\rceil}
       \ \bigm|\ \prod_{j\ge z} n_j .                              \tag{2}
\]
The ceiling is outside the sum. One cannot round each separate slot contribution upwards and then add.

By [R3_CASCADE, §1](refs/main-sq/R3_CASCADE.md), at every sufficiently late step there is an \(s\) with \(\log C_{i,s}\ge 0.46w_s\), or \(0.08w_s\) in the two-step version. Thus a share \(\theta\) of this log mass on primes testing \(d_p\ge2\) raises the forced suffix weight from \(0.23w_s\) to \(0.23(1+\theta)w_s\), or from \(0.04w_s\) to \(0.04(1+\theta)w_s\). A prime first introduced at \(s\), inert and absent from intervening roots, gets this double charge. Continuity of its denominator slots alone does not imply that it still has the same square class after another maximal term.

## 2. Counting over unbounded height with restricted prime support

Write \(Q=\log q\). Let \(\mathscr S_q\) be a prescribed family of at most \(q^{o(1)}\) prime sets each containing 2 and every prime dividing \(q\), with \(\max_{S\in\mathscr S_q}|S|=o(\log\log Q)\). The sets and their primes may vary with \(q\). For a finite word let
\[
       W(S)=\sum_{j=1}^m \log (n_j)_{\perp S}
\]
where \((n_j)_{\perp S}\) omits all prime factors in \(S\), with their full multiplicities. For every fixed \(c\ge0\),
\[
 \boxed{\quad
 \#\{p\colon (p,q)=1,\ p/q\in I,\ m<\infty,\
              W(S)\le c Q\text{ for some }S\in\mathscr S_q\}
   \ \le\ q^{c/3+o(1)} .\quad}                                     \tag{3}
\]
In particular, for \(q=\ell\) inert prime, summing the corresponding restricted \(E_\ell(j)\) over **all** \(j\) costs \(o(\ell)\) for \(c<3\). This allows unrestricted powers of every prime in \(S\). For instance one can allow \(o(\log\log Q)\) selected primes each at most \(\exp(Q/\log Q)\), in addition to 2 and the factors of \(q\), when the size condition still holds. The number of such choices is \(q^{o(1)}\). The assertion also applies to \(q=2^k\).

**Controlling the exceptional windows.** Fix \(S\) for the word. The [moving-set estimate in R3_CASCADE, §4](refs/main-sq/R3_CASCADE.md) uses [Evertse's quantitative Subspace Theorem, p. 228](https://www.numdam.org/article/CM_1996__101_3_225_0.pdf#page=5). It bounds the number of late windows of 12 positive steps with outside-\(S\) gain \(<0.09\log n_{\mathrm{last}}\) by \(\exp(O(|S|+1))\), uniformly in the primes. Here the gain is half the log of the outside-\(S\) part of the lcm of the incoming denominator and the twelve squared roots divided by the incoming denominator. In particular the gain is at most \(W(S)\). Once \(\log n_i>A_c(1+Q)\) for a sufficiently large constant \(A_c\), every window starting there or later is exceptional. The number of earlier steps is \(O_c(1+\log Q)\) by ordinary greedy growth. There are at most 12 untested last positions. Hence
\[
             m\le O_c(1+\log Q)+\exp(O(|S|+1))=Q^{o(1)} .
\]
This argument does not take the exceptional count to be bounded independently of a growing \(S\).

The incoming denominator divides \(q\prod_{j<i}n_j^2\), giving \(\log n_i\le Q/2+\log 2+\sum_{j<i}\log n_j\). Thus each exponent in each \(S\)-part has \(O(m+\log Q)\) bits by doubling. Specifying all \(S\)-parts, even when the roots have superpolynomial height, costs \(O(m|S|(m+\log Q))=o(Q)\) bits. No bound on the sizes of the listed primes is needed for a single prescribed set.

**Encoding the other primes.** The following argument uses \(m=Q^{o(1)}\), the \(S\)-parts specified at cost \(\exp(o(Q))\), \(W(S)\le cQ\), and integrality of the sum at each prime outside \(S\). Using two-vertex blocks additionally requires a size bound given below. The encoding also works for a suffix with those properties.

For each outside prime let \(f\) be the maximum root exponent. When \(f\ge2\), place \(p^f\) in a powerful integer of log \(w\) in total. When \(f=1\), let \(T\) be the total log of primes occurring exactly twice, \(V\) the total log of those occurring at least three times. By (1) at an integral prime,
\[
            2w+2T+3V\le W(S).
\]
All the pair primes counted by \(T\) split. The powerful integer costs \(\exp(w/2+o(Q))\) choices by writing a powerful integer as a square times a cube and summing over the cube. The primes in \(V\) cost at most \(\exp(V+o(Q))\) choices as one squarefree product. Their assignments and the powerful part's assignments cost \(\exp(o(Q))\). Indeed for primes at most \(\sqrt Q\) the exponent lists cost \(O(\sqrt Q\, m\log Q)=o(Q)\) bits. There are \(O(Q/\log Q)\) occurrences of larger primes counting multiplicity, each with \(m=Q^{o(1)}\) possible positions. When multiplicities per prime are unknown, the choice of counts at fixed total budget costs at most \(2^{O(Q/\log Q)}\) by stars and bars.

Each pair of roots carries a squarefree label \(L_{ij}\) consisting of all simple primes occurring exactly on that pair. They satisfy
\[
               L_{ij}\mid (n_i/L_{ij})^2+(n_j/L_{ij})^2 .
\]
The [weighted graph ordering lemma in GLOBAL, §1](refs/main-sq/GLOBAL.md) saves at least \(T/3\) from specifying each label once. In that argument a single vertex uses the incoming labels to determine the square of the product of undisclosed outgoing labels modulo the incoming product, saving the lesser of their two log weights. A two-vertex block uses the divisibility above to recover the common label as a divisor after the remaining incident labels have been specified.

There is a uniformity point for growing graphs. At a block the positive integer used for divisor recovery may have superpolynomial size because of the \(S\)-parts. This is addressed below. For single vertices, recording dyadic boxes, an order and a partition into blocks costs \(O(m^2\log(2+Q)+m\log(2+m))=o(Q)\) bits. The square-root choices cost \(O(Q/\log Q)\) bits in total since the moduli are squarefree and each pair prime is used at most once. Splitting the recovered products among outgoing labels costs \(O((Q/\log Q)\log(2+m))=o(Q)\) bits in total, using the bound \(O(Q/\log Q)\) on the number of distinct primes dividing an integer of log \(O(Q)\), from the factorial bound.

For the blocks, the first root above the late threshold has log \(O_c(Q)\) by reverse growth up to its predecessor and the denominator bound. There are at most \(O(1)+\exp(O(|S|+1))=(\log Q)^{o(1)}=o(\log Q)\) roots after it under the size hypothesis in (3). Hence doubling and reverse greedy growth give \(\sum_i\log n_i=Q^{1+o(1)}\) as an upper bound. Every positive integer used by a two-vertex block thus has at most \(Q^{1+o(1)}\) distinct prime factors. To describe the squarefree divisor to recover, list the choices for primes at most \(\sqrt Q\) by bit masks at cost \(O(m\sqrt Q)\) bits. For larger primes let \(a_j\) be the number selected at block \(j\). These counts can be recorded in advance at cost \(O(m\log(2+Q))\) bits. The set of chosen indices in that block's ordered list of large prime factors costs at most \(\binom{M}{a_j}\) choices, where \(M\le Q^{1+o(1)}\) is a uniform upper bound, taken at least \(Q\). The list is known when the block is read. Since the labels chosen have total log at most \(cQ\), we have
\[
 \prod_j\binom{M}{a_j}\le\binom{mM}{\sum_j a_j}=\exp(o(Q)).
\]
Indeed \(\sum_j a_j\le 2cQ/\log Q\) and \(\log\binom{b}{k}\le k\log(eb/k)\). This small-divisor restriction matters because the number of **all** divisors of an integer of log \(Q^{1+o(1)}\) need not be \(\exp(o(Q))\).

The total log cost is now at most \(w/2+2T/3+V+o(Q)\le W(S)/3+o(Q)\). Each full list gives one numerator. Taking the allowed union over \(S\) proves (3).

**Weighted lcm version.** Under the original size and family hypotheses in (3), one can more generally count
\[
 \#\{p\colon (p,q)=1,\ p/q\in I,\ m<\infty,\
       w/2+2T/3+V\le cQ\text{ for some }S\in\mathscr S_q\}
       \ \le\ q^{c+o(1)} .                                      \tag{3a}
\]
The primes occurring three or more times at exponent one pay only once through \(V\), however often they occur. Let \(U\) be the outside-\(S\) part of the root lcm. Its log \(w+T+V\) is at most \(2cQ\). Each 12-step gain is at most \(\log U\), so the entire exceptional-window and block-divisor argument still works with \(2c\) in the late threshold. In particular \(m=O_c(\log Q)\) and \(\log N\le Q^{1+o(1)}\).

The assignment count requires a change since the total number of repeated prime occurrences is no longer bounded in terms of \(U\) alone. The roots with \(\log n_i\le Q/\log Q\) have total log \(O(Q/\log Q+m)=o(Q)\) by reverse growth up to their last index. For each of these, specify its powerful and \(V\) parts directly, with length overhead \(O(m\log(2+Q))\) bits. The remaining roots number \(o(\log Q)\), since their log sizes grow geometrically from above \(Q/\log Q\) to at most \(Q^{1+o(1)}\). At each such root the powerful and \(V\) parts are divisors of a known integer of log \(O(Q)\). The log number of divisors is \(O(Q/\log Q)\) by splitting at \(\sqrt Q\) as in the proof above. This gives \(o(Q)\) bits in total. The pair-label argument uses only the bound on \(T\), the size bound on the roots, and the already disclosed other parts. Its price is unchanged. This proves (3a).

**Two variants.** For \(|S|=o(\log Q)\) the same reasoning gives (3) under the stronger condition \(W(S)+T\le cQ\), by specifying pair labels at full cost and omitting the graph lemma. Indeed \(w/2+T+V\le (W(S)+T)/3\). This counts every height and leaves the asymmetric price for split pairs explicit. With **any** \(|S|\), if \(m=Q^{o(1)}\), the \(S\)-parts have been specified at subpower cost and \(\sum_i\log n_i\le Q^{1+o(1)}\), the block argument above again gives the \(W(S)/3+o(Q)\) bound.

This controls a union over all heights subject to the indicated factor budgets. Taking \(S=\{2,\ell\}\) leaves words with \(W(S)\ge 3\log\ell\) uncontrolled. A growing number of distinct large, repeatedly occurring factors can make this quantity arbitrarily large in the counting inequalities.

## 3. Extra charge at a consecutive prefix

Write \(S_K=\sum_{n=2}^K n^{-2}\), and \(J_K=(S_K,S_K+(K+1)^{-2})\). In this interval the initial roots are exactly \(2,\ldots,K\) before the first skip. The later roots use the ordinary ceiling. For \(K\ge5\), define the following finite quantity, independently of the input. For odd primes \(\sqrt K<p\le K\), let
\[
 z_{p,K}=-\sum_{j=1}^{\lfloor K/p\rfloor}j^{-2}\pmod p,\qquad
 H(K)=\sum_{\substack{\sqrt K<p\le K,\ p\ {\rm odd}\\ z_{p,K}\ne0}}
       \left(1+{\bf1}_{z_{p,K}\ {\rm nonsquare}}\right)\log p .
\]
For \(x\in J_K\) of denominator \(q\) coprime to \(p\), we have \(p^2(x-S_K)\equiv z_{p,K}\pmod p\). Each nonzero class forces the corresponding charge by (1).

**Average over the prefix primes.** As \(K\to\infty\),
\[
                      H(K)=(3/2+o(1))K .                          \tag{4}
\]
For fixed \(j\ge1\), on \(K/(j+1)<p\le K/j\) the relevant rational is the fixed negative number \(z_j=-\sum_{a=1}^j a^{-2}\). Away from finitely many primes the square test is the quadratic character associated to its squarefree class. It is nonprincipal because \(z_j<0\) (the character is odd). By the [prime number theorem in fixed arithmetic progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2) the total prime log weight there is \(K/(j(j+1))+o_j(K)\), half on each character value up to \(o_j(K)\). First sum over \(j\le J\) for a fixed \(J\). The remaining primes contribute \(O(K/(J+1))\) by the Chebyshev bound. Let \(J\) tend to infinity after taking the limit in \(K\). No uniform estimate in a growing character modulus is needed.

**Every finite stop.** Denote its final root by \(N\). The total log of the roots after the prefix is at most \(3\log N+O(1+\log\log N)\) by reverse growth. Omitting input primes loses at most \(2\log q\) from \(H(K)\). Consequently for \(\log q=o(K)\) a finite stop requires
\[
                      \boxed{\ \log N\ge(1/2-o(1))K .\ }           \tag{5}
\]
Indeed one may restrict to \(\log N=O(K)\), the other case being immediate. If \(x=S_K\), the same local calculation shows \(\log q\gg K\), so that endpoint is excluded under this hypothesis. For lower continued-fraction convergents \(p/q\) of \(\alpha=\pi^2/6-1\) the tail integral bounds and \(0<\alpha-p/q<1/q^2\) give \(K\ge q^2-O(1)\). Thus any finite stops there satisfy \(\log N\ge(1/2-o(1))q^2\).

For inert prime \(q=\ell>K\), there is no loss in \(H(K)\). At \(\ell\), the post-prefix remainder has denominator exponent one and therefore a separate triple charge. This gives the finite inequality
\[
        3\log N+O(1+\log\log N)\ \ge\ H(K)+3\log\ell .
\]

**An endpoint count.** Let \(Q=\log\ell\), \(5\le K\le Q\sqrt{\log Q}\) and \(1\le y<2\) fixed. Uniformly over these integers \(K\),
\[
 \boxed{\quad
 \#\{p\colon p/\ell\in J_K,\ N\le \exp(H(K)/3)\ell^{\,y}\}
                         \ \le\ \ell^{y-1+o(1)} .\quad}             \tag{6}
\]
All the counted roots after the prefix have total log \(O(Q\sqrt{\log Q})\) since \(H(K)=O(K)\), and their number \(m'\) is \(O(\log Q)\). Take \(S\) to contain the primes through \(K\) and \(\ell\). Removing these parts leaves \(W(S)\le (3y-3)Q+o(Q)\) for the suffix since \(H(K)+3Q\) has already been spent. At each outside prime the sum of the suffix is integral.

The \(S\)-parts can be specified in \(o(Q)\) bits. For the primes at most \(\sqrt Q\) this follows by the exponent lists as before. There are \(O(Q/\sqrt{\log Q})\) occurrences of larger primes, by total log weight. The number of available primes in \(S\) is \(O(Q/\sqrt{\log Q})\), by the prime counting upper bound. Place those occurrences into at most \(O(m' Q/\sqrt{\log Q})\) slots for primes and positions. Stars and bars costs \(O(Q\log\log Q/\sqrt{\log Q})=o(Q)\) bits. The last variant of (3) now applies to the suffix and proves (6). One may also take a union over the indicated \(K\). Its size in indices is \(\ell^{o(1)}\). Each individual \(J_K\) has \(\ell/(K+1)^2+O(1)\) numerators.

For instance \(K=\lfloor Q\sqrt{\log Q}\rfloor\) gives a superpolynomial cutoff. This interval lies near the admissible endpoint, outside the fixed interval \(I\), and has shrinking length. In (6) the exact \(H(K)\) must be retained at this scale, since (4) gives no error \(o(Q)\) uniformly up to this \(K\).

## 4. Arbitrarily delayed simultaneous repayment on actual dyadic inputs

Given any \(D,L\ge1\), there is a finite ordinary word starting at a reduced dyadic input in \(I\) with \(D\) distinct inert prime powers occurring singly. All these solitary records persist through \(L\) intervening roots. Both final roots contain all of them, with no higher inert valuation and with **no** new inert prime on either root.

**Choosing primes.** For distinct auxiliary primes \(m>3\), choose an inert prime \(p\) dividing
\[
                     F_m=(2^{2m}-2^m+1)/3 .
\]
In fact \(2^m=-1+3c\) for some integer \(c\), so \(F_m=1-3c+3c^2\) is an integer prime to 3. Also \(F_m\equiv3\bmod4\). We have \(2^{3m}\equiv-1\pmod p\), while \(2^m\not\equiv-1\pmod p\) since \(p\ne3\). Thus \(\operatorname{ord}_p(2)\) divides \(6m\), does not divide \(3m\), and has a factor 3. The possibility 6 would imply \(p\mid 2^3+1=9\), excluded. Hence \(\operatorname{ord}_p(2)=6m\) and the selected primes are distinct. Take \(D\) such primes.

**Common powers.** There exists \(E>0\) such that for \(P=\prod p^E\), each \(P/p^E\) is congruent to a power of 2 modulo \(p^{2E}\). To see this, let \(d=\operatorname{ord}_p(2)\), \(c=v_p(2^d-1)\). For each \(a\ge1\), the order of 2 modulo \(p^a\) is \(d p^{\max(0,a-c)}\). Indeed binomial expansion gives \(v_p((2^d)^k-1)=c+v_p(k)\), first for \(k\) prime to \(p\) and then by repeated \(p\)-th powering. The quotient of the unit group by the subgroup of powers of 2 has order dividing \((p-1)p^{c-1}\), uniformly in \(a\). Choose \(E\) a common multiple of these finitely many bounds. Since \(P/p^E\) is an \(E\)-th power of a unit at \(p\), the claim follows. Write \(P/p^E\equiv2^{b_p}\pmod{p^{2E}}\).

Let \(M\) be the lcm of the orders of 4 modulo \(p^{2E}\). Each such order has 3-adic valuation exactly one since \(\operatorname{ord}_p(4)=3m\) and \(p\ne3\). Put \(T=M/3\). Then \(4^T\) is a cube root of unity modulo each \(p^{2E}\), nontrivial already modulo \(p\). In particular \(1+4^{-T}+4^{-2T}\equiv0\pmod{p^{2E}}\).

**The word.** Start with 4. Use one root \(p^E2^{a_p}\) for each of the \(D\) primes, in any fixed order, with \(a_p\equiv b_p+2T\bmod M\). Insert \(L\) pure powers of 2. Finish with
\[
                    X=P2^s,\qquad N=P2^u,\qquad
                    s\equiv0,\quad u\equiv T\pmod M .
\]
Choose all exponents in this order, each strictly larger than the preceding one and large enough that the next root is at least the square of the previous one. There are unbounded choices in each required class.

Let \(x\) be the sum of reciprocal squares. The tail after a root \(n\ge4\) is at most \(2/n^4<(n-1)^{-2}-n^{-2}\). Hence these are the exact greedy roots, and \(1/16<x\le1/16+2/4^4<1/12\). At each selected \(p\), only its birth and the final pair contribute to \(P^2x\bmod p^{2E}\). Their sum is
\[
          (P/p^E)^2\,4^{-a_p}+4^{-s}+4^{-u}
                       \equiv4^{-2T}+1+4^{-T}\equiv0 .
\]
Thus \(x\) is dyadic. Its denominator is exactly \(2^{2u}\) since the final root alone has maximal 2-adic valuation. The two payments have cofactor a power of 2 after removing \(P\), so neither generates inert mass.

**An arbitrarily large shared split quotient.** Combining this construction with the \(5\)-power cancellation in [ORBITS, §4](ORBITS.md) gives a further option. Choose \(h>0\) an arbitrarily large multiple of every \(\varphi(p^{2E})\). Multiply both final roots by \(5^h\). Keep \(s\equiv0\bmod M\) and take \(u-s=T5^{2h}(6j+1)\) with \(j\) sufficiently large. This difference is congruent to \(T\bmod M\) and odd, since all orders used to form \(M\) are odd. Each inert congruence is unchanged, while \(5^{2h}\mid4^{u-s}+1\) by the binomial valuation formula at 5 applied to \(-4\). The reduced denominator remains \(2^{2u}\). Relative to the lcm of the preceding roots and \(2^u\), both final roots have the same new quotient \(5^h\). Thus the construction permits arbitrary delays, distinct births and an unbounded split quotient simultaneously.

The examples have \(\log N=O(\log q)\) since \(N/2^u\le X\le\sqrt N\), \(q=2^{2u}\). They refute an unconditional regeneration or bounded-delay principle on the dyadic family. A late-word theorem using the much smaller original denominator at the late scale could still hold.

## 5. Why a late cascade can still wait in the weight inequalities

Consider a putative final pair \(X,N\) following a cut with remainder denominator \(b\), and put \(H=\prod_p p^{\lceil v_p(b)/2\rceil}\). Let \(A\) be the product of its full layers with \(d_p\ge2\). No prime with \(d_p\ge3\) can occur. Each layer of \(H\) must occur in at least one of \(X,N\), and \(A\) divides both. In particular
\[
                 HA\mid XN,\qquad A\mid X,\qquad N\mid H X/A.       \tag{7}
\]
For the last divisibility, a level above \(H\) on \(N\) requires that same level on \(X\) by the unique-maximum test. At a prime of \(A\), subtracting its full inherited level from \(X\) still leaves all excess. This is the layer version of the shared quotient restriction. If \(H=X^{2+o(1)}\) and \(A=X^{1+o(1)}\), then \(N=X^{2+o(1)}\) and the common new quotient is at most \(X^{o(1)}\). Thus a nearly half-inert, entirely fresh preceding profile can force an unusually large final jump.

The following limiting model tests only the log and incidence inequalities. Normalize \(\log X=1\). Before \(X\), use weights \((2/3)^j\) for \(j=1,2,\ldots\) in reverse order, of sum 2. Every root introduces new labels, half the weight inert and half split. No labels meet before \(X\). Give \(X\) all the old inert labels and \(N\) every label, so \(\log N=2\). The denominator half-log before every earlier root is twice its weight. The half-log stays 2 through \(X\), then becomes zero at \(N\). The inert labels occur three times and the split labels twice. All solitary inert debts wait for the final pair. The ten-step recurrence has full birth mass on all earlier steps, and at \(X\) the surviving split half already suffices. The two-step test immediately before \(X\) also retains that split half. The quotas in [R3_CASCADE](refs/main-sq/R3_CASCADE.md) therefore allow this pattern, including the moving-set restriction away from the last positions. For a finite truncation one can carry in the omitted geometric tail as initial weight.

The final pair alone is consistent with genuine arithmetic. Take \(X\) supported on inert primes, \(C\) supported on split primes, of comparable log with \(C^2>X\), and \(N=XC\). The incoming numerator and denominator are \(C^2+1,(XC)^2\), already coprime. The pair is greedy, and its shared quotient over \(H=XC\) is 1. For example, take \(X=3^k\), \(C=5^{\lceil k\log 3/\log 5\rceil}\). Then \(C^2+1\equiv 2\bmod3\) and \(C^2+1\equiv1\bmod5\), so \(A=X\) exactly and \(\log C/\log X\to1\). This does not construct earlier roots matching the abstract labels or the required congruences.

For any fixed return distance, only boundedly many positions near the end of the model have short returns or a jump larger than \(3/2\). Thus the positive-density hypothesis of [R3_LOCAL](refs/main-sq/R3_LOCAL.md) is missing. Under truncated Vojta, the [four-root obstruction](refs/main-sq/R3_FOUR.md) and the [large-jump analysis](refs/main-sq/R3_SEPARATION.md) constrain algebraic relations near such a stop. The model makes no assertion of satisfying these relations. Counting earlier rational lists that reach the exceptional algebraic sets remains a separate problem. Neither (2) nor (3) gives a bound when fresh prime support keeps growing while payment is delayed.

## 6. Finite tests

Run [counting/check.py](counting/check.py) with Python 3 and assertions enabled. The [output](counting/check.log) is deterministic. Integers and rational arithmetic decide all divisibilities, root choices and both ten-step inequalities. The displayed log averages use floating point.

* The test evaluates (1) at every suffix of the 14,892 increasing lists of length 1 through 6 from \(2,\ldots,17\), plus \((3,9,18,72)\) and \((2,4,12,20,28)\) to exercise higher valuation resets. There are 255,032 suffix-prime checks.
* For all 921 inputs in \(I\) over the 37 inert primes between 500 and 1,000, there were no stops in the first 14 roots. All 2,763 tested windows at steps 11 through 13 satisfied both numerical recurrence inequalities by the gcd formula. This finite test does not require these steps to exceed the unspecified asymptotic lateness constant.
* For the same inputs, complete small-root factorizations through \(n_i\le10^8\) gave 5,857 tested steps. At 710 of them a prime power from a solitary or paired inert record away from \(q\) divided the next root. These include 182 steps with a raised level. At 708 steps the cofactor after dividing out all such records exceeded one. At 222 of those 708 there was no fresh inert layer at all. Here a fresh layer includes an increased valuation above the old lcm even at a previously seen prime.
* At \(K=10^6\) the prime calculation gives \(H(K)/(3K)\simeq0.499184\). The tests also cross-check the square classes directly against reduced rational remainders at \(K=100,1000\).
* The exact dyadic replays start \(4,48,7168\), then insert 0, 1, 3, 6 or 10 powers of two, and finish with \(21\cdot2^s,21\cdot2^u\) for \(s\equiv0,\ u\equiv7\bmod21\). Both debts 3 and 7 wait for the final pair. An additional exact replay has three intervening pure powers of 2 and common new quotient 5 at the two payments, with denominator \(2^{770}\). The length-15 example has \(s=1869\), \(u=3745\), and denominator \(2^{7490}\).

These checks and the constructions rule out a deterministic claim that paying a record necessarily creates new inert prime mass. They leave open any distributional estimate on the sparse set of large roots actually reached by small-denominator inputs.
