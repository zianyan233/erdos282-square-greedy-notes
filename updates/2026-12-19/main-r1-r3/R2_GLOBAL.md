# Three final roots and a common divisor in Farey spacing

**Unconditional paper theorem.** In the two full windows, for every fixed \(0<x<9/4\), put
\[
       \delta=\min(1/100,\,(9/4-x)/3).
\]
For reduced inputs, with \(N\) the last root, \(N(0)=0\), and \(N=\infty\) on a nonterminating input,
\[
 \boxed{\quad \#\{p/q:q\le Q,\ N\le Q^x\}\ \le\ Q^{2-\delta+o(1)}.\quad}       \tag{1}
\]
For example this gives \(Q^{1.99+o(1)}\) through \(Q^{2.22}\). The argument also counts many shapes extending above the cutoff. If \(a,b,c\) are the base-\(Q\) logs of the last, penultimate and third-last suffix roots, respectively, the same estimate holds whenever
\[
         a+b\le 4-18\delta,\qquad c\le1-\delta,\qquad 0<\delta\le1/100.       \tag{2}
\]
In particular one may take \(N\le Q^{12/5-\epsilon}\) if the third-last root is at most \(Q^{1-\epsilon}\), with a suitable \(\delta>0\). The finite arithmetic and exponent lemmas are in [R2Global.lean](proofs/R2Global.lean).

## Preliminaries

Use the supplied [endpoint reduction](repo-latest/docs/ENDPOINTS.md). Remove 1 if used and the prefix up to the first large skip. There are \(Q^{o(1)}\) choices, the largest removed root is \(K=O(\log Q)\), and the remaining suffix has \(O(\log\log Q)\) roots. These facts apply under (2) for words with a nonempty suffix, since then \(N\le Q^{4+o(1)}\). With an empty suffix the product of primes in \((K/2,K]\) divides the square part of the denominator for large \(K\), giving \(K=O(\log Q)\) directly. Those words contribute only \(O(1+\log Q)\) inputs. Use reverse order \(n_0,n_1,\ldots\) on this suffix and pad the list up to length three with *absent* roots of size one and contribution zero. Reverse growth gives
\[
 b\le(2/3)a+o(1),\qquad c\le(2/3)b+o(1),\qquad
 W=\prod_{i\ge3}n_i,\qquad P=\log_Q W\le 2c+o(1).
\]
Only the actual suffix enters \(W\). The conditions in (2) can include \(o(1)\) errors throughout. Under (1), \(a+b\le5x/3+o(1)\le 4-18\delta+o(1)\) and \(c\le4x/9+o(1)\le1-\delta+o(1)\). Here \(18\delta\le 0.18<1/4\).

We use the following elementary counting conventions. All positive integers recorded have size \(Q^{O(1)}\). There are \(Q^{o(1)}\) ways to choose a divisor, or an integer of that size supported on primes of a given such integer together with primes \(\le\max(2,K)\). Indeed this prime list has length \(o(\log Q)\) and the sum of exponents is \(O(\log Q)\), so stars and bars suffices. The short list of small primes follows also from the elementary estimate in the endpoint reduction. Given \(W\), splitting it among the earlier roots costs \(Q^{o(1)}\). Use the divisor bound for each of a fixed number of roots, and use the geometric bounds on the sizes of the remaining roots to get an arbitrarily small exponent in the limit. Lengths and dyadic ranges for the finitely many products in the proof also cost \(Q^{o(1)}\). All inequalities between exponents in the count allow \(o(1)\) from these sources.

## A spacing sieve on the earlier roots

Call the primes \(\le\max(2,K)\) small. Discard denominators with any of the following properties.
* \(q<Q^{1-\delta}\).
* \(s(q)=\prod_p p^{\lfloor v_p(q)/2\rfloor}>Q^\delta\).
* The part of \(q\) on small primes exceeds \(Q^\delta\).

This costs \(Q^{2-\delta+o(1)}\) inputs by the elementary denominator count, summing multiples of \(s^2\) for \(s>Q^\delta\), and summing multiples of the possible small-prime parts. The small primes may be enlarged for this count to the common \(O(\log Q)\) bound.

For a given earlier word, the input differs from its partial sum, including the removed prefix, by at most \(3Q^{-2c}\). Two distinct reduced rationals with denominators at most \(Q\), both divisible in the denominator by \(h\), are separated by at least \(h/Q^2\). Their cross-difference is a nonzero multiple of \(h\). Consequently the number of possibilities per earlier word in a dyadic box is
\[
                         O(1+Q^{2-2c}/h).                           \tag{3}
\]
Use (3) with \(h=1\) and at most \(Q^{P+o(1)}\) earlier words to discard \(P<2c-\delta\). If \((q,W)>Q^\delta\), specify \(h=(q,W)\) as a divisor of \(W\) and use (3) again. The term 1 is harmless here specifically because \(P\le 2-2\delta+o(1)\). Each discard costs \(Q^{2-\delta+o(1)}\).

Discard also \(W\) whose small-prime part exceeds \(Q^\delta\), or whose part on primes occurring in \(W\) to exponent at least two exceeds \(Q^{2\delta}\). Each test reduces the number of earlier words to \(Q^{P-\delta+o(1)}\). For the former, disclose the small-prime part first. For the latter, a powerful part in \([H,2H)\) costs \(O(\sqrt H)\) choices by writing it as \(u^2v^3\), leaving \(O(Q^P/H)\) choices for the cofactor. Now apply (3) with \(h=1\).

Two sets of primes remain useful. Write their weights as sums of \(\log_Q p\).
* Simple denominator primes, with \(v_p(q)=1\), outside \(W\) and the small primes, have weight \(R\ge 1-6\delta\). The part of \(q\) at repeated primes is at most \(s(q)^3\).
* Simple earlier primes, with \(v_p(W)=1\), outside \(q\) and the small primes, have weight \(T\ge P-4\delta\).

## Recovering a terminal pair

First specify \(s(q)\) at a cost of at most \(\delta\) in the exponent. The denominator \(q\) itself need never be given. Suppose all but two roots of the entire word are known. Mark as known primes all primes of these given roots, the small primes, and the prime divisors of \(s(q)\). Specify all parts on known primes of the two missing roots at subpower cost.

For every other prime \(p\), \(v_p(q)\le1\). If \(p\) divides a missing root, its maximum exponent \(e\) must occur on both. A unique maximum gives a summand of unique least valuation \(-2e\), impossible. Write the missing roots \(Fu,Fv\), with \(u,v\) now known. At \(p^e\Vert F\), their sum of reciprocal squares has valuation at least \(-1\). Hence
\[
                  p^{2e-1}\mid u^2+v^2,\qquad F\mid u^2+v^2 .
\]
The positive integer on the right is known. There are only \(Q^{o(1)}\) choices. If one root is absent, no unknown prime is possible, and the same cost bound holds. This works even when the known factors contain arbitrarily high powers of small primes.

## Choosing the third root to specify

For each simple earlier prime, at least one of the last three roots contains it, again by the unique maximum test. Let \(W_i\) be the weight of these primes at \(n_i\), \(S_i\) the weight occurring at \(n_i\) alone among the last three, and \(D,Z\) the weights occurring at exactly two and exactly three of the last three. Thus
\[
                  \sum W_i=T+D+2Z,\qquad \sum S_i=T-D-Z.
\]
Each simple denominator prime uses at least two of the three roots. Writing \(A=a+b+c\), the two disjoint sets give
\[
                           A\ge 2R+T+D+2Z.                          \tag{4}
\]

Fix a pivot \(i\in\{0,1,2\}\), of log size \(v_i=a,b,c\) respectively. Give the earlier word at cost \(P\). Specify by divisors the primes counted by \(W_i,S_i\), with products \(L,M\). Each prime of \(M\) must occur just to exponent one at the pivot, since there is only one earlier occurrence, also to exponent one. Thus \(n_i=M y=L z\) with \(L/M\) a unit modulo \(M\). The earlier sum times \(M^2\) has a representation \(Z_0/D_0\) with \((M,D_0)=1\). The input and all other late terms are integral at the primes of \(M\), so
\[
                       D_0+Z_0 y^2\equiv0\pmod{M^2}.
\]
In particular the right coefficient \(Z_0\) is a unit when feasible. This restricts \(z\) to at most \(2^{\omega(M)}=Q^{o(1)}\) classes modulo \(M^2\) by CRT, since 2 was set aside. The pivot costs at most \((v_i-W_i-2S_i)_+\) beyond the earlier word. No new information about \(q\) enters this step. An absent pivot costs zero. Recover the remaining pair as above, so the full sum and its reduced input are determined.

Put \(u_i=v_i-W_i-2S_i\). Then
\[
 \begin{aligned}
  3P+\sum_i u_i &=3P+A-3T+D\le A+D+12\delta\\
               &\le 2A-P-2+28\delta\\
               &\le 2(a+b)-2+29\delta\le 6-7\delta.
 \end{aligned}
\]
Here the second line uses (4) and the third uses \(P\ge 2c-\delta\). Together with \(P\le2-2\delta+o(1)\), this proves
\[
                    P+\delta+\max(0,\min_i u_i)\le 2-\delta+o(1).
\]
One may choose the pivot separately for each word, with just three alternatives in the count. Adding the exceptions proves (1) and (2).

## Limit of the argument

At \(x=9/4\) the third-last root can have exponent 1. In (3) a single candidate per earlier word can already spend the entire exponent 2. The gcd test then gives no power saving. Nor does the inequality \(P\le2-2\delta\) follow. This first argument gives no endpoint assertion at \(9/4\) without a shape restriction. It controls a counting problem across varying denominators and does not by itself imply any nontermination.

## Including the endpoint and a moving upper cutoff

There is a second argument for the missing range. Define \(e_Q=(\log\log\log Q)/\log\log Q\) for \(Q\) large. Uniformly for \(0\le h\le 1/100\),
\[
 \boxed{\quad \#\{p/q:q\le Q,\ N\le Q^{9/4+h}\}
                  \ll Q^2 (h+e_Q).\quad}                            \tag{5}
\]
Thus **every** moving upper cutoff \(Q^{9/4+o(1)}\) gives density zero, including equality at \(9/4\). The power saving in (1) is stronger when \(x<9/4\) is fixed.

### A prefix count at a prescribed root

Let \(W(m)\) count possible prefixes ending with an ordinary suffix choice \(m\) in the two windows, at arbitrary depths. Here suffix means the part beginning at the first large skip as in the endpoint reduction. Take \(W(0)=0\). At the first skip there are \(O(m)\) possibilities for the entire earlier word, since its maximum and its choices among \(1,2,3,4\) specify it. Otherwise let \(k\) precede \(m\) in the suffix. Then
\[
        m^{-2}<(k-1)^{-2}-k^{-2}\le 2/(k-1)^3 .
\]
Consequently, for \(A(m)=\lceil(2m^2)^{1/3}\rceil+1\),
\[
 W(m)\le C_0m+\sum_{k<A(m)}W(k),\qquad
                 W(m)\ll \frac{m^2}{4+\log m}\quad(m\ge1).           \tag{6}
\]
For the second inequality use \(f(t)=t^2/(\log t+4)\), \(B(t)=t^3/(3(\log t+3))\), both zero at 0. For \(t\ge1\), substituting \(\log(t+1)\le\log t+1/t\) gives \(B(t+1)-B(t)\ge f(t)\). In detail, putting \(z=\log t+3\), the cleared difference has numerator \((2z-1)t^2+3tz^2+z^2+z\) over \(3z(z+1/t)(z+1)\). Hence the sum of \(f\) below \(A\) is at most \(B(A)\). For large \(m\) and \(l=\log m+4\),
\[
 3\log A\ge2\log m,\quad A^3\le2m^2+m^2/(2l),\quad m\ge6l^2,
 \qquad m+B(A)\le m+\frac{2m^2+m^2/(2l)}{2l+1}\le f(m).
\]
The first two bounds use \(A=(2m^2)^{1/3}+O(1)\) with upward rounding. Now induct on \(m\) with a sufficiently large constant \(C\ge C_0\), absorbing the bounded initial range. The [Lean proof](proofs/R2Phase.lean) checks the discrete inequalities and the induction under the displayed eventual bounds on \(A\).

At a fixed prefix ending at \(m\), the cylinder of possible starting values has length at most \((m-1)^{-2}-m^{-2}\ll m^{-3}\), since the incoming remainder is a translate of the input. Spacing and (6) imply for fixed \(0<a_0\le a\le b\le2/3\),
\[
 \#\{p/q:q\le Q,\ \text{some suffix root in }[Q^a,Q^b]\}
 \ll_{a_0} Q^2 \sum_{Q^a\le m\le Q^b}\frac{1}{m(4+\log m)}
 \ll_{a_0} Q^2(b-a+1/\log Q).                                      \tag{7}
\]
The bound counts all depths together. It applies even if the word continues forever. In particular the real limiting variable \(W\) in the [cylinder note](repo-latest/docs/CYLINDERS.md) has an absolutely continuous law in logarithmic coordinates. Indeed, the same cylinder sum bounds the measure of prefixes at **any** root in \([A,B]\), \(A\ge5\), by \(O(\log(\log B/\log A)+1/\log A)\). For a fixed positive interval \((u,v)\) apply this to \([4\exp((3/2)^i u),4\exp((3/2)^i v)]\) and use almost-sure convergence in that note. Almost every trajectory has entered its suffix by large \(i\). Fatou's lemma gives \(\Pr(u<W<v)\ll\log(v/u)\), proving the stated density bound for \(\log W\). This last observation is independent of the rational count.

### Uniform errors and the narrow range

Every subpower counting factor above through (4) is \(Q^{O(e_Q)}\), uniformly for \(N\le Q^3\). A polynomial-size integer has \(O(\log Q/\log\log Q)\) distinct primes, by comparing their product with a factorial. The small primes obey the same bound by the elementary Chebyshev estimate in the endpoint note. Stars and bars gives the stated error for choosing integers on this support. To split a given product among \(O(\log\log Q)\) roots, distribute exponents for primes up to \(\sqrt{\log Q}\) by lists, costing \(\exp(O(\sqrt{\log Q}(\log\log Q)^2))\). Each of the remaining \(O(\log Q/\log\log Q)\) prime occurrences has \(O(\log\log Q)\) positions. The geometric product bound contributes \(O(\log\log Q/\log Q)\) in the exponent, and dyadic subdivisions cost less than the stated error. Thus the proof of (2) bounds its count by \(Q^{2-\delta+O(e_Q)}\) with an absolute implied constant uniform in \(0<\delta\le1/100\).

Take \(\delta=C e_Q\) for a sufficiently large fixed \(C\), eventually below \(1/100\). In (5), \(a+b\le(5/3)(9/4+h)+o(1)\le 4-18\delta\) for large \(Q\). We may discard \(c\le1-\delta\) using (2). For \(c>1-\delta\), (3) with \(h=1\) as the common divisor gives \(O(Q^{2\delta})\) choices per earlier word. Put \(v=\log_Q n_4\), zero if absent. The earlier product has
\[
                 P\le (8/27)(9/4+h)+3v+o(1)
                    =2/3+8h/27+3v+o(1).
\]
If \(v<4/9-h-2\delta\), the count is at most \(Q^{2-4\delta+O(e_Q)}\) by specifying that product and splitting it. Otherwise
\[
                  4/9-h-2\delta\le v\le 4/9+(16/81)h+O(1/\log Q).
\]
Apply (7) to this interval, contained in \([1/3,2/3]\) for large \(Q\). This costs \(O(Q^2(h+\delta))\), and both previous errors are absorbed for the chosen \(C\). This proves (5). The argument relies on the size of the **fifth** root from the end because its cylinder scale still permits (7) throughout the indicated moving range.
