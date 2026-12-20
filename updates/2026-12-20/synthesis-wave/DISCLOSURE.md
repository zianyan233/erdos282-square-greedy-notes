# A four-root count with a larger modulus

Write \(I=[1/20,1/12]\). Let \(N(p/q)\) be the final greedy root, with \(N=\infty\) on nontermination. In this note \(q\) is an inert prime, meaning \(q\equiv3\bmod4\), and \(p\) need not be prime.

**Paper theorem.** For every fixed
\[
             0<x<x_*=\frac{177147}{41336}=4.2855380298\ldots
\]
there are \(c_x,\delta_x>0\) such that for all large \(Q\), all but \(O_x(Q^{1-\delta_x})\) inert primes \(q\in[Q,2Q]\) satisfy
\[
        \#\{p:p/q\in I,\ N(p/q)>q^x\}\ \ge c_xq .                  \tag{1}
\]
The same selected inputs satisfy the last-multiple alternative in §6 below, regardless of the final height.

This improves \(729/173\) in [R2_SPLIT](refs/main-sq/R2_SPLIT.md). The change is to use the noncancellation of **two** terms at an inert maximum inside the congruence for an unknown product. Knowing an earlier root can restore a factor of the modulus even if a later root shares its prime. We choose just one marked prime on the last prefix root so it never obstructs that modulus. This leaves enough flexibility to disclose the remaining groups out of chronological order.

[Disclosure.lean](proofs/Disclosure.lean) checks the prime cancellation implication, phase choice, and real inequalities for the choices below. The analytic proof and passage from words to the counting problem are on paper. [disclosure.py](experiments/disclosure.py) runs exact finite checks.

## 1. Choosing a set of prefixes of positive measure

By monotonicity it suffices to take \(4\le x<x'<x_*\). Use log weights to base \(Q\) throughout. Choose a positive-length closed interval of phases \(a\) strictly inside
\[
 \frac{16x'}{81}<a<\frac{17}{20},\qquad
 \frac{16a}{81}<3\frac{7-6a-2\bar b}{2},\qquad
 \bar b=\frac{4x'}9-1<\frac{91}{100}.                               \tag{2}
\]
At the lower endpoint \(16x'/81\) the middle condition is equivalent to \(x'<x_*\). The function of \(a\) on the left increases while the right side decreases. This proves existence with slack.

We detail the modifications to [R2_TILING §§1.1–1.2](refs/main-sq/R2_TILING.md) and [R2_SPLIT §1](refs/main-sq/R2_SPLIT.md). Start with 4 and choose full greedy cylinders ending in \(m\), with \(\log_Q m\) in the interior of two thirds of the phase interval. Retain the subinterval on which the remaining value lies in
\[
          ((3m^{3/2})^{-2},(2m^{3/2})^{-2}).
\]
This is a fixed positive fraction of the length \((m-1)^{-2}-m^{-2}\). The next root \(d\) has \(a=\log_Q d\) in (2). The prefix means all choices through \(m\), excluding \(d\). Its length is \(O(\log\log Q)\) and the product of its roots has weight \(2a+o(1)\).

Here are details of the length and product estimates. The first root after 4 is chosen in \([M,M^2]\) with \(M\) a sufficiently large fixed integer. Its entire cylinder lies in \(I\). From root \(t\) at position \(i\) after 4 retain all full children up to \(C(i+1)^2 t^{3/2}\), except for the last fixed \(J\) transitions. The first full child is \(\lceil((t-1)^{-2}-t^{-2})^{-1/2}\rceil+1\). Telescoping gives summable relative losses \(O(t^{-3/2}+C^{-2}(i+1)^{-4})\). On the last \(J\) transitions retain a positive proportion of children between \(T=t^{3/2}\) and \(2T\) as below. Thus the log of root \(i\) divided by \((3/2)^{i-1}\) differs from the first log by a bounded amount, by summability of \((2/3)^i\log(C(i+1))\). For target phase \(\alpha\) in the interior for \(m\), take \(k_0\) with \((2/3)^{k_0-1}\alpha\log Q\in[1.1\log M,1.65\log M]\), and round its exponential to obtain the first root after 4. Taking \(M\) sufficiently large controls the normalized error through position \(k_0\). The relative losses preserve positive measure. For every fixed \(j\ge1\) the \(j\)-th root before \(d\) has weight \(a_j+o(1)\), where \(a_j=a(2/3)^j\). The reverse growth bound gives an upper bound \(a_j+O(1/\log Q)\) even for growing \(j\). Summing first over a fixed number, then bounding the geometric tail, proves the product claim.

Choose \(\varepsilon>0\) small. Take \(J\ge4\) so large that the roots before the final \(J\) have product at most \(Q^{\varepsilon/2}\). For group \(j\), the \(j\)-th root before \(d\), take \(k_1=1\), \(k_j=k\) large and fixed for \(2\le j\le J\). Require \(k_j\) distinct marked inert prime factors in
\[
             [T^{(1-\xi)/k_j},\,T^{(1-\xi/2)/k_j}],
\]
excluding divisors of earlier roots. Here \(\xi>0\) is sufficiently small after \(J,k\) are fixed. Each \(T\) grows at least as a fixed power of \(Q\). The prime number theorem in the fixed progression \(3\bmod4\) and partial summation give a positive limiting reciprocal sum on the band. Excluding earlier factors and repetitions changes the sum over distinct tuples by \(o(1)\). Each marked product \(P\le T^{1-\xi/2}\) gives \(\gg T/P\) multiples in \([T,2T]\). Their cofactor is at most \(2T^\xi\), which we arrange to be below every marked prime in every group. Thus the unordered choices are disjoint and give \(\gg T\) children, each of length comparable with \(T^{-3}\). This is the claimed positive proportion. Choose \(\xi\) small enough also to keep the product of the cofactors at most \(Q^{\varepsilon/2}\).

Consequently the product \(F\) of the unmarked prefix factors is at most \(Q^\varepsilon\), all marks are distinct, simple, and prime to \(F\), and the product of the marks has weight at least \(2a-\varepsilon-o(1)\). Individual marks in groups \(j\ge2\) may be required to have arbitrarily small fixed maximum weight by taking \(k\) large. The marks in group 1 obey no such smallness constraint.

There are at most \(Q^{2-\eta}\) disjoint retained intervals for some fixed \(\eta>0\), since their lengths are \(\gg Q^{-2\max a}\) and \(\max a<1\). By the [reduced-grid transfer lemma](refs/main-sq/R2_TILING.md#11-a-uniform-transfer-lemma), all but \(O(Q^{1-\eta/8})\) denominators in the dyadic interval have a positive fraction of their reduced grid points in this union. It remains to bound the number of stopping pairs inside it.

## 2. Encoding the four roots

Suppose \(N\le q^x\le Q^{x'}\). Ordinary greedy growth gives \(n_i\le 4n_{i+1}^{2/3}\) and, more precisely, \(n_i/4\le(n_{i+1}/4)^{2/3}\) on this interval. Five roots starting at \(d\) would give \(d\le4Q^{16x'/81}\), contradicting (2). All roots through \(d\) are below \(q\). The input denominator requires a positive maximum \(q\)-valuation, and at least three maximizers since \(v_q(q)=1\) is below twice that maximum. Thus the final four roots in forward order are
\[
                     d,\quad qc,\quad n_1,\quad n_0 .
\]
The maximum is 1 since \(qc\le4Q^{4x'/9}<q^2\). Put \(b=\log_Q c\le\bar b+o(1)\), \(w=\log_Q\gcd(c,d)\).

A cost \(\gamma\) means at most \(Q^{\gamma+o(1)}\) choices. Use dyadic boxes for all sizes, with errors \(o(1)\) in the weights. Specify \(F\), its prefix assignments and the lcm of \(c,d\) at cost at most
\[
                         a+b-w+\varepsilon .
\]
The lcm determines \(c,d\) up to divisor choices. Products of polynomial size split into \(O(\log\log Q)\) positions at subpower cost, as in [R2_TILING §1.3](refs/main-sq/R2_TILING.md). Indeed primes up to \(\sqrt{\log Q}\) can be specified by exponent lists, and the \(O(\log Q/\log\log Q)\) remaining occurrences by their positions. Record the marks dividing \(cd\) and their groups as divisors. In group \(j\) let \(P_{d,j}\) be the product of marks dividing \(d\), including any dividing \(c\) as well. Let \(P_c\) contain all marks dividing \(c\) alone. Write the group root as \(h'_jG_j\), with \(h'_j\) known and \(G_j\) the remaining marks, all prime to \(cd\). Put
\[
 Y=\prod_jG_j,\quad W=qY,\quad y=\log_Q Y,\quad g_j=\log_Q G_j,
 \qquad e_j=\log_Q P_{d,j}\ (j\ge2),\quad e_1=0,\quad e=\sum_j e_j .
\]
We deliberately omit group 1 from \(e\). Its sole mark either leaves \(G_1=1\) or does not meet \(d\). We have \(g_j+e_j\le a_j+o(1)\) and \(\log_Q P_c\le2a-y-e+o(1)\).

Every prime of \(Y\) occurs exactly once in each of \(n_0,n_1\). An increase would require three new maximizers in two positions. We may specify
\[
                     u=n_0/W,\qquad v=n_1/W
\]
at subpower cost before knowing \(q,Y\). For clarity, outside \(2Fq\) take the product \(T\) of powers in the two large roots above the maximum on \(c,d\). Such excess is shared equally, since a larger unique maximum is impossible and each mark in \(Y\) was just handled. Thus \(Y\mid T\). The integers \(u_0=n_0/(qT),v_0=n_1/(qT)\) away from \(2F\) divide the known lcm. Their parts on \(2F\) cost a subpower by stars and bars on \(o(\log Q)\) primes and \(O(\log Q)\) total exponent. For \(r^h\parallel T/Y\), set \(s=\max(v_r(c),v_r(d))\). All earlier valuations are at most \(s\). The last two exponents are both \(s+h\), so
\[
 (T/Y)^2\ \mid\ (u_0/\gcd(u_0,v_0))^2+(v_0/\gcd(u_0,v_0))^2 .
\]
This follows by clearing the two denominators prime by prime and using integrality of the input there. The right side is known, positive and polynomially bounded. A divisor choice gives \(T/Y\), hence \(u,v\).

With \(S\) the sum of the prefix terms the exact identity is
\[
       u^{-2}+v^{-2}+Y^2/c^2+W^2(d^{-2}+S)=p qY^2 .             \tag{3}
\]
Knowing \(W\) allows completion by factoring and assigning primes at subpower cost. Knowing \(Y\) alone suffices too, because \(q\) divides the numerator of the known positive rational \(u^{-2}+v^{-2}+Y^2/c^2\). All denominators involved in this reduction are \(q\)-units. The completed roots give a unique input.

## 3. Recovering factors of the modulus

First set \(C=c/\gcd(c,dFP_c)\). For two candidates with identical recorded data, subtract (3). At \(r\mid C\), after cancellation of \(u^{-2}+v^{-2}\), every term except the difference over \(c^2\) has valuation at least \(-2v_r(dFP_c)\). In particular a mark meeting both \(c,d\) is already covered by \(d\). Thus \(Y^2\equiv(Y')^2\bmod C^2\). The variables are units at \(C\). The number of possible classes is subpower by the Chinese remainder theorem, with at most four square roots at powers of 2. The total cost, omitting \(O(\varepsilon)+o(1)\) hereafter, is at most
\[
   \max(a+b-w,\ 5a-b-y-2e+w).                                      \tag{4}
\]
Indeed \(\log_Q C\ge b-w-2a+y+e-\varepsilon-o(1)\). Directly giving \(Y\) also costs at most \(a+b-w+y\).

Now specify any collection of whole groups among \(2,\dots,J\). Put \(B=\prod G_j\) on the specified groups, \(X=\log_Q B\), and \(E=\sum e_j\) on them. Use
\[
  P=\prod_{\substack{2\le j\le J\\ j\text{ unspecified}}}P_{d,j},
             \qquad D=d/\gcd(d,cFP).
\]
The product \(P\) here is known from \(d\) and the assignments. The key improvement over charging every \(d\)-contact is
\[
                W^2\equiv(W')^2\pmod{D^2}.                         \tag{5}
\]
Indeed for \(r\mid D\), write \(t=v_r(d)>s=v_r(cFP)\). In (3) group \(d^{-2}\) with all known prefix terms, including group 1 if \(G_1=1\). Every unspecified prefix root has \(r\)-valuation at most \(s\). This is also true in group 1 when \(G_1>1\), since its sole mark then misses \(cd\). After subtraction and cancellation of the \(u,v\) terms, the other terms outside the known coefficient have valuation at least \(-2s\). The known coefficient of \(W^2\) has valuation **exactly** \(-2t\). Either \(d\) alone attains \(t\), or \(t=1\) and precisely one known root shares that inert prime, since \(v_r(F)<t\). In the latter case the two inverse unit squares cannot cancel. This proves (5). The same reasoning covers \(r=2\) via the unique maximum. The cancellation after clearing by the known lcm is the implication `OMA.Disclosure.restore`.

For each \(r\mid B\) assigned to group \(j\), reduction of (3) at \(r^2\) gives
\[
              u^{-2}+v^{-2}+(W/G_j)^2/(h'_j)^2\equiv0\bmod r^2.    \tag{6}
\]
The three denominators are units. As \(G_j\) is known and contains \(r\) exactly once, this gives at most two classes for \(W\bmod r^3\). Since \((D,B)=1\), there are subpower many choices for \(W\) modulo
\[
          M=D^2B^3,\qquad
          \log_Q M\ge 2(a-w-e+E)+3X-2\varepsilon .
\]
Thus the cost for this choice is bounded by
\[
              a+b-w+X+[1+y-2(a-w-e+E)-3X]_+ .                    \tag{7}
\]
Here \([z]_+=\max(z,0)\). Define
\[
 U=2-a-b+w,\quad L=(b+y+2e+w-a-1)/2,\quad
 \Delta=U-L,\quad V=3U-2L .
\]
The two linear expressions in (7) are \(2+X-U\) and \(2+2L-2X-2E\). Thus we win with \(X<U\) and \(X+E>L\).

## 4. Specifying part of one more group

Suppose the next group \(G\) has weight \(g\) and index at least 2. Specify a product \(R\mid G\) of weight \(\rho\), leaving \(h=G/R\) unknown. Do not remove this group's \(P_{d,j}\) from \(P\). At \(r\mid R\), (6) gives the residue of \(W/G\) up to sign, even with \(h\) unknown. Fix one of the subpower many pairs of classes
\[
             W/G\equiv u_*\bmod R^2,\qquad W\equiv v_*\bmod M .
\]
Here \((R,M)=1\), \(\gcd(v_*,M)=B\), and \(0\le u_*<R^2\). Write \(W/G=u_*+R^2 t\), so
\[
 (A+t)h\equiv b_*\bmod M,\qquad
 A\equiv u_* R^{-2},\quad b_*\equiv v_* R^{-3}\bmod M.             \tag{8}
\]
We have \(0\le t\le T_1=Q^{[1+y-g-2\rho]_++o(1)}\), \(1\le h\le H=Q^{g-\rho+o(1)}\), using upward rounding.

If \(M\ge Q^\nu H^2T_1\) for some fixed \(\nu>0\), (8) has subpower many solutions. As in [R2_SPLIT §4](refs/main-sq/R2_SPLIT.md), pigeonhole the multiples of \(A\) up to \(\lfloor\sqrt{M/T_1}\rfloor\) to obtain \(1\le l\le\sqrt{M/T_1}\) with \(s\equiv lA\bmod M\) and \(|s|\ll\sqrt{MT_1}\). Then \((s+lt)h\) is \(o(M)\) and lies in the fixed class \(lb_*\bmod M\), so there is at most one integer value. It is nonzero because \(M/\gcd(b_*,M)\ge M^{2/3}>l\). Each divisor \(h\) gives at most one \(t\). The pair determines \(W\), giving total cost \(a+b-w+X+\rho\).

At the ideal value \(\rho=U-X\), the lower bound for the weight of \(M/(H^2T_1)\), up to the errors reserved above, is
\[
          \min\{V+2E-X-g,\quad 4-2b-2e+2E+X-2g\}.                  \tag{9}
\]
In particular, when both expressions have fixed positive slack and \(X<U\le X+g\), it suffices to choose \(\rho\) slightly below \(U-X\). This saves a fixed amount in the cost while preserving (9). Section 5 also handles near equality from below.

## 5. A uniform ordering of the groups

First work with limiting weights, where \(g_j+e_j\le a_j\). If neither (4) nor direct specification saves, then
\[
                 y\ge U,\qquad 5a-b-y-2e+w\ge2 .
\]
By (2) we have
\[
 \begin{split}
 U&>0,\qquad \Delta\ge(7-6a-2b)/2>0,\\
 V&>8a/27,\qquad L+16a/81<V,\qquad
                    4-2b-2e-8a/9>0 .                            \tag{10}
 \end{split}
\]
For example \(V=U+2\Delta\ge9-7a-3b+w\), \(V-L=3\Delta\), and \(2e\le6a-4\). These are the inequalities of `Disclosure.margins`.

Stop at any successful whole choice in (7). While \(X+E\le L\), we have \(X\le L<U\). A group with \(X+g<V+2E\) may be added in full if \(X+g<U\), or used in §4 if it reaches \(U\). The second expression in (9) is positive by (10). Every group \(j\ge4\) meets the first condition by (10) whenever the process has yet to succeed.

Write
\[
 f=g_1,\quad g=g_2,\quad d'=e_2,\quad h=g_3,\quad c'=e_3,\quad
 K=\sum_{j\ge3}g_j,\quad E_0=\sum_{j\ge3}e_j .
\]
Then \(y=f+g+K,\ e=d'+E_0\), and the total available weight \(Z=g+d'+K+E_0\) satisfies
\[
 Z-L=(1+a-b-w+y)/2-f\ge(3-2b)/2-f>0.
\]
We use one of the following orders, as checked in `Disclosure.route`.

1. If \(g+h<V\), use \(2,3,4,\ldots,J\). The first two additions meet the condition even without any gain from \(E\).
2. If \(g+h\ge V\) and \(g<V\), use \(2,4,\ldots,J\). Indeed \(y\ge f+V\) gives \(Z-L\ge(3-2b)/2+\Delta-f/2>8a/27\ge h+c'\). We can afford to omit group 3.
3. If \(g\ge V\), use \(3,4,\ldots,J,2\). Group 3 fits first since \(h<V\). If \(K+E_0\le L\), then
\[
 K\le b+w-a-1+f+2(g+d')-g
       \le 6a+4b-10+2a/3+8a/9 ,
\]
using \(g\ge9-7a-3b+w\). This gives
\[
 V+2E_0-K-g=7-2a-4b+2w-f-2(g+d')-2K>0
\]
by \(a<17/20,\ b<91/100\). Thus the final addition also fits if needed.

**Uniform slack.** All route conditions needed at a given limiting profile can be written as strict inequalities in the bounded tuple \((a,b,w,f,g,d',h,c',K,E_0)\). For the third route one may use either \(L<K+E_0\) or \(K+g<V+2E_0\). Conditions on groups \(j\ge4\) use only the common gap \(V-L-16a/81\). The compact set of limiting profiles is covered by the two direct tests and the three strict route tests, including (10) for the routes. For the first direct test use \(a+b-w<2\) as well, automatic by (2). Taking a finite subcover with margins gives a fixed \(\sigma>0\) such that some test has all necessary gaps \(>100\sigma\), also for sufficiently small perturbations. This choice is independent of \(J,k\). One may take the compact set defined by the closed weight bounds above, \(K\ge h\), \(E_0\ge c'\), \(K+E_0\le\sum_{j\ge3}a_j\), with all weights nonnegative.

Concretely, on a route stop if \(X+E>L+\sigma\), starting at zero. Add the next group in full if \(X+g\le U-\sigma\). Otherwise choose \(\rho\in[U-X-3\sigma,U-X-2\sigma]\) by accumulating marks, each of weight less than \(\sigma\). This interval is accessible since \(X\le L+\sigma\) and \(\Delta>100\sigma\). The small-group check loses at most \(\sigma\) and (9) loses at most \(12\sigma\). If the algorithm exhausts its list, the total-weight condition guarantees success. Take \(k\) sufficiently large, \(\varepsilon\ll\sigma\), then \(J,\xi\) as in §1. No slack loss is summed over the number of additions, since the price is computed only for the actual final specification. Recording orders, assignments and boxes costs a subpower for fixed parameters. The factor \(F\) costs at most \(\varepsilon\), with modulus losses at most \(2\varepsilon\).

Hence for some \(\nu>0\) the number of selected pairs terminating by \(q^x\) is \(O_x(Q^{2-\nu})\). A prime with at least a fixed small fraction of \(q\) such pairs contributes \(\gg_x Q\). Removing these primes and the exceptions in §1 proves (1).

## 6. What survives the last multiple of the input prime

For the same \(c_xq\) inputs in (1), suppose the word is finite. Write \(B_0\) for the last root divisible by \(q\) and \(R\) for the product of the marked primes of §1. Define the ledger at the cut through \(B_0\), and put
\[
                   Z=\gcd(R^2,\mathcal D_2^2\mathcal D_1).
\]
There is an alternative valid over **all** terminal heights. For \(4\le x<x_*\) we have
\[
     B_0>q^x\quad\text{or}\quad
       \left(B_0<N,\quad Z>q^{1.227},\quad Z\mid\prod_{n_j>B_0}n_j\right).   \tag{11}
\]
For smaller \(x\) take a larger exponent in the construction. Since \(R\) is squarefree, in the second case even the distinct marked primes in the outstanding ledger have product \(>q^{0.6135}\).

Here is the exact divisibility behind this restriction. Write \(L,D_0\) for the lcm and product of all roots through \(B_0\), and \(a'/b'\) for the reduced remainder. More generally, let \(R\mid L\) be any product of inert prime powers coprime to \(q\). Then
\[
      Lq^2R^2\mid D_0 Z,\qquad
                \boxed{\quad b'q^6 R^4\mid(D_0 Z)^2 .\quad}            \tag{12}
\]
In fact \(q\nmid b'\) since there are no further \(q\)-multiples. The reduced input forces \(q\mid L\). Clearing by \(L^2\) shows that at least three roots through the cut attain the maximum at \(q\) and \(b'q^2\mid L^2\). For \(r^j\parallel R\) let \(e=v_r(L)\ge j\). If the maximum occurs once, \(D_0\) contributes at least \(e\) and \(Z\) contributes \(2j\). With two maxima the bound is \(2e+\min(e,2j)\ge e+2j\). With at least three, \(D_0\) alone contributes \(3e\). These cases prove the first divisibility, and its square gives the second. The ledger proves \(Z\mid\prod_{n_j>B_0}n_j\). See [Passage.lean](proofs/Passage.lean) for these implications, including the clipping of the powers at \(R^2\).

If \(B_0\le q^x\), then \(B_0<N\) by (1). Put \(X_0=\log_Q B_0\le x'\). The argument for four roots now applies from \(d\) through \(B_0\), since three \(q\)-multiples must have occurred by then. There may be arbitrarily many further roots. As in [R2_LAST_MULTIPLE](refs/main-sq/R2_LAST_MULTIPLE.md), reverse growth gives
\[
 \log_Q D_0\le3a+(19/9)X_0+o(1),\qquad
 \tfrac12\log_Q b'\ge\tfrac32 X_0-o(1).
\]
The second estimate follows from \(0<a'/b'\ll B_0^{-3}\). With \(\log_Q R\ge 2a-\varepsilon-o(1)\), (12) gives
\[
 \log_Q Z\ge3+a-\tfrac{11}{18}X_0-2\varepsilon-o(1)
       \ge3-\tfrac{67}{162}x'-2\varepsilon-o(1).
\]
At \(x_*\) the last main term exceeds \(1.22758\). Choose \(\varepsilon\) small enough that the errors in each input bound are below \(10^{-4}\) for large \(Q\). The strict margin in `Passage.lower` permits changing the log base to \(q\). This proves (11).

The tests in (11) count remaining copies, so their log includes multiplicities. For comparison, the distinct marked primes dividing \(b'\) have product \(>q^{0.97}\), and those whose squares divide \(b'\) have product \(>q^{0.829}\). Indeed an omitted mark in the first or second test costs at least \(3\) or \(5/2\) respectively in \(v_r(D_0)-v_r(b')/2\), since \(v_r(b')<2\) requires at least three maxima. Subtracting the cost at \(q\) and using the same bounds gives respective lower exponents \(1-x'/162\) and \(6/5-7x'/81\) up to \(O(\varepsilon)+o(1)\).

Neither the lower bound on \(Z\) nor the number of outstanding primes controls how late they can return. The counting estimate of §5 uses that the two large roots are **final**. With later roots, additional terms enter (3) and its two modular reductions need new justification.

