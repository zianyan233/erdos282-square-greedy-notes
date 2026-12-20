# A larger exponent for almost all inert prime denominators

Let \(I=[1/20,1/12]\) and \(N_{\rm last}\) be the final greedy root, with value \(+\infty\) on nontermination.

**Paper theorem.** For each fixed
\[
                 0<x<x_*=\frac{24057}{5600}=4.295892857142857\ldots
\]
there are \(c_x,\delta_x>0\) such that, for large \(Q\), all but \(O_x(Q^{1-\delta_x})\) primes \(q\in[Q,2Q]\) with \(q\equiv3\bmod4\) satisfy
\[
         \#\{p:p/q\in I,\ N_{\rm last}(p/q)>q^x\}\ \ge c_x q .
\]
The previous upper endpoint for \(x\) was \(177147/41336=4.2855380298\ldots\). Both are strict endpoints. This leaves open whether any particular orbit is infinite.

The improvement comes from the size of **one marked inert prime in the third root before the last four**, and the order in which earlier roots are specified. The two-term inert noncancellation in [DISCLOSURE.md](DISCLOSURE.md) is essential to the cost of specifying whole groups. The new distinct-input estimate in [BURN_FIBER.md](BURN_FIBER.md) is independent. [BurnRoute.lean](proofs/BurnRoute.lean) proves the new real inequalities for all profiles. The cylinder and counting arguments here are on paper.

## 1. Phase and selected prefixes

Use logarithms to base \(Q\) for all weights. Take \(\max(x,4.29)<x'<x_*\) and put \(\bar b=4x'/9-1\). Select a closed interval of phases \(a\) of positive length and a band of distinguished prime weights \(r\), both sufficiently narrow, with
\[
\begin{gathered}
 16x'/81<a<0.84858,\qquad \bar b<0.9093,\qquad
 0.23<r<\min(8a/27,\,2-a-\bar b),\\
                 4a/9<r+3(7-6a-2\bar b)/2 .                    \tag{1}
\end{gathered}
\]
For existence, the lower requirement \(4a/9-3(7-6a-2\bar b)/2<2-a-\bar b\) reduces to \(94a/9+4\bar b<25/2\). At \(a=16x'/81\) this says exactly \(x'<24057/5600\). The other bounds leave room (`BurnRoute.phase`). Strictness allows the intervals.

Use the full greedy cylinders of [DISCLOSURE §1](DISCLOSURE.md#1-choosing-a-set-of-prefixes-of-positive-measure), with one change to the prime bands specified below. The root immediately following the prefix is \(d\), of weight \(a\). Group \(j\) means the \(j\)-th root before \(d\). Its weight for fixed \(j\) is \(a_j+o(1)\), where \(a_j=a(2/3)^j\). For clarity, the construction uses the following facts.

* After 4, choose a large initial root in \([M,M^2]\) with \(M\) fixed. At position \(i\) after 4, from root \(t\) use full children up to \(C(i+1)^2t^{3/2}\), except on the last fixed \(J\) transitions, where the children lie in \([T,2T]\), \(T=t^{3/2}\). Telescoping their lengths gives summable relative losses on the first transitions. The normalized logs \((2/3)^{i-1}\log n_i\) differ from the first log by \(O_C(1)\). Choose the initial root and number of transitions as in the cited construction to put the weight of the final prefix root \(m\) in the interior of two thirds of the phase interval. The subinterval of remainders \(((3m^{3/2})^{-2},(2m^{3/2})^{-2})\) has fixed positive relative length and places \(d\) in the required range. The portion before the last \(J\) roots has product \(\le Q^{\varepsilon/2}\) for \(J\) sufficiently large.
* On each of the last \(J\) transitions mark distinct primes \(3\bmod4\) in the child. Given fixed positive shares \(\lambda_i\) with sum 1, take the respective bands
  \[
                   [T^{\lambda_i(1-\xi)},T^{\lambda_i(1-\xi/2)}].
  \]
  Use one share 1 in group 1. In group 3 give one prime the share \(r_0/(8a_0/27)\) for an interior point \((a_0,r_0)\) of (1), and divide the rest into many equal small shares. Narrow the phase and take \(\xi\) small so its actual weight stays in the chosen band for \(r\). In each other marked group split the full weight equally into many small shares. Thus only the marks in groups 1 and 3 can exceed a prescribed small threshold, at most one in each.
* As in the cited proof, each band has reciprocal prime sum bounded below, by the prime number theorem in this fixed progression. Excluding earlier prime factors and repetitions costs \(o(1)\). A product \(P\) of the marks gives \(\gg T/P\) multiples in \([T,2T]\), with cofactor at most \(2T^\xi\). Take \(\xi\) small after fixing \(J\) and all shares. Every such cofactor is smaller than every marked prime in every group, and their product is at most \(Q^{\varepsilon/2}\). Each child is counted at most a fixed number of times, even with repeated equal shares, since the marked primes are recovered as the large prime factors. This gives a positive fraction of full children at each of the last \(J\) transitions. The product \(F\) of all unmarked prefix factors is \(\le Q^\varepsilon\). Every mark occurs once, in a single group and to the first power, and is prime to \(F\).

The resulting union has positive total length bounded below independently of \(Q\). There are at most \(Q^{2-\eta}\) disjoint intervals for some \(\eta>0\), by the length \(\gg Q^{-2\max a}\) of each. The [reduced-grid lemma](refs/main-sq/R2_TILING.md#11-a-uniform-transfer-lemma) gives a positive fraction of reduced inputs there for every denominator in the dyadic range apart from \(O_x(Q^{1-\eta/8})\) exceptions.

## 2. Costs carried over from the four-root argument

Here are the exact estimates used from [DISCLOSURE §§2–4](DISCLOSURE.md#2-encoding-the-four-roots). They require distinct simple inert marks prime to \(F\), one mark in group 1 and an upper bound on \(F\). The only use of small individual weights occurs later, when choosing a partial product.

Suppose the input stops with \(N_{\rm last}\le q^x\le Q^{x'}\). Five roots starting at \(d\) would imply \(d\le4Q^{16x'/81}\) by reverse growth. All roots through \(d\) are below \(q\). Clearing at the inert prime \(q\) forces at least three maxima because the input valuation is \(-1\). Thus the last four roots in forward order are
\[
                       d,\quad qc,\quad n_1,\quad n_0 .
\]
The maximum exponent at \(q\) is 1 by \(qc\le4Q^{4x'/9}<q^2\). Set \(b=\log_Q c\le\bar b+o(1)\), \(w=\log_Q\gcd(c,d)\). Use dyadic size boxes. A cost \(s\) below allows \(Q^{s+O(\varepsilon)+o(1)}\) choices.

Specify \(F\), the lcm of \(c,d\), the assignments of unmarked factors and the marks meeting \(cd\), at cost \(a+b-w\). Denote by \(G_j\) the remaining product of marks of group \(j\), and let \(g_j=\log_Q G_j\). Denote by \(e_j\) the weight of the marks from group \(j\) dividing \(d\), including those also dividing \(c\), except that \(e_1=0\). Write
\[
 Y=\prod G_j,\quad W=qY,\quad y=\sum g_j,\quad e=\sum e_j,\qquad
 U=2-a-b+w,\quad L=(b+y+2e+w-a-1)/2,\quad
 \Delta=U-L,\quad V=3U-2L .
\]
Here \(W\) has the local meaning of [DISCLOSURE.md](DISCLOSURE.md). The terminal pair divided by \(W\) costs a subpower by the common excess and square-divisor argument there. Giving \(Y\) or \(W\) then determines the whole input up to subpower choices. In particular these costs already count starting numerators.

1. The direct costs are \(a+b-w+y\) and \(\max(a+b-w,5a-b-y-2e+w)\). We win if either is strictly less than 2 with fixed slack.
2. When whole groups from \(2,\ldots,J\) have been specified, let \(X\) be the sum of their \(g_j\)'s and \(E\) the sum of their \(e_j\)'s. The unknown \(W\) is confined to subpower many classes modulo a number of weight at least \(2(a-w-e+E)+3X-2\varepsilon\). The term \(2E\) comes from recovering the factors at \(d\) where one known prefix root shares an inert maximum. The two unit squares cannot cancel, as in [Disclosure.restore](proofs/Disclosure.lean). Each revealed simple prime in \(G_j\) also fixes the squared residue of \(W/G_j\) modulo its square. Thus the whole-group cost is
   \[
      a+b-w+X+[1+y-2(a-w-e+E)-3X]_+
       =\max(2+X-U,\,2+2L-2X-2E).                            \tag{2}
   \]
3. For a new group of weight \(g\), specify part of weight \(\rho\) while keeping its \(e_j\) out of \(E\). At the ideal \(\rho=U-X\), the two margins in the short product congruence of [DISCLOSURE §4](DISCLOSURE.md#4-specifying-part-of-one-more-group) are
   \[
                   V+2E-X-g,\qquad 4-2b-2e+2E+X-2g.           \tag{3}
   \]
   If both are strictly positive with slack, a small decrease in \(\rho\) makes the cost \(a+b-w+X+\rho\) strictly less than 2. The congruence determines \(W\) up to subpower choices by the integer product argument there.

## 3. An order that always works

First use limiting weights. If the direct bounds have not won then \(y\ge U\) and \(5a-b-y-2e+w\ge2\). By (1) and `BurnRoute.margins`,
\[
  U>0,\quad \Delta\ge(7-6a-2b)/2>0,\quad V>8a/27,\quad
           V>L+32a/243,\quad 4-2b-2e-8a/9>0 .                \tag{4}
\]
An order succeeds when it reaches \(X+E>L\) with \(X<U\) in (2). Until then \(X\le L\). We can add any group satisfying \(X+g<V+2E\), either in full below \(U\), or partially as it reaches \(U\). The second margin in (3) follows from (4) since \(g\le4a/9\). In particular each group of index at least 5 fits whenever needed.

Write
\[
 \begin{gathered}
 f=g_1,\quad g=g_2,\quad d'=e_2,\quad h=g_3,\quad c'=e_3,\quad i=g_4,\quad j=e_4,\\
 K=\sum_{s\ge3}g_s,\quad E_0=\sum_{s\ge3} e_s,\quad Z=g+d'+K+E_0.
 \end{gathered}
\]
We have \(f\le2a/3,\ g+d'\le4a/9,\ h+c'\le8a/27,\ i+j\le16a/81\), and
\[
 Z-L=(1+a-b-w+y)/2-f\ge(3-2b)/2-f>0 .
\]
The distinguished mark in group 3 either misses \(cd\) or meets it, giving the key separation
\[
                         h\ge r\qquad\text{or}\qquad h\le8a/27-r .
\]
Below, “tail” means groups 5 through \(J\). In every order using group 3, use it **first**.

* If \(h+c'>L\), group 3 alone suffices by \(h<V\).
* Suppose \(h+c'\le L\) and \(g\ge V\). If \(h\ge r\), then \(g\le4a/9<r+3\Delta\le L+3\Delta=V\), impossible. Thus \(h\le8a/27-r\) and \(h+i<V\) by (1) and (4). Use \(3,4,\text{tail},2\). If \(K+E_0\le L\), then
  \[
   K\le b+w-a-1+f+2(g+d')-g\le6a+4b-10+2a/3+8a/9
  \]
  using \(g\ge V\ge9-7a-3b+w\). Consequently
  \(V+2E_0-K-g=7-2a-4b+2w-f-2(g+d')-2K>0\), so the final addition is available.
* If \(g<V\) and \(g+h+i<V\), use \(3,2,4,\text{tail}\).
* For \(g<V\) and \(g+h+i\ge V\), we have \(y\ge f+V\), hence \(Z-L\ge(3-2b)/2+\Delta-f/2>8a/27\). If \(g+h<V\), use \(3,2,\text{tail}\) and omit group 4. If \(g+i<V\), use \(2,4,\text{tail}\) and omit group 3.
* In the remaining case \(g<V\) and \(g+h,g+i\ge V\), use \(2,\text{tail}\). If \(g+d'>L\) the first group suffices. Otherwise \(h,i\ge V-g\ge3\Delta\) and \(y\ge f+V+3\Delta\). Thus
  \[
       Z-L\ \ge\ (3-2b)/2+(5/2)\Delta-f/2\ >\ 40a/81
                       \ \ge\ h+c'+i+j .
  \]
  Both groups can be omitted.

These are the six strict alternatives of `BurnRoute.order`. The comparisons choosing a case may include equality. The resulting sufficient conditions for a given order are open.

## 4. Uniform slack and completion

The bounded profiles with \(a,r\) in the closed bands, \(b\le\bar b\), nonnegative weights, the displayed group caps, \(h+i\le K,\ c'+j\le E_0,\ K+E_0\le\sum_{s\ge3}a_s\), and the distinguished mark separation form a compact set. Use the union of the two direct tests and the strict sufficient conditions of the six orders, including (4) for the orders and \(r<U\) from (1). By a finite subcover choose \(\sigma>0\) so some test has all its required gaps \(>100\sigma\), also under sufficiently small perturbations. This uses only aggregate weights of groups after 4.

Take all small marks of weight less than \(\sigma\), and \(\varepsilon\ll\sigma\), then take \(J\) large and \(\xi\) small as in §1. Stop at \(X+E>L+\sigma\), starting at zero. Otherwise add the next group in full if \(X+g\le U-\sigma\). If that fails choose a part whose weight is in
\[
                      [U-X-3\sigma,\ U-X-2\sigma].
\]
This interval is reachable since \(X\le L+\sigma\), \(\Delta>100\sigma\), and the available weight exceeds \(U-X-\sigma\). In group 3, if the distinguished mark remains, take it first. At that stage \(X=0\), so \(r<U-100\sigma\) leaves room to reach the interval using the small marks. In every other partial choice only small marks are present. Group 1 is never used. This explains the need to put group 3 first. The small-group estimate loses at most \(\sigma\) and (3) loses at most \(12\sigma\). There is no accumulated cost error from trying earlier groups, because (2) or (3) applies once to the final selection.

Consequently at most \(O_x(Q^{2-\nu})\) selected reduced pairs stop by \(q^x\), for some fixed \(\nu>0\). At most \(O_x(Q^{1-\nu})\) primes can have a fixed positive fraction of \(q\) such pairs. Combining this with the grid exceptions in §1 proves the assertion. The proof gives no result at \(x=x_*\), and the constants can deteriorate as \(x\) approaches it.
