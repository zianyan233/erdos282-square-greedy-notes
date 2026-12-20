# Greedy squares · Terminal pair rigidity and a joint sieve

**OPEN_PARTIAL.** A new Lean obstruction bounds the penultimate root in terms of the debt and forces a single norm in the upper range. A joint sieve saves a factor \((\log Y)^{3/4}\) on terminal records, on paper. Different pasts can give the same record. The count does not resolve nontermination.

## Which factors actually split

Let \(N<K\) be the final two roots, \(B\) the lcm of all earlier roots and \(q\) the reduced input denominator. Use the minimal clearing root
\[
 H=\operatorname{lcm}\left(B,\prod_p p^{\lceil v_p(q)/2\rceil}\right),
 \quad D=\mathcal D_2(m-2),\qquad W=H/D .
\]
The quotient \(Q=N/\gcd(N,H)=K/\gcd(K,H)\) has only split primes. The cofactors \(N/D,K/D\) can both contain old inert primes. For example take the sum of the inverse squares of
\[
 4,\ 3\cdot2^3,\ 3\cdot2^6,\ 3\cdot2^{12},\ 3\cdot2^{24},\
 7\cdot2^{50},\ 21\cdot2^{109},\ 21\cdot2^{212}.
\]
[Exact replay](experiments/final5.py) gives this greedy word in \([1/20,1/12]\), with reduced denominator \(2^{424}\), \(D=7,\ \mathcal D_1=1,\ Q=1\). Both unpaid cofactors contain 3, already seen four times. Delayed simultaneous payment is one possible behavior. No uniqueness assertion for this mechanism is needed.

## Verified obstruction

Assume \(N>1\) and \(N^{-2}+K^{-2}<(N-1)^{-2}\), the ordinary greedy upper gap. In the interval above this holds throughout. For a general unused-root sequence this requires that the preceding candidate was available. [FinalFive.lean](proofs/FinalFive.lean) uses [DebtOverlap.joint](proofs/DebtOverlap.lean) and proves that for some positive \(a,b,c,Q\)
\[
 W=ab,\quad c\mid W,\quad N=DaQ,\quad Kc=HQ,\quad Q^2\mid b^2+c^2,
 \qquad (2N-3)(ac)^2<4W^2 .
\]
Indeed \(a=\gcd(N,H)/D,\ b=H/\gcd(N,H),\ c=H/\gcd(K,H)\).
Insert \(K/N=W/(ac)\) into the gap and use \(4(N-1)^2=(2N-3)(2N-1)+1\). Therefore
\[
 \boxed{N\le2W^2+1,\qquad
 2N>W^2+2\ \Longrightarrow\
 N=DQ,\quad K=HQ,\quad Q^2\mid W^2+1.}
\]
The implication follows because \(ac\ge2\) would violate the scaled gap. In particular \(D^2(N-1)\le2H^2\). If \(2D>W^2+2\), even before computing \(N\) the second conclusion is mandatory. If also \(W^2+1\) is squarefree, the only possible pair is \(D,H\). At any fixed \(W\) there are only \(W^{o(1)}\) possible normalized pairs \((N/D,K/D)\), by divisor bounds. The rigidity proof allows any larger clearing root as well.

**A second, simultaneous exclusion.** For every prime \(p\mid D\),
\[
                  \left(\frac{b^2+c^2}{p}\right)=-1.                \tag{1}
\]
Indeed set \(L=HQ=Nb=Kc\). At \(p\) the minimal \(H\) has exactly the old exponent, and \(Q\) is prime to \(p\). Thus exactly one earlier term becomes a unit square after clearing with \(L^2\). Since \(p\nmid q\), the norm must be its negative modulo \(p\). This is a nonsquare. The Lean theorem **character** proves the implication at scale \(L\) given the unique earlier unit. In the rigid range (1) tests \(W^2+1\) itself against every solitary prime. A single square residue excludes the pair regardless of \(Q\).

## A count over all heights with \(W\le Y\)

Count distinct records \((H,D,N,K)\) satisfying the preceding necessary conditions, including (1), with the greedy gap and \(W\le Y\). For \(Y\ge3\) the following bounds hold on paper.
\[
 \#\mathrm{records}\ll \frac{Y^3}{(\log Y)^{3/4}},\qquad
 \#\mathrm{records\ with\ }\ell\mid W
   \ll_\epsilon\frac{Y^3}{\ell(\log Y)^{3/4}}
 \quad(\ell\equiv3\bmod4\text{ prime},\ \ell\le Y^{1-\epsilon}).
\]
The latter includes inputs of denominator \(\ell\) because \(\ell\mid H,\ \ell\nmid D\). Take \(0<\epsilon<1\), or \(\ell=1,\epsilon=1/2\) for the first estimate.

Since \(2N-3\ge N/2\), we have \(D\le X=8Y^2/(a^3c^2Q)\). Put \(\eta=\epsilon/10\). Terms with any of \(a,c,Q>Y^\eta\) cost at most \(Y^{3-\eta+o(1)}/\ell\) by the fixed-\(W\) divisor bound and the count of multiples of \(\ell\).

Fix the remaining \(a,c,Q\). Put \(l=\ell/\gcd(a,\ell)\), so \(l\mid b\). Since \(\gcd(c,Q)=1\) by the definition of \(Q\), the norm gives at most \(2^{\omega(Q)}\) classes of \(b\) modulo \(Q^2\). Here \(\omega\) counts distinct primes, all odd and split in \(Q\). By CRT with \(l\) each class gives a progression \(b=b_0+lQ^2t\), with interval length at most \(Z=2Y/(alQ^2)\). We have \(X\ge Y^{2-6\eta}\) and \(Z\ge Y^{\epsilon-3\eta}\).

Sieve the rectangle of \(D,t\). At odd split primes exclude \(p\mid D\), a fraction \(g(p)=1/p\). At inert primes other than \(\ell\), the progression is invertible and we exclude \(p\mid D\) with \(b^2+c^2\) square. If \(p\nmid c\) there are exactly \((p-1)/2\) such \(b\bmod p\), by factoring \((z-b)(z+b)=c^2\) and noting \(z\ne0\). If \(p\mid c\) every \(b\) qualifies, and we use just the same number of exclusions. Thus \(g(p)=(p-1)/(2p^2)\) suffices. Omit 2 and \(\ell\).

For completeness take \(R=Y^{\epsilon/100}\), extend \(g\) multiplicatively on squarefree products of the sieving primes and put \(f(p)=g(p)/(1-g(p))\), also multiplicative. For a product \(r\) simultaneous exclusions count \(XZg(r)+O(X+Z+r)\) in a containing rectangle of side lengths \(X,Z\), by CRT since at most \(r\) residue pairs occur modulo \(r\). Let \(G=\sum_{d\le R} f(d)\), all sums restricted to these squarefree products. Mertens in the two fixed progressions gives \(\prod_{p\le R^\kappa}(1+f(p))\gg_\kappa(\log R)^{3/4}\), uniformly after omitting one prime. At least half this weight lies at \(d\le R\) for small fixed \(\kappa\), since the weighted mean of \(\log d\) is \(\sum g(p)\log p=O(\kappa\log R)\) on these primes. This proves the same lower bound for \(G\).

Square the sum of weights \(\lambda_d\) over simultaneous exclusions that hold, including \(\lambda_1=1\). Choose them by descending inversion of
\[
 \sum_{d\le R,\ r\mid d}\lambda_d g(d)=\mu(r)f(r)/G .
\]
Inversion gives \(\lambda_1=1,\ |\lambda_d|\le f(d)/g(d)\le d\).
The main quadratic form is \(1/G\) by
\(g([d,e])=g(d)g(e)\sum_{r\mid(d,e)}1/f(r)\).
The total count is at most \(XZ/G+O(R^4(X+Z+R^2))\), with a power saving in the error. Finally sum over the classes and parameters. The remaining weight
\(\sum_{a,c,Q}2^{\omega(Q)}/(a^4c^2Q^3l)\)
is \(O(1/\ell)\), splitting at \(\ell\mid a\) for prime \(\ell\). This proves the bounds.

The extra quarter power comes from testing the variable norm at the inert primes, beyond the half power from the support of \(D\). No uniform Landau estimate in a varying character modulus is assumed. The records forget the earlier roots. Neither a bound on their multiplicity in starting numerators nor control at unrestricted \(W\) follows.

## Reproduction

Run **./verify.sh --final5 >verify_final5.log 2>&1**. The [audit](verify_final5.log) rebuilds the four relevant modules under the requested lock, checks all theorem dependencies and runs the exact example, boundary and local-density tests. The analytic sieve is outside Lean.
