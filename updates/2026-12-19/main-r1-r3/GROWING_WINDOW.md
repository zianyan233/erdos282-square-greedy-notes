# A uniform estimate for growing return times on every denominator slice

This is an unconditional paper proof. It applies even to unreduced points and includes highly divisible denominators. The [formalized fixed-time estimate](proofs/Checkpoint.lean) and [uniform estimate with a loss](proofs/Uniform.lean) are independent of this argument. The [limiting inequalities](proofs/CheckpointStar.lean) and the [small-product calculation](proofs/Composite.lean) have also been separated for verification. The count of factorizations, extraction of limiting weights and quadratic norm estimate are paper arguments.

## Statement

Fix \(C>0\), a nonnegative integer \(L\), and set \(\beta=3/2\). For any integer \(b\ge2\) and any rational shift \(P_0\) with \(q_0=\operatorname{den}(P_0)\le b^C\), count the distinct \(1\le a\le b\) for which \(x=a/b-P_0>0\) has **either** a positive unit remainder within \(k\) choices **or** a zero remainder within \(k+1\) choices of the least-unused square algorithm. Allow any initial set of at most \(L\) forbidden roots, even a different set for each \(a\). One can include the event that \(x\) itself is a unit fraction.

There is a constant \(k_0(C,L)\) such that for all \(k\ge k_0\) this count is
\[
  \boxed{\quad \ll_{C,L} b^{1-\beta^{-(k-1)}}.\quad}                \tag{1}
\]
There is **no dependence on \(k\)** in the implicit constant. For a fixed prescribed prefix set \(P_0\) to its sum and add its length to \(L\). It suffices to count the positive residuals. Any zero residual at the prefix adds at most one numerator. A terminal hit from a positive remainder requires that the value immediately before the last subtraction be a positive unit. This reduces the argument to counting the unit events.

In particular the proportion in the interval of the question is
\(O_{C,L}(\exp(-\beta^{-(k-1)}\log b))\), and it tends to zero through
\(k\le\log_\beta\log b-\omega(1)\). The repository's [cylinder theorem](repo-latest/docs/CYLINDERS.md) studies the time to cross a prescribed root scale. This result counts positive unit remainders and zero remainders directly, with no cutoff on the size of the last root. It leaves open returns beyond the growing window.

## A choice of thresholds with a summable error

First count hits at exactly \(j+1\) choices. Put \(s=\beta^{-j}\log b\). For now assume \(s\ge C_L+1\) where \(C_L=\sum_{i\ge0}\beta^{-i-1}\log(2i+L+2)\). In particular \(j=O(1+\log\log b)\). Put \(\lambda=s-C_L\). Number the \(j\) preceding roots temporarily in forward order from 0 and define
\[
 R_0=1,\qquad X_i=(i+1)e^{\lambda/2}R_i^{1/2},\quad
 Y_i=\lceil X_i\rceil+L+i,\quad R_{i+1}=R_iY_i.
\]
If the first root larger than its \(Y_i\) occurs at \(i<j\), then at most \(R_i\) words precede it. For each word the entering remainder is smaller than \(1/X_i^2\), since among the roots from \(\lceil X_i\rceil\) to \(Y_i\) at most \(L+i\) are unavailable. This costs at most \(R_i + b e^{-\lambda}/(i+1)^2\) numerators. Now \(R_{i+1}\ge2R_i\) and
\[
 \log R_{i+1}\le\beta\log R_i + \lambda/2 + \log(2i+L+2).
\]
Thus \(\log R_i\le (\lambda+C_L)\beta^i-\lambda\). In particular \(R_j\le b e^{-\lambda}\), and the sum of all the preceding costs is \(O(b e^{-\lambda})\).

For the remaining words, final roots \(n>\sqrt b\) cost only \(O(R_j)\). For large \(b\), \(\lfloor\sqrt b\rfloor-(L+j)\ge\sqrt b/2\), so the entering remainder is at most \(4/b\) by the same argument. From now on \(n^2\le b\). Write the earlier roots in **reverse order** \(n_0,\ldots,n_{j-1}\), closest to the final one first. Our choices give
\[
 N=\prod_i n_i\le R_j\le b,\qquad
 \log_b n_i\le \eta_i+O_L(\log(j+2)/\log b),\qquad
 \eta_i=\tfrac13(2/3)^i.                                         \tag{2}
\]
Indeed \(\log Y_{j-1-i}\le s\beta^{j-1-i}/2 +\log(2j+L+2)\). The total error in (2) is \(o(1)\), uniformly in the stated range. The capacities sum to 1 over all nonnegative indices.

## The arithmetic of the last choice

Fix an earlier word and put
\[
 P=P_0+\sum_i n_i^{-2},\qquad bP=R/H\quad\text{in lowest terms},\qquad B=bH.
\]
The entering remainder is \(A/B\) with \(A=aH-R>0\). It need not be reduced, but \((A,H)=1\). If the last root \(n\) leaves \(1/t>0\), set
\[
 g=(n^2,B),\quad e=n^2/g,\quad u=B/g,\quad D=Ae-u,\qquad
 c=(n^2,b),\quad v=n^2/c,\quad F=gD/c .
\]
Then \(Dt=Be\) and \((D,e)=1\), so \(D\mid B\). Also \(D\mid g\gcd(A,B)\), since \((D,u)=(A,u)\) and \(D\mid gu\). Thus the number of candidate numerators is at most
\[
 \tau(B)^2\max_{1\le m\le 2B}\tau(m)=b^{o(1)}                     \tag{3}
\]
per word, since \(g,D\mid B\), \(e\mid B/g+D\), and \(B\le b q_0 N^2\). At entry, \(x=1/t\) alone costs \(b^{o(1)}\) by divisibility.

**Small products.** If \(F\le H/b\) and \(v>\sqrt b\) there is at most one numerator per word. Indeed \(A v=(b/c)H+F\) implies that for two candidates
\[
                H\mid F_1 v_2 - F_2 v_1
\]
because \(A\equiv-R\pmod H\). Both positive terms are at most \(H\), forcing equality. Thus \(F/v=B/t\) is the same for both. Subtracting the two identities shows that the two fractions \((b/c_i)/v_i\) differ by an integer. They are reduced, so \(v_1=v_2=v\) and \(b/c_1\equiv b/c_2\pmod v\). Multiplication by \(c_1,c_2\) and cancellation of the unit \(b/c_1\) gives \(c_1\equiv c_2\pmod v\). But \(c_i v\le b<v^2\), so \(c_1=c_2\) and both numerators agree.

We next give a uniform power saving for the other cases, namely \(v\le\sqrt b\) or \(F>H/b\).

## Removing sparse earlier words and numerators

Factor each earlier root as \(n_i=v_i w_i\), keeping in \(w_i\) precisely the primes of exponent one in the **whole product** \(N\) and absent from \(2bq_0\). Thus the \(w_i\) are odd, squarefree, pairwise coprime and coprime to \(2bq_0\prod v_i\). Here \(v_i\) refers to an earlier root factor, distinct from the final scalar \(v\). Write \(V=\prod v_i\).

For any fixed \(\gamma>0\), words with \(N\le b^{1-\gamma}\) or \(V>b^\gamma\) cost \(O(b^{1-c_\gamma})\) numerators for some \(c_\gamma>0\). The number of assignments of the factors of any fixed product to the earlier roots respecting (2) is \(b^{o(1)}\), uniformly. Use the divisor estimate at any fixed number of leading positions and pay the raw ranges in the tail, then let that fixed number tend to infinity. This proves the first bound using (3). For the second bound, \(V\) is a product of an integer supported on \(2bq_0\) and a powerful integer. There are \(b^{o(1)}\) choices of the former up to \(b\), by stars and bars on \(o(\log b)\) distinct primes with \(O(\log b)\) total exponent. Powerful integers up to \(Y\) cost \(O(\sqrt Y)\) via the representation as a square times a cube. Thus in each box \(Y<V\le2Y\) there are at most \(b^{o(1)}\sqrt Y\) choices of \(V\), and \(\le b/Y\) choices of \(N/V\). Apply the same assignment bound and (3).

Write \(bP_0=R_0'/H_0'\) in lowest terms and \(A_0'=aH_0'-R_0'\). Discard also numerators with \((A_0',b)>b^\gamma\). Each divisor of \(b\) gives at most one residue class for \(a\) modulo that divisor, since \((R_0',H_0')=1\). This costs \(b^{1-\gamma+o(1)}\). We have
\[
                 (A,B)=(A,b)\mid V^2(A_0',b).
\]
In fact for \(p^e\parallel b\), put \(k=e-2v_p(V)\). When \(k>0\), \(A/H-A_0'/H_0'=-b\sum n_i^{-2}\) has \(p\)-valuation at least \(k\). If the initial fraction is nonintegral there, both numerators are units after reduction. Otherwise their valuations truncated at \(k\) coincide. This proves the displayed claim also when \(k\le0\), where it is automatic.

## Three encodings and a quadratic norm equation

It remains to show that for some fixed \(\gamma,\delta>0\), the words with
\(N>b^{1-\gamma},\ V\le b^\gamma,\ (A_0',b)\le b^\gamma\) and either \(v\le\sqrt b\) or \(F>H/b\)
give \(O(b^{1-\delta})\) numerators. We argue by contradiction with \(\gamma\to0\). If no such pair exists, take a sequence with \(b\to\infty\), \(j=O(1+\log\log b)\), \(N=b^{1-o(1)}\), \(V=b^{o(1)}\), and \(b^{1-o(1)}\) distinct numerators from these words. For instance take \(\gamma=\delta=1/r\), choose a failure arbitrarily far out for each \(r\), and retain one witness for each numerator.

At a prime of \(w_i\) only one earlier summand has a pole, of order two. Hence
\[
 H=H_*\prod_i w_i^2,\qquad H_*\mid q_0 V^2,\qquad H/H_*=b^{2-o(1)}.
\]
Write \(h_i=(w_i,n),\ u_i=w_i/h_i,\ h=\prod h_i,\ n=hm\). Here \(u_i\) is a root factor and is distinct from the earlier scalar \(u=B/g\). Factor \(m=m_b m'\), where \(m_b\) contains the full part of \(m\) on primes of \(2bq_0\). Then
\[
  g=g_* h^2,\quad g_*\mid c H_*,\quad g_*\mid m^2,\qquad
  D=D_*\prod_i D_i,\quad D_*\mid g_*(A,B),\quad D_i\mid h_i^2,
  \qquad e=m^2/g_* .
\]
Indeed \(g_*\mid bH_*\), and its part from \(b\) is covered by \(c=(n^2,b)\) in the sense that \(g_*/c\mid H_*\). Also \((A,B)\mid b\), and \(D\mid g(A,B)\). In particular \(g_*\le m_b^2 b^{o(1)}\), since its part away from \(2bq_0\) divides the corresponding part of \(H_*\), which divides \(V^2\). Hence \(D_*\le m_b^2 b^{o(1)}\).
Write \(h_i^+=\operatorname{rad}(D_i)\) and \(h_i^-=h_i/h_i^+\). The following congruences will be used:
\[
 \begin{split}
 u_i^2 &\mid v_i^2 D+b H_*\Big(\prod_{r\ne i} w_r^2\Big)e,              \tag{4}\\
 D_i &\mid (v_i u_i)^2+\Big(m\prod_{r\ne i}h_r\Big)^2.                 \tag{5}
 \end{split}
\]
For (4) reduce \(Ae=B/g+D\) at \(u_i^2\). Only the \(i\)-th summand contributes to \(R\) modulo \(u_i^2\), and \(g\) is a unit there. For (5) take \(p^f\parallel D_i\). Then \(p^2\parallel H\), \(p^2\parallel g\), \(p\nmid e\), and \(p\parallel n\). The identity
\(A e-B/g\equiv0\pmod{p^f}\) gives
\((n_i/p)^2+(n/p)^2\equiv0\pmod{p^f}\) by cancelling the unit \(bH/p^2\) and clearing the other unit factors. Divide by \((h_i/p)^2\) and combine.

Record which of \(v\le\sqrt b\) and \(F>H/b\) applies, dyadic boxes for \(h_i^+,h_i^-,u_i,D_i,m'\), and the exact \(v_i,H_*,g_*,D_*,m_b\). These data have \(b^{o(1)}\) choices. For \(v_i\) use \(V=b^{o(1)}\) and the divisor assignment bound. For \(H_*,g_*,D_*\) use divisibility into \(b q_0 V^2\), and for \(m_b\) use stars and bars. Keep a class with \(b^{1-o(1)}\) numerators. After taking a diagonal subsequence let
\[
 z_i=\lim\log_b h_i,\quad p_i=\lim\log_b h_i^+,\quad
 r_i=\lim\log_b u_i,\quad d_i=\lim\log_b D_i,\quad
 y=\lim\log_b m',\quad f=\lim\log_b m_b,\quad z=\sum z_i,\quad d=\sum d_i .
\]
The notation \(p_i\) here denotes a real exponent. Pad missing factors by ones. By (2) all tails are uniformly negligible after a sufficiently long fixed truncation, and all dyadic rounding costs combined are \(o(1)\) on this scale. The capacities must all be attained since the sums of the \(\eta_i\) and of the limiting weights of the \(w_i\) both equal 1. Thus
\[
 z_i+r_i=\eta_i,\quad d_i/2\le p_i\le z_i,\qquad
 y+f\le M:=1/2-z.                                                    \tag{6}
\]

Specifying every \(h_i^+,h_i^-,u_i\) directly would cost exponent 1, and \(m'\) would cost \(y\) more. The \(D_i\) for specified labels can be chosen at total cost \(o(1)\), since their product divides \(h^2\) and the supports are disjoint. All encodings below recover the roots, hence the numerator up to the cost (3). They must cost at least 1 on the limiting scale.

1. Omit \(u_i\) and pay for \(m'\). By (4), \(u_i\) divides a known positive polynomially bounded integer. Hence \(r_i\le y\) for every \(i\).
2. Omit \(h_i\) and \(m'\). For all \(j\ne i\) equation (5) specifies the square of \(m' h_i\) modulo \(D_j\), with unit coefficients and unit right side. The moduli are pairwise coprime. Modulo their product there are \(b^{o(1)}\) classes by the elementary square-root bound for units modulo prime powers. The cost of the product is at most \((z_i+y-d+d_i)_+\). Splitting it and recovering the other omitted labels uses only divisors. Hence whenever \(z_i>0\), we have \(d-d_i\le y\).
3. Omit \(h_i^+\), pay for \(m'\), and also omit \(u_j\) for any \(j\ne i\). The positive right side of (5) for \(i\) is known, since it uses neither omitted quantity. It gives \(D_i\) by divisibility, then \(h_i^+=\operatorname{rad}(D_i)\). Equation (5) for \(j\) now saves \(\min(r_j,d_j)\) on \(u_j\) by square roots of units. Thus \(p_i+\min(r_j,d_j)\le y\).

If \(v\le\sqrt b\), then \((hm')^2\mid v\), so \(z+y\le1/4\), contradicting \(1/3=z_0+r_0\le z+y\). Therefore \(F>H/b\). Using \(g_*/c\le H_*\) and \(D_*\le m_b^2 b^{o(1)}\), we get
\[
 b^{1-o(1)}=\frac{H}{bH_*}
       <\frac{F}{H_*}\le h^2 D_* \prod_i D_i,\qquad
                 d\ge 2M-2f\ge 2y .                                 \tag{7}
\]
The normalization by \(c\) is important when the final root meets the square part of \(b\).

We have \(y>0\), since \(y=0\) forces \(r_i=0\) for all \(i\) and then \(z=1\). From (6) and (7), \(z\ge d/2\ge y\), so \(y\le1/4\). Each positive \(z_i\) forces \(d_i\ge d-y\ge d/2>0\) by encoding 2. There are at most two such indices. Index 0 occurs since otherwise \(r_0=1/3>y\).

If there are two, then both \(d_i\) equal \(y\). Encoding 3 forces both corresponding \(r_i\le y/2\). For the pair \(0,1\) this contradicts \(r_0+r_1=5/9-z=M+1/18\). For the pair \(0,j\) with \(j\ge2\), we have \(y\ge r_1=2/9\) and \(r_0=1/3-z+z_j\ge 3y/2-1/6>y/2\).

Only index 0 remains. Now \(y\le M-f\le d_0/2\le p_0\le y\) by (6), (7) and encoding 3. Since \(y\ge r_1=2/9\) and \(z\ge y\), we have \(f\le 1/2-2y\le1/18\), in particular \(2f<y\). Write
\[
 E=h_0^+,\quad U=v_0u_0,\quad W=m\prod_{i\ne0}h_i,\quad
 J=E^2/D_0,\quad K=(U^2+W^2)/D_0 .
\]
Both \(J,K\) are positive integers by (5) and \(D_0\mid E^2\). We have \(J=b^{o(1)}\) and \(K\le b^{2f+o(1)}\) since \(d_0=2y,\ r_0\le y\). Omit \(E,m'\), recording \(J,K\) instead. With \(U\) known,
\[
                    (JW)^2-JK E^2=-J^2 U^2\ne0.
\]
This leaves only \(b^{o(1)}\) possibilities for \(E,W\) by the elementary estimate below, hence also for \(m'\). The total cost \(1-p_0+2f<1\) contradicts the class size. This proves the asserted uniform saving.

**Quadratic norm estimate.** For integers \(0<D',\ C'\ne0\) of polynomial size, the equation \(X^2-D'Y^2=C'\) has \(b^{o(1)}\) positive integral solutions of polynomial size, uniformly. Absorb the square factor of \(D'\) into \(Y\). If the remaining coefficient is 1, factor a difference of squares. Otherwise call the remaining squarefree coefficient \(d'\ge2\). Remove \((X,Y)\), whose square divides \(C'\), and write the new equation \(x^2-d'y^2=c'\) with coprime \(x,y\). Then \(y\) is invertible modulo \(|c'|\), and \(x/y\) is a square root of \(d'\) there. At a prime dividing \(d'\), only the first power can admit this congruence, by squarefreeness. Elsewhere there are at most two roots per odd prime power and at most four at 2. Thus the number of classes is subpower. Within a fixed class, any two values of \(x+y\sqrt{d'}\) have quotient in \(\mathbb Z[\sqrt{d'}]\) by rationalization, since the two coefficients of the numerator are divisible by \(c'\). Its norm is 1. If larger than 1, the quotient is at least 2, since half its sum with its reciprocal is an integer greater than 1. This leaves only \(O(\log b)\) possibilities in each class.

## Summation

Combining the sparse words and all the encodings, there exists \(\delta>0\) such that the count at exactly \(j+1\) choices is
\[
 O_{C,L}\big(b\exp(-\beta^{-j}\log b)+b^{1-\delta}\big)
\]
whenever \(\beta^{-j}\log b\ge C_L+1\). For \(s_*=\beta^{-(k-1)}\log b\ge C_L+1\), sum over \(j<k\). The first terms sum to \(O(b e^{-s_*})\) since \(\sum_{i\ge0}e^{-s_*\beta^i}\ll e^{-s_*}\) for \(s_*\ge1\). The second terms and the entry count are absorbed for \(k\ge k_0\) with \(\beta^{-(k_0-1)}<\delta/2\). When \(s_*<C_L+1\), use the trivial bound \(b\). Any bounded range of denominators excluded by the large-\(b\) argument is absorbed into the implicit constant using the same trivial bound, uniformly over all \(k\). This proves (1).

Summing (1) over \(b\le Q\) gives \(O_{C,L}(Q^{2-\beta^{-(k-1)}})\), also valid with the reduced-input restriction. An actual prefix of fixed length and polynomially bounded roots gives a shift of polynomial denominator, with the length added to \(L\). The estimate is per prescribed prefix. Summing it over many varying prefixes still costs their multiplicity.
