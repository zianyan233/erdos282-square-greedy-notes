# An elementary prime-denominator cutoff above \(15/4\)

Fix an integer \(j\ge0\). For all but \(O_j(X^{1-1/400})\) primes \(\ell\in(X,2X]\) with \(\ell\equiv3\bmod4\),
\[
        \boxed{\displaystyle
        N\left(\frac{\lceil\ell/16\rceil+j}{\ell}\right)
                    \gg_j \ell^{243/64}.}
\]
Here \(N=+\infty\) on nonterminating inputs and is the last root otherwise. The input lies in \(I=[1/20,1/12]\) for large \(X\). The exceptional bound gives relative density zero among these primes by the prime number theorem in the progression. The counting argument itself uses no estimates on the distribution of primes. It says nothing about the number of terminating numerators in the whole interval for a given \(\ell\).

## Parameters

Write \(Y=\sqrt X,\ p=\lceil\ell/16\rceil+j,\ d=16p-\ell\). Work separately with each of the finitely many possible \(d\). As in [the sparse bounds](sparse.md), the first roots are \(4,n,m\), where
\[
 n=\lceil 4\sqrt{\ell/d}\rceil\asymp_j Y,\qquad
 z=d n^2-16\ell\in[1,C_jY],\qquad
 m=\lceil4n\sqrt{\ell/z}\rceil.
\]
Thus \(n,z\) determine \(\ell\). Put \(\eta=1/200\) and discard \(z<Y^{1-\eta}\), costing \(O_j(Y^{2-\eta})\) choices. Now
\[
 Y^{3/2}\ll_j m\ll_j M=Y^{3/2+\eta/2}.
\]
In particular \(n,m<\ell\). The next residual numerator \(s=z m^2-16 n^2\ell\) is positive since \(z\) and \(m\) are both units modulo \(\ell\). Write \(h\) for the fourth root,
\[
 h=\left\lceil4mn\sqrt{\ell/s}\right\rceil.
\]
We show that \(h\) is a multiple of \(\ell\) for at most \(O_j(Y^{1-\eta})\) choices of \(z\) per \(n\). On the other inputs the first four roots are prime to \(\ell\). Three or more additional roots divisible by \(\ell\) are required for termination, by the inert-prime argument in [the sparse bounds](sparse.md). The five growth steps from \(n\) yield \(N\gg n^{(3/2)^5}\), as claimed.

## Consequences of a fourth root divisible by \(\ell\)

Suppose \(h=k\ell\). Greedy growth gives \(k\gg_j Y^{1/4}\). The two ceiling inequalities give
\[
 \begin{split}
   &(k\ell-1)^2s<16 m^2 n^2\ell\le k^2\ell^2s,\qquad
       s\ll m^2 n^2/(k^2\ell),\\
   &0\le(k^2\ell z-16 n^2)m^2-16 k^2 n^2\ell^2<2ks .
 \end{split}
\]
For real \(t\in[Y^{1-\eta},C_jY]\) define
\[
  e(t)=\frac{d n^2-t}{16},\qquad
  f_k(t)=4n\sqrt{\frac{e(t)}{t-16 n^2/(k^2e(t))}},\qquad
  f_\infty(t)=4n\sqrt{\frac{e(t)}t}.
\]
Here \(e(t)\asymp_j Y^2\) throughout and the denominator inside \(f_k\) is comparable to \(t\). Using \(e(z)=\ell\) and the two displays above gives
\[
 \begin{split}
  0\le\frac{m-f_k(z)}{m}
      &\ll_j \frac{n^2}{k^3\ell^2 z}\ll_j \frac{Y^{-3+\eta}}{k^3},\\
  0\le\frac{m-f_\infty(z)}{m}
      &\le\frac{s}{z m^2}\ll_j \frac{Y^{-1+\eta}}{k^2}.
 \end{split}                                                    \tag{1}
\]
In particular \(|m-f_k(z)|\ll_j Y^{-9/4+3\eta/2}\).

Uniformly for \(k\ge1\) and \(k=\infty\), for each fixed \(0\le i\le4\), we have
\[
 (-1)^i f_k^{(i)}(t)\asymp_j Y^2 t^{-1/2-i}.                    \tag{2}
\]
Indeed after factoring out \(\sqrt d\, n^2 t^{-1/2}\) the function is
\[
 (1-t/(dn^2))^{1/2}
 \left(1-\frac{256 n^2}{k^2t(dn^2-t)}\right)^{-1/2}.
\]
The difference of this product from 1 has \(i\)th derivative \(O_j(Y^{-1+\eta}t^{-i})\) for \(0\le i\le4\). This follows by the product and chain rules, since both small arguments have those derivative bounds. Differentiating the leading power gives (2).

## Large \(k\) by integer gaps

If \(k>Y^{0.28}\), (1) gives
\[
                 |m-f_\infty(z)|\ll_j Y^{-0.06+3\eta/2}
                                        \le C_j Y^{-0.05}.
\]
List all integer \(z\) satisfying this last approximation to some integer \(m\), in increasing order. At most \(O_j(Y^{0.98})\) values have no successor or a gap to their successor greater than \(Y^{0.02}\). For any remaining gap \(1\le a\le Y^{0.02}\), the value
\(g_a(z)=f_\infty(z+a)-f_\infty(z)\) is within \(2C_jY^{-0.05}\) of an integer. On the interval where both arguments are admissible, (2) gives
\[
        aY^{-1/2}\ll_j g_a'(t)\ll_j aY^{-1/2+5\eta/2}.
\]
There are \(O_j(1+a Y^{1/2+5\eta/2})\) relevant integers in its range. Each permits \(O_j(1+Y^{0.45}/a)\) integer \(z\)'s by the lower derivative bound and monotonicity. Summation over \(a\le Y^{0.02}\) costs \(O_j(Y^{0.9825})\), sufficient for the claim.

## Small \(k\) by a five-column determinant

Fix \(k\le Y^{0.28}\) with \(k\gg_j Y^{1/4}\). Partition the \(z\)-range into \(O_j(Y^{0.71})\) intervals of length at most \(Y^{0.29}\). On each interval all the integer rows
\[
                         (1,z,z^2,m,zm)
\]
coming from (1) have rank at most four. To see this, divide the columns by \(1,Y,Y^2,M,YM\) respectively. The normalized rows differ from values of the smooth row
\[
              R(t)=(1,t/Y,t^2/Y^2,f_k(t)/M,t f_k(t)/(YM))
\]
by \(O_j(Y^{-3+\eta})\). From (2), its derivatives of order \(i\le4\) are bounded by \(O_j(Y^{-(1-\eta)i})\). Taylor expansion about the interval endpoint through order three writes the rows as sums of four fixed vector directions with coefficients \(O_j(w^i)\), \(i=0,1,2,3\), and error rows of norm \(O_j(w^4)\), where \(w=Y^{0.29-1+\eta}=Y^{-0.705}\). This error includes the integer approximation since \(Y^{-3+\eta}\le w^4\). In a five-row determinant, terms with a repeated fixed direction vanish. The surviving terms cost \(O_j(w^{0+1+2+3+4})\), including terms with multiple error rows. Restoring column scales gives an integer determinant
\[
                       \ll_j Y^{7+\eta} w^{10}=Y^{-0.045}.
\]
It therefore vanishes for large \(Y\).

There is a nonzero integer relation \(A(z)+B(z)m=0\) throughout the interval, with \(\deg A\le2,\deg B\le1\), coefficients bounded by a fixed power of \(Y\). This follows by taking maximal independent rows and columns and using minors, also if the rank drops below four. If \(B=0\) there are at most two \(z\)'s. For \(B=b_1 z+b_0\) nonconstant and \(A(-b_0/b_1)\ne0\), the integer \(B(z)\) divides the fixed nonzero integer \(b_1^2 A(-b_0/b_1)\) by polynomial reduction. The divisor bound gives \(Y^{o(1)}\) choices. In all other cases, except possibly at the single zero of \(B\), the value \(m\) is a polynomial in \(z\) of degree at most two. Four distinct integers on this graph are impossible. Indeed the third divided difference of \(f_k\) has absolute value \(\gg_j Y^{-3/2}\) by (2) and the mean value theorem for divided differences. The polynomial's third divided difference vanishes, and the error in replacing the four function values by \(m\) is \(O_j(Y^{-9/4+3\eta/2})=o(Y^{-3/2})\) since all node separations are at least 1.

The total for small \(k\) is \(O_j(Y^{0.28+0.71+o(1)})\) per \(n\), which is \(O_j(Y^{1-\eta})\). The large \(k\) count and discarded small \(z\)'s respect the same bound. Summing over \(n\) finishes the proof. ∎
