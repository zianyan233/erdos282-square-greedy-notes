# One frequency profile for an entire terminating word

This is a paper obstruction to a proposed proof strategy. It holds with arbitrarily many roots, including the case where their number grows. No unproved arithmetic conjecture is needed for the estimates. I use the definitions of the inequality to be tested from [Absolute spectral height inequalities, pages 7–12 and 17](../../atg-ref/spec-height.pdf#page=7).

## Encoding

Take any ordinary greedy suffix starting at a root \(n_h\ge10\), with incoming remainder \(r\), ending at root \(N\). Write

\[
 t_i=\frac1{r n_i^2}=a_i/b_i,\qquad P_i=[b_i:a_i],\qquad (a_i,b_i)=1.
\]

Thus \(\sum_{i\ge h} t_i=1\). These marks retain the incoming rational, so their prime supports register cancellations. Give each term one or more disjoint intervals of positive frequencies, with arbitrary positive integer orders that can vary by interval. There is no requirement of equal mass, and omitted terms are allowed. For the two-flag test use all terms. For the three-flag test use the terms strictly after \(h\). The three flags then detect divisors of \(a_i,b_i,b_i-a_i\).

Indeed \(r_i < 1/(n_i-1)^2\) before each ordinary choice, whence
\[
 (n_{i+1}/n_i)^2>(n_i-1)^2/(2n_i-1)\ge 81/19>4.
\]
The next choice is again ordinary. Thus all marks satisfy \(0<t_i\le 1\) and successive ratios exceed 4. In the three-flag test \(t_i\le1/4\).

Put \(\alpha=[1:0],\ \beta=[0:1],\ \gamma=[1:1]\). Use primitive rows and an arbitrary common real determinant-one metric \(L\). At the primes choose any one of the allowed flags, with nonnegative weights, only finitely many nonzero. Assume the paper's stability condition, namely that no line has over half the total mass. Use \(m_i=\int_{P=P_i} a(z)\,dz/z^2\), \(m=\sum m_i\), \(B=\int a(z)\,dz/z\), with \(a(z)\) the order profile. Write \(u,v,w\) for the total weights on \(\alpha,\beta,\gamma\), respectively. Define
\[
 H=\sum_i m_i h_L(P_i)+u h_L(\alpha)+v h_L(\beta)+w h_L(\gamma),
 \qquad h_L(x)=\log\|xL\|_2
\]
on primitive rational rows. Write \(G=\sum_pG_p\) for the finite gain, \(C^0=\sum_p C_p^0(a)\) for scalar contact, and \(A=C_P(a)+D_P(a)\) for the archimedean quadratic form of the paper. The proposed application of its Theorem 2.1 would give \(G\le H+A/2\).

**Result.**

1. For flags \(\alpha,\beta\), all intervals and all orders, \(G\le H+C^0/2\).
2. For flags \(\alpha,\beta,\gamma\) and \(B\le1/4\), all intervals and orders,
   \(G\le H+C^0/2 + m\log(4/3)\).
3. On the common frequency range \([1,101/100]\), both tests above satisfy the *full* inequality \(G\le H+A/2\) for elementary reasons. In particular the second test admits arbitrary subdivisions and orders up to 25 on that range. The first test allows arbitrary positive integer orders.

The proof only uses the separation of the marks and the upper bound on them. Thus it remains valid after discarding the sum identity. This rules out an excess from these profiles alone, even on the exceptional varieties that can evade a fixed-dimensional Vojta argument. Wider or higher-order three-flag profiles and other targets remain open.

## Proof

Put \(A_i=\log a_i\), \(B_i=\log b_i\), and in the three-flag case \(C_i=\log(b_i-a_i)\). Then
\[
 C_i\ge A_i+\log3,\qquad 0\le B_i-C_i\le \log(4/3).
\]
Write \(\mathcal A,\mathcal B,\mathcal C\) for their sums weighted by \(m_i\). The single-column estimate (3.7) on page 17 of the paper gives, with \(G'=G-C^0/2\),
\[
 G'\le \mathcal A+(v+w-u)B/2,\quad
 G'\le \mathcal B+(u+w-v)B/2,\quad
 G'\le \mathcal C+(u+v-w)B/2.
\]
Use only the first two when \(w=0\). To see the estimate directly for \(\alpha\), at primes with this flag choose the negatively shifted column of its unimodular basis. Its coefficient has valuation \(v_p(a_i)\log p\) and its shift is \(-zw_p/2\). Elsewhere choose a unit coefficient with shift at most \(zw_p/2\). At layer \(j\) of a slot, multiply the column by the slot parameter to power \(j\) and by one parameter for each previous layer at other slots. This makes it eligible for the pivot minimum. The latter factors charge exactly the scalar contact before subtracting half of it in the gain. Summing and applying the product formula proves the displayed bounds, including at varying orders.

For heights, any pairing of masses on distinct lines yields
\[
 H\ge \sum_{i<j} e_{ij}\log|\det(x_i,x_j)|,
 \qquad e_{ij}=e_{ji}\ge0,\quad \sum_{j\ne i}e_{ij}=\mathrm{mass}(x_i).
\]
This follows from the Euclidean area bound. A pairing exists for any stable list by arranging masses as arcs on a circle and pairing antipodes. Distinct marks have
\[
 |\det(P_i,P_j)|\ge\sqrt{a_i b_i a_j b_j}\ge a_i a_j.
\]
Indeed the quotient by the square root is \(\sqrt{t_i/t_j}-\sqrt{t_j/t_i}\) for \(i<j\), greater than \(2-1/2\). The flag-to-mark log determinants are \(A_i,B_i,C_i\), and flag pairs have determinant of absolute value 1. In particular \(H\ge\mathcal A\).

**Two flags.** If \(u\ge v\), the first single-column estimate finishes the proof. Suppose \(v>u\), and let \(d=v-u\le m\) by stability. If every \(m_i\le(m+d)/2\), first pair all \(u\) units of \(\alpha\) with \(\beta\). The remaining list is stable. Every mark can be credited \((A_i+B_i)/2\) per unit, using the determinant inequality for paired marks and \(B_i\ge A_i\) for a pairing with \(\beta\). Otherwise a unique \(k\) has \(m_k>(m+d)/2\). Set \(e=m_k-(m+d)/2\), which satisfies \(0<e\le u\) by original stability. Pair \(e\) of \(\alpha\) and \(e+d\) of \(\beta\) with mark \(k\). Pair all other marks with \(k\), then the remaining flags with each other. This still credits \((A_i+B_i)/2\) per mark unit in total. Thus \(H\ge (\mathcal A+\mathcal B)/2\), while averaging the first two single-column bounds gives the opposite upper bound on \(G'\).

**Three flags.** Set \(S=v+w-u\). If \(S\le0\), use \(H\ge\mathcal A\). If \(0<S\le m\), one can pair all mass of \(\beta,\gamma\) with the group consisting of \(\alpha\) and the marks. To check this, write \(L_0=u+m\), \(M=v+w\). Remove \(M\) from the first group so its remainder is stable. The minimum removal to bring each mass to at most \((L_0-M)/2\) is at most \(M\). With just one excess this follows by original stability, and with at least two excesses it follows by bounding their original sum by \(L_0\). Distribute any extra removal arbitrarily. At least \(S\) of the mass removed belonged to marks, so
\(H\ge\mathcal A+S\log 3\), sufficient for the first upper bound.

Suppose now \(S>m\). Put \(\delta=u-|v-w|\), \(\theta=\min(\max(\delta,0),S-m)\). Set aside \(\theta\) units of each flag. This is nonnegative and feasible since \(\delta\le u\) and \(\min(\delta,S)\le\min(v,w)\) whenever \(\delta>0\). A unit triple costs at least
\[
 h_L(\alpha)+h_L(\beta)+h_L(\gamma)\ge c=\tfrac12\log(8/(3\sqrt3))>1/8 .
\]
For rows \(x,y\) of \(L\), let \(t=x\cdot y\). The squared product of the three norms is at least \(2(1+t^2)(\sqrt{1+t^2}+t)\), minimized at \(t=-1/\sqrt3\).

The residual \(\beta,\gamma\) masses have total at least the residual \(\alpha\) plus all marks since \(S-\theta\ge m\). Their difference in absolute value is at most that latter mass, by \(\delta-\theta\ge-m\) and original stability. Pair their surplus with each other, then pair the rest with the residual \(\alpha\) and the marks. Thus \(H\ge\mathcal C+c\theta\). If \(\theta=S-m\), the first single-column bound gives \(G'\le \mathcal A+B(m+\theta)/2\le H\). Otherwise use the bound for the heavier of \(\beta,\gamma\). It gives
\[
 G'\le\mathcal C+m\log(4/3)+B\delta/2
       \le H+m\log(4/3).
\]

**Archimedean allowance on the stated short interval.** No prime multiple of one frequency belongs to the range, so \(C^0=0\). Use reciprocal frequency \(s=1/z\) in \([l,h]=[100/101,1]\) and write \(f(s)=a(1/s)\), extended by zero on gaps. The kernels on page 9 yield the elementary lower bound
\[
 A\ge\int_l^h f(s)^2
 \left[\tfrac14\log\frac{s^2(s+l)}{(s-l)(h-s)(s+h)}
          -\tfrac12(\gamma_E+\log(2\pi))\right]ds.
\]
Here \(\gamma_E\) is Euler's constant. Indeed take the most negative sign on every cross term and use \(2f(s)f(t)\le f(s)^2+f(t)^2\). On a constant interval \([a,b]\), its diagonal entropy term \((b-a)H(b/a)\) in the paper equals \(\int_a^b\log(s/(s-a))\,ds\). The difference kernel outside that interval integrates to \(\log((s-l)(h-s)/((s-a)(b-s)))\). The integrals of \(\log(s-a)\) and \(\log(b-s)\) on the interval cancel. The reflection kernel integrates to \(\log((s+h)/(s+l))\), giving the formula. The fraction inside the log exceeds 30000, using \((s-l)(h-s)\le(h-l)^2/4\). Since \(\gamma_E<1\) and \(2\pi<7\), the bracket exceeds \(1\). Finally \(f\) is nonnegative integer-valued, so \(A/2\ge m/2\ge m\log(4/3)\). This proves the last assertion.
