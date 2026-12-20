# Simultaneous divisibility and returns to reciprocal squares

These are paper arguments. The exact checks in [check.py](check.py) give [this log](check.log). No part claims a solution for unbounded return lengths.

## 1. Exact integral equation for the two divisibilities

Take any incoming strict state \(r=A/M^2\), with both integers positive. Write \(n\) for the current strict root and \(k\) for the next strict root minus one. Then
\[
 \frac1{(k+1)^2}<\frac A{M^2}-\frac1{n^2}\le\frac1{k^2}.
\]
Set \(g=\gcd(n,k)\), \(h=\gcd(n,M)\), \(n=g b,\ k=g c\). The tests \(k\mid Mn,\ n\mid h g\) together are equivalent to \(bc\mid M\), by coprimality. Set
\[
  M=t b c d,\qquad g=t q,\qquad t=\gcd(g,M/(bc)),\qquad (q,d)=1.
\]
Then \(h=t b\gcd(q,c)\). The exact polynomial equation with its gap \(R\) is
\[
  A q^2+R=d^2(b^2+c^2),\qquad
  A n^2-M^2=t^2 b^2(b^2d^2-R),\qquad
  0\le R< b^2d^2\frac{2k+1}{(k+1)^2}<\frac{2b^2d^2}k.
\]
Indeed the new remainder times \(k^2\) is \(1-R/(b^2d^2)\). Thus \(k\ge 2b^2d^2\) forces a genuine hit. At a hit \(R=0\), hence \(q^2\mid b^2+c^2\), \((q,bc)=1\), and \(h=t b\). Every prime dividing \(q\) is \(1\bmod4\), by the primitive sum of two squares and reduction modulo 4. Also \(d^2\mid A\), so \(d=1\) when \(M\) is the minimal denominator root. There is no requirement \((q,t)=1\).

## 2. An extra Pell equation at a three-term return

Switch to the notation in [the height note](../comparator/RESULTS.md). Suppose \(k\ge4\) and
\[
 \frac1{k^2}=\frac1{(k+1)^2}+\frac1{a^2}+\frac1{N^2},\qquad
 S=2k+1,\qquad M=k(k+1),\qquad a=1+\lfloor M/\sqrt S\rfloor .
\]
Then \(S/M^2\) is in lowest terms. Write \(u=a/\gcd(a,N)\) and \(v=N/\gcd(a,N)\). Section 1 gives
\[
 M=t u v,\quad a=t u z,\quad N=t v z,\quad u^2+v^2=S z^2,
 \qquad (u,v)=(u,z)=(v,z)=1.
\]
Here \(z\) denotes the quantity called \(q\) in Section 1. Since \(S^2\equiv1\bmod v\), multiplication of the norm identity by \(S\) shows \(v\mid z^2-Su^2\). Put
\[
 p=\frac{z^2-Su^2}{v},\quad V=2tu,\quad U=S-pV,\quad W=p^2+4u^2 .
\]
The equality \(v=4tu^3+S p\) follows by multiplying the formula for \(p\) by \(S\), using \(S^2-1=4tuv\), then dividing by \(v\). Direct substitution yields
\[
 U^2-WV^2=1,\qquad z^2=(p^2+u^2)U+p(p^2+3u^2)V.
\]
There is a second norm identity,
\[
 \boxed{\ T^2+4u^6=W z^4,\qquad
   T=p z^2+2u^2 v=\frac{z^4-u^4}{v}+u^2v.\ } \tag{1}
\]
It also follows immediately by squaring \(p z^2+2u^2v\), using \(pv=z^2-Su^2\) and \(v^2+u^2=S z^2\). We have \((p,u)=(T,u)=1\). The exceptional case \(p=0\) is impossible because then \(v=4tu^3\) and \(S^2-1=16t^2u^4\).

## 3. All three-term returns with \(a\mid N\)

**Unconditional theorem.** Among \(k\ge4\) the complete list in this branch is
\[
                (k,a,N)=(8,18,72),\ (14,39,2730),\ (18,57,342).
\]
The proof uses classical results for a single quartic, and needs no conjectural height inequality.

Here \(u=1\), so (1) reads \(T^2+4=(p^2+4)z^4\). If \(p\) is even, \(T\) is even and
\[
 (T/2)^2+1=\big((p/2)^2+1\big)z^4.
\]
For \(|p|\ge4\), the solution \((|p|/2,1)\) is unique by [Chen and Voutier, Theorem D](https://arxiv.org/pdf/1401.5450#page=3). For \(|p|=2\) the only additional possibility is \((|T|/2,z)=(239,13)\) by [Ljunggren's result recalled on page 2](https://arxiv.org/pdf/1401.5450#page=2).

For odd \(p\) put \(P=|p|\), \(D=P^2+4\) and \(\eta=(P+\sqrt D)/2\). The positive number \((|T|+z^2\sqrt D)/2\) is a unit of norm \(-1\) in \(\mathbb Z[\eta]\), by parity. It exceeds one. Every positive unit above one in this order is a positive power of \(\eta\). In fact for such a unit \(e\), \(e-e'=(e-\operatorname{Nm}(e)/e)=j\sqrt D\) with \(j\) a positive integer. Hence \(e+1/e\ge\sqrt D=\eta+1/\eta\), forcing \(e\ge\eta\). Dividing repeatedly by \(\eta\) proves the assertion. We obtain \(z^2=F_n\) for an odd positive \(n\), where \(F_0=0,F_1=1,F_{j+2}=P F_{j+1}+F_j\).

Only \(n=1\) is possible. Otherwise write \(n=2^r w\pm1\), \(r\ge2\), \(w\) odd positive, using whichever of \(n-1,n+1\) is divisible by 4. For \(B=\left(\begin{smallmatrix}P&1\\1&0\end{smallmatrix}\right)\) put \(L=\operatorname{tr}(B^{2^{r-1}})\). The trace starts at \(P^2+2\equiv3\bmod4\) for the exponent 2, and doubling the exponent replaces the trace by its square minus 2. Thus \(L\equiv3\bmod4\), and \(B^{2^r}\equiv-I\bmod L\) by Cayley–Hamilton. The upper right entry of \(B^n\) is therefore \(-1\bmod L\), since \(B\) and \(B^{-1}\) both have upper right entry 1. This contradicts \(F_n=z^2\) by a prime \(3\bmod4\) dividing \(L\).

When \(z=1\), the formulas give \(v\) even, \(k=v^2/2,\ a=t=v(v^2+2)/4\). Strict rounding requires \(S(a-1)^2\le M^2=a^2v^2\), which implies \(a<2S\). This fails for \(v\ge8\) since \(v^2(v-8)+2v-8>0\). So \(v=4,6\) remain. When \(z=13\), the equality \(2v=T-p z^2\) gives \(v=70\) or 408. The latter gives \(k=492\) and \(408\nmid492\cdot493\). The former gives \(k=14\). Direct substitution verifies all three rows.

## 4. A conditional lower bound for the missing part of the last root

Assume just the ordinary [effective abc comparator](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/EffectiveABC.lean#L59-L69) for this section. As \(S\to\infty\) along three-term returns,
\[
                        \boxed{\ u\ge S^{1/30-o(1)}.\ } \tag{2}
\]
In particular a fixed finite choice of \(u\) cannot recur infinitely many times. This does not bound the time between general returns.

Use the elementary estimate \(z\gg S^{3/10}\) proved in [Section 2 of the height note](../comparator/RESULTS.md), independently of any height hypothesis. All quantities have size at most fixed powers of \(S\), since \(u v\mid M\). The gcd of the three terms in (1) is at most 4 by \((T,u)=1\). Also \(T\ne0\) eventually, by the positive expression in (1) and \(u/z\ll S^{-1/4}\). Therefore
\[
 W z^4\le |T|u W z\, S^{o(1)},\qquad z\le u\sqrt W\,S^{o(1)}.
\]
Here the first inequality comes from bounding the radical by the product of the indicated factors times 2, and the second uses \(|T|\le\sqrt W z^2\). Since \(v\asymp z\sqrt S\),
\[
 \sqrt W\le |p|+2u \ll \frac{z}{\sqrt S}+\frac{u^2\sqrt S}{z}.
\]
At least one of \(u\ge S^{1/2-o(1)}\) or \(z^2\le u^3\sqrt S\,S^{o(1)}\) follows. In the second case the bound for \(z\) gives (2).

## 5. Laurent and characteristic-3 checks

A geometric proof has to use the arithmetic of the specializations. For instance, choose \(x=(w-w^{-1})/2\), \(z=(w+w^{-1})/2\), and set
\[
 k=\tfrac12x^2(x^2+3),\quad v=x(x^2+2),\quad
 t=x(x^2+1)(x^2+3)/4,\quad a=t z,\quad N=a v .
\]
These are Laurent polynomials, and \(M=tv,\ Sz^2=1+v^2\) hold identically. As \(w\to+\infty\), \(a/v^2\to1/4\), so the strict inequalities \(1/a^2<S/M^2<1/(a-1)^2\) hold eventually. But for rational \(x\), integrality of \(k\) forces integral \(x\) by clearing denominators. Then \(z^2=x^2+1\) prevents integral positive \(z\) for \(x>0\). This family does not give integral returns.

In characteristic 3 assume polynomial \(k,a,N\) satisfy the return identity with \(\deg k=d>0,\ \deg a=3d/2,\ \deg N\ge9d/4\). Differentiation gives
\[
      k'/[k(k+1)]^3=a'/a^3+N'/N^3 .
\]
At infinity the left side vanishes to order at least \(5d+1\) and the last term to order at least \(9d/2+1\). Thus \(a'=0\). A full Frobenius descent would require more. The exact example over \(\mathbb F_3\)
\[
 k=2w^6+w^4,\quad a=(w^3+w)^3,\quad
 N=w^{16}+w^{12}+2w^{10}+w^6+w^4
\]
has \(k'\ne0\), and [the short search](mod3.py) found it. It blocks a direct reduction argument even when all degrees survive. The integer and polynomial identities above are checked by the finite replay. A [second search](search3.py) and its [output](search3.log) include the case \(1/4\le\lambda<1/2\). It found examples in characteristic 3 with \(\deg k=10\), \(\deg a=15\), \(\deg N=24\). The search substitutes \(a=P^3,\ S=P^2+Q\), so \(S a^2-M^2=-S Q^3-S^2-1\) in this characteristic.

## 6. A cubic-unit obstruction for polynomial returns

Suppose \(k,a,N\) are real polynomials satisfying the three-term identity with \(\deg k=d>0\), \(\deg a=3d/2\), \(\deg N\ge 9d/4\). All the identities in Section 2 continue to hold, with gcd and divisibility taken in the polynomial ring. Indeed \(u,v\) can be formed by dividing \(a,N\) by a polynomial gcd, then \(t=M/(uv)\) divides this gcd by the same argument as over the integers. The case \(p=0\) would give \((S-4tu^2)(S+4tu^2)=1\), impossible.

Define
\[
  x=\deg u/d,\quad \lambda=(\deg z-\deg u)/d,\quad
  s=x+\lambda,\quad \nu=\deg W/(2d).
\]
Then \(\deg v/d=s+1/2,\ \lambda\ge 1/4,\ \deg t/d=3/2-2x-\lambda\ge0\) by \(u^2+v^2=S z^2\) and \(N/a=v/u\). The formula for \(p\) and reality of the polynomials imply \(\nu=x+|\lambda-1/2|\), including in case of leading cancellation at \(\lambda=1/2\). By (1), \(\deg T/d=\nu+2s\). Applying polynomial abc to (1) gives
\[
         2\deg T\le \deg T+\deg u+\deg W+\deg z-1,
          \qquad s<x+\nu.
\]
For completeness, if coprime polynomials \(A+B=C\) are nonconstant as a triple, their nonzero Wronskian \(A'B-AB'\) is divisible by \(ABC/\operatorname{rad}(ABC)\). Comparing degrees, permuting the terms if necessary, gives the bound. If \(\lambda\ge1/2\), the bound forces \(x>1/2\), contradicting \(\deg t\ge0\). Hence
\[
       1/4\le\lambda<1/2,\qquad
       x>2\lambda-1/2\ge0,\qquad
       \deg p/d=\nu=x+1/2-\lambda,\qquad
       \deg U/d=2-2\lambda.
\]
In particular \(u\) is nonconstant and \(W\) is nonsquare, since a factorization of the Pell identity over polynomials would make \(U\) constant.

**Obstruction.** In this setting the polynomial Pell unit \(Y=U+V\sqrt W\) cannot be a cube of a polynomial norm-one unit, even over the complex numbers.

Suppose instead \(Y=(R+H\sqrt W)^3\) with \(R^2-WH^2=1\). Put
\[
 B=pR+WH,\quad C=R+pH,\qquad L=2uH.
\]
The identity
\[
 T+z^2\sqrt W=\tfrac14(p+\sqrt W)^3 Y=\tfrac14(B+C\sqrt W)^3
\]
gives \(B^2-W C^2=-4u^2\) and \(z^2=C(B^2+u^2)\). As \((u,z)=1\), the latter factors are coprime, so \(B^2+u^2\) is a polynomial square over \(\mathbb C\). Also \(2BH=C^2-1+4u^2 H^2\) by the norm-one identity. Consequently
\[
       J^2=(L^2+C^2-1)^2+L^2,\qquad J=2H\sqrt{B^2+u^2}.
\]
We have \(\deg R=\deg U/3\) by \(U=4R^3-3R\), and \(\deg H=\deg R-\nu d\). The norm identity for \(B,C\) gives \(\deg B=\nu d+\deg C>\deg u\). Comparing degrees in the expression for \(z^2\) now yields
\[
     \deg L/d=(1/2+\lambda)/3,\qquad \deg C/d=(4\lambda-1)/3.
\]
Thus \(\deg L>\deg C\), and
\[
             J^2-(L^2+C^2-1/2)^2=3/4-C^2
\]
has right hand side of degree strictly less than \(2\deg L\). The difference of squares must vanish, since at least one of its two factors has degree at least \(2\deg L\). This forces \(C^2=3/4\). But modulo \(u\) we can substitute \(\sqrt W=p\), obtaining \(C^3\equiv U+pV\equiv U\), and \(U^2\equiv1\) because \(u\mid V\). The nonconstant polynomial \(u\) cannot divide the nonzero constant \((3/4)^3-1\).

This obstruction does not assume that every Pell unit is a cube. The distinction matters in applying reduction modulo 3.

## 7. An obstruction to reduction at 3

The following result has an elementary proof. It applies to a polynomial family from Section 6 with rational coefficients. Suppose its data \(u,p,z,U,V\) lie in \(\mathbb Z_3[X]\) with degrees unchanged on reduction. Suppose \((\bar u,\bar z)=1\). Then \(\bar W\) must have a root of multiplicity at least 3. More precisely, \(\bar W\nmid\bar V\). This leaves bad reduction open, including possible loss of degrees. In particular integrality of individual specializations alone does not suffice for this argument.

Write \(y^2=W\). First work over \(\mathbb F_3\), suppressing bars. Differentiating the Pell identity shows \(P=U'/V\) is polynomial since \((U,V)=1\). In the quadratic function field
\[
    Y'=Y P/y,\qquad
    (T+z^2 y)'=(T+z^2 y)P/y
\]
by the cubed factor in Section 6 and characteristic 3. Here \(W\) cannot be square even over \(\overline{\mathbb F}_3\), since \(U\) is nonconstant. Comparing coefficients gives
\[
     W(z^2)'+W'z^2/2=T P.
\]
Thus \(z\mid P\), by (1) and \((u,z)=1\). But \(\deg P\le\nu d-1<\deg z\). Hence \(P=0\) and \(U=R^3\) in characteristic 3. As \(WV^2=(R^2-1)^3\), the multiplicities of every irreducible in \(W\) and \(V\) are congruent modulo 3. If \(W\mid V\), in particular whenever all its multiplicities are at most 2, then \(V=WH^3\) for a polynomial \(H\). Thus \(Y=(R+Hy)^3\) as a polynomial unit in characteristic 3.

We now show why such a cube would lift. Work over \(\mathbb Z_3\) again, in the ring \(A=\mathbb Z_3[X,y]/(y^2-W)\). At infinity use the two formal Laurent expansions in \(q=X^{-1}\) obtained by
\[
 y=\pm p\sqrt{1+4u^2/p^2}.
\]
These have coefficients in \(\mathbb Z_3\) since \(\deg u<\deg p\), the leading coefficient of \(p\) is a unit and 2 is invertible. Write \(n=\deg U\). The orders of \(Y\) on these branches are \(-n,n\) and its leading coefficients are units, by the norm-one equation and preservation of degrees. The same holds on reduction, whence \(n=3m\). Lift the reduced polynomial cube root arbitrarily to \(F=R_0+H_0 y\) preserving the bounds \(\deg R_0\le m\), \(\deg H_0\le m-\deg p\), which follow from the two orders \(-m,m\) of the reduced root.

Consider \(f=F^3/Y\in A\). Its reduction is 1. Modulo 9 it has no poles on either branch. Indeed at the pole of \(Y\) this follows from the degree bounds, and on the other branch \(F=q^m h+3j\) with integral Taylor series \(h\) and integral Laurent series \(j\), so \(F^3\equiv q^{3m}h^3\pmod9\). A polynomial in \(A/9A\) with no pole on either branch is constant, by adding and subtracting the two expansions and using that the leading coefficient of \(y\) is a unit. Consequently \(f\equiv c\pmod9\) for a constant unit \(c\in\mathbb Z_3\).

We construct \(E_e\in A\) with \(E_1=1\), \(E_{e+1}\equiv E_e\pmod{3^e}\), \((f/c)E_e^3=1+3^{e+1}d_e\). Set \(E_{e+1}=E_e(1-3^e d_e)\). Expansion gives the required congruence at the next stage. Write \(F_e=FE_e\). On each branch with order \(3j\) of \(Y\), where \(j=\pm m\), the series \(F_e/q^j\) has no negative powers modulo \(3^e\). To prove this by induction, the base case follows by reduction. Write \(F_{e+1}/q^j=h+3^e l\) with integral Taylor series \(h\), unit constant term, and integral Laurent series \(l\). Cubing modulo \(3^{e+2}\) gives \(h^3+3^{e+1}h^2 l\), which is congruent to \(cY/q^{3j}\) and so has no negative powers. Hence \(l\) has no negative powers modulo 3, as required.

The two branches together give the same fixed degree bounds \(m,m-\deg p\) on the two polynomial coefficients of \(F_e\) modulo \(3^e\). Taking coefficientwise limits thus gives an actual polynomial \(F_\infty\in A\) with \(F_\infty^3=cY\). Over an algebraic closure of \(\mathbb Q_3\) one may divide out a cube root of \(c\) and adjust by a cube root of unity to get a norm-one cube root of \(Y\). The algebraic argument of Section 6, using the already established degree bounds, applies verbatim over this field and gives the contradiction.

## 8. Complete exclusion of linear \(u\) in polynomial families

**Theorem.** The real polynomial families considered in Section 6 would satisfy \(\deg u\ge2\).

We already know \(\deg u>0\). Suppose \(\deg u=1\). As \(d\) is even, the integer \(2\lambda d-d/2\) belongs to \([0,1)\) by Section 6. Thus \(\lambda=1/4,\ d=4j\) for a positive integer \(j\), and
\[
     \deg p=\deg z=j+1,\quad \deg v=3j+1,\quad \deg T=3j+3.
\]
No real zero of \(z\) is possible by \(S z^2=u^2+v^2\) and coprimality, so \(j\) is odd. Scale \(u,v,z\) simultaneously by a nonzero real constant, adjusting \(t\) inversely by its square, and take \(X=u\) as the affine coordinate. We may thus assume \(z(0)=1\). At \(0\), \(S^2=1\), so \(S=1\) and \(v(0)^2=1\). Changing signs of \(v,t\) together if necessary leaves the system valid and gives \(v(0)=p(0)=T(0)=1\).

Put \(P=U'/V\), a polynomial by the differentiated Pell relation, and
\[
     G=XP+3(Xp'-p).
\]
With \(y^2=W\), logarithmic differentiation of \((T+z^2y)/X^3=(p+y)^3Y/(4X^3)\) gives \(G/(X y)\). Indeed \(Y'/Y=P/y\) and \(((p+y)/X)'/((p+y)/X)=(Xp'-p)/(Xy)\). Comparing coefficients after multiplication gives
\[
 XT'-3T=z^2 G,\qquad
 XW(z^2)'+XW'z^2/2-3Wz^2=T G.
\]
Thus \(z\mid G\) by \((z,T)=1\). Since \(\deg P\le\deg p-1\), we have \(\deg G\le\deg z\), and \(G(0)=-3\). Consequently
\[
                           3T-X T'=3z^3. \tag{3}
\]

Define \(Q_0=S, Q_1=v, Q_{n+2}=pQ_{n+1}+X^2 Q_n\). Then \(Q_2=z^2\), and induction shows
\[
 Q_{n+1}^2-Q_n Q_{n+2}=(-X^2)^{n+1}.
\]
All \(Q_n(0)=1\). Write \(v_1=Q_3,e=Q_4,f=Q_5\). From
\[
       vv_1=z^4-X^4,\quad z^2e=v_1^2+X^6,\quad v_1 f=e^2-X^8
\]
we obtain \(\deg v_1=j+3\), \(\deg e=4\), hence \(j\le5\). If \(j=5\), then \(f=1\) and \(e\mid 1+X^{10}\) by the next identity. All roots of \(e\) then have complex modulus one, so its leading coefficient has absolute value one since its constant term is one. This gives \(\deg(e^2-X^8)<8=\deg v_1\), impossible.

It remains to exclude \(j=1,3\). From (1) we have
\[
    (T-pz^2)(T+pz^2)=4X^2(z^4-X^4),\qquad T-pz^2=2X^2v .
\]
The first factor has degree \(3j+3\), so the second has degree \(j+3\). If \(A>0\) is the leading coefficient of \(z\), then (3) gives leading coefficient \(-A^3/j\) of \(T\), hence \(A/j\) of \(p\). Also \(p'(0)=5z'(0)/2\) by (3) and \(T\equiv pz^2\bmod X^2\).

For \(j=1\) write \(z=AX^2+BX+1\). The cubic coefficient in (3) forces \(B^3+6AB=0\), hence \(B=0\). Then \(p=1+AX^2\) and
\[
 T=1+9AX^2+E X^3-9A^2 X^4-A^3 X^6
\]
for some constant \(E\). Equation (1) at degrees 2 and 3 forces \(A=1/3,E=0\), contradicting the coefficient at degree 6.

For \(j=3\), write \(z=AX^4+BX^3+CX^2+DX+1\). Now \(\deg(T+pz^2)=6\), so \(p\) is the quotient of \(-T\) by \(z^2\), and the remainder even has zero coefficient at degree 7. Using \([X^i]T=3[X^i]z^3/(3-i)\) for \(i>3\), the constant and linear coefficients \(1,5D/2\) of the quotient and this extra zero respectively give
\[
\begin{aligned}
 0&=56A^3+147A^2 B D+96 A^2 C^2-69 A B^2 C+10B^4,\\
 0&=56A^2D-6ABC+B^3,\\
 0&=546 A^3B+780 A^3 CD-228 A^2 B^2 D-219 A^2 B C^2+116 A B^3 C-15B^5.
\end{aligned}
\]
Eliminate \(D\) via the middle equation. Multiplying the resulting first equation by 8 and eliminating the \(A^3 B\) term in the last one gives
\[
\begin{aligned}
 0&=448A^3+768 A^2 C^2-426 A B^2 C+59 B^4,\\
 0&=B(48000 A^2 C^2-26738 A B^2 C+3711B^4).
\end{aligned}
\]
The first equation forces \(B\ne0\) and \(768r^2-426r+59<0\) for \(r=AC/B^2\). This requires \(4/15<r<29/100\) since the quadratic is positive at both endpoints and has its minimum inside. But the second quadratic \(48000r^2-26738r+3711\) is negative at both endpoints and hence throughout this interval. This proves the theorem. The coefficient computations are replayable in [linear3.py](linear3.py), with [exact output](linear3.log).
