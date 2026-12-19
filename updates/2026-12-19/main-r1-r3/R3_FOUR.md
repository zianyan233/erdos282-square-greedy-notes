# The fourth root from the end under separation

**Conditional paper result.** Under the TV hypothesis and the conclusions of [the separation argument](R3_SEPARATION.md), the fourth root from the end, \(n_{-3}\), is dependent over its rational past \(K_{-3}\). We use the ordinary rounding of the **second** successor to restrict its Laurent polynomial at a scale determined by the first successor. The [exact polynomial checks](experiments/r3_conditional/scaled.py) use SymPy. There is no Lean claim.

## A scale for each pole

Suppose \(x=n_{-3}\) is independent. Write \(y,u,v\) for the following three roots. By [the third-root obstruction](R3_SEPARATION.md) and earlier results on the last two roots, these all lie in a finite extension \(L\) of \(K_{-3}(x)\) inside the diagonal field. Use the same extension for all steps, enlarging it there if needed. Put \(\lambda=r_{-3}^{-1/2}\) with the positive sign, and normalize the archimedean valuation \(\nu\) by \(\nu(\lambda)=-1\). Extend constants algebraically as in the separation argument. In particular \(x=c+g\) with \(g\) small and \(c-\lambda\) of nonnegative valuation. Put \(x,y,u,v\) and the finite expansion of \(y\) on one fixed small curve, retaining the small summand \(f\in E_L\) of [formula (4)](R3_SEPARATION.md#a-finite-expansion-for-a-successor).

At each geometric pole \(Q\) of \(g\), take a parameter \(\xi\) with \(g=\xi^{-m}\), where \(m>0\) is the pole order. Put
\[
 q=\max(1,-\operatorname{ord}_Q(f)/m),\qquad
 \rho=\frac3{2q+1},\qquad s=\rho q=\frac{3-\rho}2 .
\]
Use \(q=1\) when \(f=0\). This is done at **all** poles with their own choices of \(\rho,s\). The ratio \(q\) is unchanged on passing to a finite cover and is invariant under conjugation fixing \(f,g\).

As in [scaling at a pole](R3_SEPARATION.md#scaling-at-a-pole-and-the-terminal-obstruction), use \(t=g/\lambda^\rho\). For a nonzero separated function \(F=\sum_b c_b g^b\) in its local Laurent series, the exponents \(b\) belong to \(\tfrac1m\mathbb Z\) and are bounded above. Define
\[
      \sigma(F)=\min_b(\nu(c_b)-\rho b),\qquad
      b_F=\max\{b:\nu(c_b)=\nu(F)\}.
\]
The value \(\nu(F)\) equals \(\min_b\nu(c_b)\). Indeed express \(F\) in a linearly independent finite list of small functions as in the separation argument. These functions remain linearly independent over the residue field of the large constants, both as functions and as Laurent series, so the initial Laurent series for \(\nu\) is nonzero. In particular the indicated maximum exists, and \(b_{F G}=b_F+b_G\). For \(\sigma(F)=0\) write \(F_*\) for the leading Laurent polynomial at the scaled valuation. Its least exponent is at least \(\nu(F)/\rho\), since a term surviving the scaling has \(\rho b=\nu(c_b)\). We have
\[
                         \sigma(F)\le \nu(F)-\rho b_F .            \tag{1}
\]
When \(\sigma(F)=0\), equality in (1) means the least exponent of \(F_*\) is exactly \(\nu(F)/\rho\).

Set
\[
    X=x/\lambda,\quad Y=y/\lambda^s,\quad U=u/\lambda^s,\quad V=v/\lambda^s,
    \qquad
    P=\lambda^{2s-2}(X^2-1)Y^2-X^2,\quad M=X^2Y^2 .
\]
The terminal identity gives \(P/M=U^{-2}+V^{-2}\). Use \(A=1/\sqrt2\), \(B=3/(4\sqrt2)\). We claim \(\sigma(X)=\sigma(Y)=\sigma(M)=\sigma(P)=0\), with the following reductions for \(R=P_*/M_*\).
\[
 \begin{array}{c|c|c|c}
       &X_*& Y_*&R\\ \hline
 q=1 &1+t&A t^{-1/2}+B t^{1/2}+Ht &1-(1+t)^{-2}-Y_*^{-2}\\
 q>1 &1&A t^{-1/2}+H t^q &2t-Y_*^{-2}
 \end{array}                                                       \tag{2}
\]
Here \(H\ne0\) in the second row. The first row is the original scaled calculation. In the second row \(\lambda^{1-\rho}(X^2-1)\) reduces to \(2t\). The first term of the expansion of \(y\) scales with exponent \(3/2-\rho/2=s\), while the next term has exponent \(1/2+\rho/2<s\). Every Taylor correction in \(\Delta\) and every coefficient error in the cited formula is negligible at the scale of the first term, by the same inequalities used there, since \(\rho>0\) and \(s>\rho/2\). The leading term of \(f\) gives \(H t^q\) by \(\rho q=s\). This proves (2), with a sign of the half powers chosen consistently. Both displayed functions \(R\) are nonzero and have a nonzero finite zero. For the first row see [the computation of (7)](R3_SEPARATION.md#scaling-at-a-pole-and-the-terminal-obstruction). For the second row write \(h=H/A,\ r=q+1/2\). Then
\[
          R=4h\,t^{r+1}\frac{1+ht^r/2}{(1+ht^r)^2}.
\]

## Recovering the second successor

The leading term of \(y\) at the original valuation is \(\lambda^{3/2}(g+d)^{-1/2}/\sqrt2\). Consequently \(\nu(M)=-\rho,\ b_M=-1\). Write \(a=-\nu(U)>0\), since \(-\nu(u)\ge9/4\) by ordinary growth and \(s<3/2\). As \(\nu(V)<\nu(U)\), the identity \(PU^2=M(1+U^2/V^2)\) implies
\[
               \nu(P)=2a-\rho,\qquad b_P+2b_U=b_M=-1 .
\]
Now (1) gives
\[
       \sigma(U)\le -a+\tfrac{\rho}2(1+b_P)
                      \le -a+\tfrac{\rho}2(1+(2a-\rho)/\rho)=0.
\]
If strict then \(R=1/V_*^2\), impossible by the finite zero in (2). Therefore \(\sigma(U)=0\). The same zero forces \(\sigma(V)=0\), since a positive value would give a pole of the inverse square at this valuation. Hence
\[
                         R=1/U_*^2+1/V_*^2 .                     \tag{3}
\]
Both inequalities above are equalities, so the least exponents of \(P_*, U_*\) are \((2a-\rho)/\rho,-a/\rho\), respectively.

Ordinary rounding gives \(\nu(PU^2-M)\ge a+s-\rho\), since \(U\) differs from \(\sqrt{M/P}\) by an element of valuation at least \(s\). Thus
\[
             \operatorname{ord}_{t=0}(P_*U_*^2-M_*)\ge (a+s-\rho)/\rho .
\]
This includes the case of zero reduction. Taking the sign of the formal square root that matches the leading term, we get
\[
                    U_*=R^{-1/2}+O(t^q) .                        \tag{4}
\]
Indeed the other factor \(U_*+R^{-1/2}\) has order \(-a/\rho\), and \(s/\rho=q\).

There is also a **degree bound** \(\deg_t U_*\le q\), including fractional exponents. We give details since controlling terms above the precision in (4) is essential. At every pole of \(g\), \(\sigma(U)=0\) forces the coefficients of \(u\) at powers \(b>q\) to have strictly positive valuation by \(\nu(c_b)\ge\rho b-s\). On the fixed small curve take a finite-dimensional small-constant vector space containing all functions in a separated expression for \(u\). Intersect it with the simultaneous conditions that the pole order at each pole of \(g\) is at most the larger pole order of \(g,f\) there. These are finitely many homogeneous linear equations over the algebraically closed small constants \(k\). In a basis adapted to this kernel, the coefficients of \(u\) on the complementary vectors have positive valuation by a left inverse for the equations there. Take the span of the kernel functions and all their conjugates over the small differential field \(E_L\), enlarging the curve to a common finite cover over \(k\). This finite list still satisfies the pole bound above **every** pole of \(g\), since \(g,f\) are fixed and ramification multiplies the orders equally. Use its monic Wronskian annihilator with respect to \(D=d/dx\), or 1 for the empty list. Its coefficients belong to \(E_L\) by invariance, as in the separation argument. It sends \(u\) into \(I\) with positive valuation, by preservation of \(I\), the positive-valuation complementary coefficients, and the trivial valuation on small functions. Hence it sends \(u\) to zero. The Wronskian criterion puts \(u\) in the solution span over the algebraic closure of the large constants. In particular no higher powers can occur.

## Algebraic contradiction under (3) and (4)

The sign of \(U_*\) has no effect. The Laurent polynomials allow arbitrary fractional powers of \(t\). A rational function equal to an inverse square of such a polynomial has no zero at any nonzero finite argument. At each such argument its order is even, since adjoining roots of the variable is unramified there.

**Case \(q=1,H=0\).** In \(z=\sqrt t\) write
\[
   R=c z^6 D/B_0^2,\quad B_0=(1+z^2)(1+3z^2/4),\quad
   D=1+9z^2/10,\quad c=5/8 .
\]
By (4) and the degree bound,
\[
    U_*=c^{-1/2}z^{-3}(P_0+Jz^5),\qquad
    P_0=1+13z^2/10+213z^4/800,
\]
where \(P_0\) is the truncation of \(B_0/\sqrt D\) through degree four. For \(J\ne0\) the numerator \(D(P_0+Jz^5)^2-B_0^2\) has order five at zero and degree twelve. Some nonzero finite root has odd multiplicity. The denominator of \(R-1/U_*^2\) is a square and cannot change that parity, contradicting (3). If \(J=0\), the numerator has nonzero coefficients at degrees six and ten, hence a nonzero root. None can lie in the denominator since both \(P_0,D\) are coprime to \(B_0\). This is again impossible.

**Case \(q=1,H\ne0\).** Write \(h=\sqrt2 H\), \(z=\sqrt t\), \(w=\sqrt z\), and
\[
 A_0=1+3z^2/4+hz^3,\quad B_0=(1+z^2)A_0,\qquad
 D=\frac{(2+z^2)A_0^2-2(1+z^2)^2}{4hz^3}.
\]
Here \(D\) is a polynomial of degree five with \(D(0)=1\) and \(R=4h z^5D/B_0^2\). Let \(P_0\) be the truncation of \(B_0/\sqrt D\) through \(z^4\). We have
\[
          U_*=(4h)^{-1/2}w^{-5}(P_0(w^2)+Jw^9).
\]
For \(J\ne0\), the numerator \(D(w^2)(P_0(w^2)+Jw^9)^2-B_0(w^2)^2\) has order nine at zero and degree 28. This gives the same parity contradiction as above. For \(J=0\) form
\[
  E(z)=(D P_0^2-B_0^2)/z^5,\qquad
  C(h)=\operatorname{Res}_z(B_0,P_0)\operatorname{Res}_z(B_0,D).
\]
Put \(p_j=[z^j]P_0,\ E_j=[z^j]E\) in the following coefficient tests, and \(s_5=[z^5]\sqrt{E/E_0}\) with constant term 1. The five pairs
\[
       (p_3,p_4),\quad (E_0,E_1),\quad (C,p_4),\quad
                   (C,E_0),\quad (C,s_5)
\]
have coprime numerators as rational functions of \(h\). These exact computations are in [scaled.py](experiments/r3_conditional/scaled.py). In particular \(P_0\) as a polynomial has degree at least three, so \(E\) has degree six or eight. If \(E_0=0\), then \(E_1\ne0\) and the nonzero roots give an odd total multiplicity. Otherwise \(E\) has a nonzero root. To cancel that zero of \(R-1/U_*^2\) requires \(C=0\), because a common root with \(B_0P_0\) must lie on \(B_0\) and on \(P_0D\). Thus \(p_4\ne0\), the degree is eight, and all its roots have even multiplicities by (3). The formal square root of \(E/E_0\) must be a polynomial of degree four. But \(s_5\ne0\) by the last coprimality. This proves the algebraic contradiction.

**Case \(q>1\).** With \(h,r\) from the second row of (2), put \(z^2=ht^r\). The expansion in (4) through powers strictly below \(t^q\) keeps just the constant and the \(t^r\) terms after removing the leading power, since \(q+(r+1)/2=3r/2\). Thus
\[
      U_*=(4h)^{-1/2}t^{-(r+1)/2}
              (1+3z^2/4+Jz^3)
\]
for a constant \(J\). The numerator controlling zeros of \(R-1/U_*^2\) away from zero is
\[
         (1+z^2/2)(1+3z^2/4+Jz^3)^2-(1+z^2)^2 .
\]
For \(J\ne0\) it has degree eight and order three at zero, again contradicting even orders. For \(J=0\) it is \(z^4(10+9z^2)/32\). Its nonzero zeros do not lie on the denominator factors \(1+z^2,1+3z^2/4\). This contradicts (3) in the final case.

Since \(g\) is nonconstant it has a pole. All possibilities there have now been excluded. As in the finite correspondence argument in [the separation note](R3_SEPARATION.md), this also gives a fixed finite collection of triangular correspondences for the **last four** roots over the incoming fraction and the earlier roots of a sufficiently long fixed window, once \(N\ge q_{\rm input}^{A_*}\) and \(N>N_*\) for suitable constants. The number of possible earlier lists remains uncontrolled.

## A restriction at any distance to a last independent step

A related test handles an arbitrary number of successors, without classifying their Laurent polynomials. Continue to assume the separation argument and TV. Suppose \(x=n_j\) is the **last** independent root over its rational past in a moving terminal limit. Then some three roots with \(j\le i<l<m\le0\) satisfy
\[
           \frac{w_m-w_l}{w_l-w_i}\in\mathbb Q_{>0},
     \qquad w_i=\lim \log n_i/\log N .                               \tag{5}
\]
More precisely, at a suitable rescaling a set of at least three roots must supply Laurent polynomials, at least one a nonmonomial, with distinct orders at zero and with the **sum of their inverse squares a Laurent polynomial**. The rationality condition alone allows the usual \(3/2\) growth profile.

Indeed all the remaining roots lie in a finite extension of \(K_j(x)\). By separation use one small curve with variable \(g\) for the finite list, fix a pole of \(g\), and normalize \(\nu(\lambda)=-1\) as before with \(\lambda=r_j^{-1/2}\). Write \(h_i=-\nu(n_i)=w_i/w_j\), and \(b_i=b_{n_i}\) at this pole. For positive \(\rho\) sufficiently close to zero the formal weights \(\nu(c_b)-\rho b\) give just a monomial in \(t\) as the initial part of every root. The size exponent of root \(i\) is then
\[
                          s_i(\rho)=h_i+\rho b_i.
\]
In fact the powers smaller than \(b_i\) cannot tie this leading term, and there are only finitely many powers larger than \(b_i\) in its local Laurent series. Take the first positive \(\rho\) at which a nonmonomial initial part occurs. This exists with \(\rho\le1\) because of \(x=c+g\). The displayed size formulas hold through this first transition. This first slope need not be rational. It is the quotient of a difference of coefficient valuations by a nonzero rational difference of exponents, so a constant \(\pi\) of valuation \(-\rho\) exists in the algebraic closure of the large constants. At that scale put \(g=\pi t\), normalize each root by a constant of valuation \(-s_i(\rho)\) and take its leading Laurent polynomial \(L_i(t)\). Its least exponent is \(b_i\). Such constants exist after algebraic closure, for instance by using a leading coefficient times the required rational power of \(\pi\). Use the same normalization within each group of equal sizes.

Among the groups of equal size at this transition choose the **smallest size having a nonmonomial root** and call its group \(J\). Subtract all terms of strictly smaller size from \(\lambda^{-2}\), regardless of their chronological position. The remaining sum is nonzero. After clearing the squared denominators on the subtraction side, its numerator is separated and its denominator has monomial initial part. Thus its initial part is Laurent polynomial. On the sum side, the leading inverse squares from \(J\) cannot cancel identically, since their orders at zero are distinct by the distinct \(h_i\). The larger sizes have zero reduction after normalization. We have therefore shown
\[
                      \sum_{i\in J} L_i(t)^{-2}
                         \ \text{is a Laurent polynomial}.
\]
One nonmonomial cannot supply this. For two, in the Laurent polynomial ring over algebraically closed constants with a common fractional power of \(t\) as variable, write \(L_1=G A,L_2=G B\) with \(A,B\) coprime. Then \(G^2A^2B^2\) divides \(A^2+B^2\). Both \(A,B\) must be units. Since their orders are distinct, the binomial \(A^2+B^2\) has only simple zeros on the multiplicative group, forcing \(G\) to be a unit too. This contradicts nonmonomiality. Thus \(|J|\ge3\), and subtracting the equal-size equations for any three indices there proves (5) since every \(b_i\) is rational. Ties need not be chronological intervals in this argument.

## A limit of the general three-term test

The Laurent-polynomial conclusion by itself is compatible with strict separation of the original degrees. For example take
\[
    L_0=(1+t^2)/\sqrt3,\qquad
    L_1=t^{-1}(1+t^2)/2,\qquad L_2=t^{-4}(1+t^2).
\]
With \(b_i=0,-1,-4\) respectively and original weights \(1,3/2,3\), the equal-size equations \(h_i+\rho b_i=1\) hold at \(\rho=1/2\). Both consecutive ratios are at least \(3/2\). Nevertheless
\[
                    \sum_{i=0}^2 L_i^{-2}
             =\frac{3+4t^2+t^8}{(1+t^2)^2}=3-2t^2+t^4.
\]
Thus an argument from distinct orders and the growth inequalities alone cannot exclude even a triple. The example does not satisfy all conditions of the terminal problem. In particular it does not impose the incoming residual or the rounding expansions at the two valuations. Those extra requirements are what the four-root argument exploits.
