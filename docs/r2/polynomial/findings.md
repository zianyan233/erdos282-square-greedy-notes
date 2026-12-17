# Closing the two-output polynomial block of degrees \(2,4,3\)

**Theorem.** There are no \(N,U,G\in\mathbb Q[t]\) of degrees \(2,4,3\), respectively, and \(F\in\mathbb Q(t)\) such that
\[
               F-F\circ G=N^{-2}+U^{-2}. \tag{1}
\]
No monotonicity, integrality on an orbit or assumption of greediness is needed for the identity obstruction. In particular, the [Round 1 auxiliary-polynomial argument](../../inverse/findings.md) now proves transcendence with finite irrationality exponent for these blocks whenever a rational parameter orbit emits positive integral roots tending to infinity at the stipulated greedy growth rate. This excludes the corresponding inverse construction. The result says nothing about an arbitrary greedy orbit being polynomially parametrized.

The proof below is a paper proof with a short exact elimination in one branch. [checks.py](checks.py) regenerates that calculation from the equations, using rational polynomial arithmetic in SymPy. The [saved output](checks.out) is for comparison.

## The cancellation polynomial

First \(F\) cannot have a pole at infinity, since on composition its order would triple. Subtract its value there. Its new vanishing order is four, since \(F\circ G\) vanishes to three times the order of \(F\) while the right side of (1) has order four. Write \(F=R/P\) in lowest terms, \(f=\deg P\). Hence \(\deg R=f-4\) and
\[
 S=N^2R-P,\qquad \deg S=f-4.
\]
Indeed \((F-N^{-2})=S/(N^2P)\) has order eight. Clearing the identity for \(F\circ G\), coprimality of \(R(G),P(G)\) gives a polynomial \(V\ne0\) with
\[
 V P(G)=N^2 P U^2,\qquad
 V R(G)=S U^2-N^2 P,\qquad \deg V=12-2f. \tag{2}
\]
Thus \(4\le f\le6\). At a finite point let \(a,b,c\) be the multiplicities as a zero of \(P,N^2,U^2\), allowing zero. Then
\[
 \operatorname{ord} V = a+b+c-\text{pole order of }F\circ G
                         \ \ge\ a+b+c-\max(a,b,c),
\]
taking pole order zero at regular points. A point with exactly one positive multiplicity gives no cancellation. In particular, a simple root of \(V\) must be a simple root of \(P\), since \(b,c\) are even.

Let \(O\) be the finite set of odd-multiplicity zeros of \(P\) over \(\mathbb C\), and \(J_0\) the corresponding set for \(V\). By (2), the preimages of \(O\) having odd local degree under \(G\) are exactly \(O\triangle J_0\). For an individual local degree \(e\), its contribution \(e-1\) to ramification satisfies \(2(e-1)\ge e-\mathbf1_{e\ {\rm odd}}\). Summing over preimages, the total finite ramification is at most two since \(G'\) is quadratic. Thus
\[
                 3|O|-|O\triangle J_0|\le 4. \tag{3}
\]

## Degree five

Here \(\deg V=2\) and \(J_0\subseteq O\) by the simple-root property. Inequality (3) becomes \(2|O|+|J_0|\le4\). The odd number \(|O|\) must be one, and \(J_0\) is empty. Hence \(V\) has one double root. The unique odd pole \(\alpha\) is rational by conjugacy. Its only odd-degree preimage is itself, so it is fixed and its local degree is 1 or 3.

At a real point the right side of (1) is strictly positive or has a pole of even order with positive leading coefficient. Let \(m\) be the odd pole order at \(\alpha\). Local degree three would make \(F-F\circ G\) have odd pole order \(3m\). In local degree one the leading terms have to cancel, so \(G'(\alpha)^m=1\) and \(G'(\alpha)=1\). The remaining preimage of \(\alpha\) is double. Consequently
\[
 G(t)=\alpha+(t-\alpha)(1+\kappa(t-\alpha))^2,\qquad \kappa\in\mathbb Q^\times .
\]
A rational affine change of coordinates gives \(G(t)=t(t+1)^2\) and \(\alpha=0\).

The other fixed point \(y=-2\) has multiplier 5. It must be a pole of \(F\), since otherwise the left side of (1) vanishes. If its order is \(m_y\), the pole order of the left side is exactly \(m_y\) because \(5^{m_y}\ne1\). Thus at least one of \(N^{-2},U^{-2}\) has order \(m_y\) there. Formula (2) now gives \(\operatorname{ord}_yV\ge m_y\). Since \(m_y\) is positive and even, \(m_y=2\) and \(V\) is proportional to \((t+2)^2\).

At zero neither output vanishes, as there is no cancellation available there. For \(F(t)\sim C t^{-m}\) and \(G(t)=t+2t^2+t^3\), the leading term of \(F(t)-F(G(t))\) is \(2mC t^{1-m}\). Regularity forces \(m=1\). One other double pole \(\beta\) remains, necessarily real. It maps to a pole by (2). It cannot be fixed and \(G+2=(t+2)(t^2+1)\) has no other real root. Thus \(\beta\) maps to zero, giving \(\beta=-1\). We conclude, up to nonzero rational scalars,
\[
 P=t(t+1)^2(t+2)^2,\qquad NU=(t+2)(t^2+1)(G+1)
\]
by (2). The cubic \(G+1=t^3+2t^2+t+1\) has no rational root, so the degree-two factor \(N\) must be proportional to \(t^2+1\). The remainder of the displayed monic \(P\) upon division by \((t^2+1)^2\) is \(11t^3+3t-6\), contradicting \(\deg S=1\). This completes degree five.

## Degree six with odd poles

Here \(V\) is constant. The three original pole sets are disjoint and \(O\) has cardinality zero or two by (3). Suppose first \(|O|=2\). Normalize these two points to \(1,-1\) over \(\mathbb C\) by affine conjugacy. The odd local-degree preimage rule gives
\[
                      G^2-1=(t^2-1)D^2
\]
for a quadratic \(D\) over \(\mathbb C\). Differentiation gives \(D\mid GG'\), hence \(D\mid G'\) since \((D,G)=1\). By leading coefficients \(G'^2=9D^2\). At either of \(\pm1\), a zero of \(D\) of order \(r>0\) would imply \(G'\) has order \(2r\), contradicting \(G'^2=9D^2\). At those points differentiation thus yields \(|G'|=9\). Elsewhere
\[
             G'(t)^2=9\,\frac{G(t)^2-1}{t^2-1}.
\]
Any periodic cycle outside \(\{\pm1\}\) has multiplier of modulus \(3^{\text{period}}\), by telescoping. A cycle meeting that set stays in it and has multiplier of modulus \(9^{\text{period}}\).

On the other hand, the nonempty finite pole set of \(F\) is forward invariant by (2), and contains a cycle. The right side of (1) is regular at every member of that cycle by disjointness. Iterating through a full period \(r\) shows \(F-F\circ G^{\circ r}\) is regular at a cycle member. Equality of the leading principal parts forces its multiplier raised to the pole order to equal one. This contradiction excludes all odd poles at \(f=6\). The same cycle argument works for two-output cubic telescopes of any output degrees at the maximal pole degree with exactly two odd poles.

## Degree six with square denominator

We now work over \(\mathbb C\). Normalize \(P=Q^2\) for a monic cubic \(Q\), and \(N=t^2+h\) by translation and common scaling of the outputs. The latter scaling by \(k\ne0\) scales \(F\) by \(k^{-2}\). Divide \(Q\) by \(N\), writing the remainder \(u t+v\) and quotient \(t+B\). Since \(N^2R-Q^2\) has degree two, comparison of degrees four and three gives \(R=(t+B)^2+2u\) and \(v=-Bu\). Disjointness requires \(u\ne0\). Under \(t_{\rm old}=\rho t\), divide \(N,U\) by \(\rho^2\), replace \(G\) by \(G(\rho t)/\rho\), and multiply \(F(\rho t)\) by \(\rho^4\). The new \(Q\) is \(Q(\rho t)/\rho^3\) and the new remainder coefficient is \(u/\rho^2\). Taking \(\rho^2=u\) gives
\[
\begin{split}
 Q&=N(t+B)+(t-B),\qquad R=(t+B)^2+2,\\
 d&=2(h+B^2)-1,\qquad h=(d+1)/2-B^2,\\
 T&=N^2R-Q^2=(d+1)N-(t-B)^2.
\end{split}
\]
The number \(d\ne0\) is the leading coefficient of \(T\). Comparing the first terms of \(F-N^{-2}=U^{-2}+F\circ G\) gives \(U^{-2}=d/Z^2\) for monic quartic \(Z\) proportional to \(U\). Write \(g\) for the leading coefficient of \(G\), \(j=1/g,\ J=j^4,\ H=(G+B)/g\), a monic cubic. The first identity in (2) and leading coefficients give \(Q(G)=g^3NQZ\). Substituting in (1) gives precisely the two polynomial identities \(A=C=0\) where
\[
\begin{split}
 A&=T Z^2-dN^2Q^2-J(H^2+2j^2),\\
 C&=H^3-2BjH^2+(h+B^2+1)j^2H-2Bj^3-NQZ .
\end{split} \tag{4}
\]
For \(A\), use \(F\circ G=(g^2H^2+2)/(g^6N^2Q^2Z^2)\). For \(C\), expand \(g^{-3}Q(G)-NQZ\) in \(H\).

### Exact elimination certificate

A subcollection of (4) already contradicts \(d\ne0\) and \((Q,N)=1\), even allowing independent \(j,J\). Denote coefficients by subscripts. The following list defines all polynomials needed to reproduce the computation, avoiding large expanded arrays.

1. Let \(Z=t^4+u_3 t^3+u_2 t^2+u_1 t+u_0\), \(H=t^3+p_2t^2+p_1t+p_0\). Set \(A_9,A_8,A_7,A_6\) to zero successively to solve for \(u_3,u_2,u_1,u_0\), each with slope \(2d\). Set \(C_8,C_7,C_6\) to zero successively to solve for \(p_2,p_1,p_0\), each with slope 3. Lastly \(C_5\) determines \(J\) with slope \(-1/(2d)\). Substitute this value back throughout.
2. If \(B=0\), reduce \(A_4,A_2\) to rational functions of \(d\) in lowest terms. Their numerators have degrees 6 and 8 and gcd 1.
3. If \(B\ne0\), take \(C_4/B,A_5/B,A_4\). Each is rational in \(d,X=B^2\), with denominator a nonzero constant times a power of \(d\). Their numerators have bidegrees \((2,7),(2,7),(3,9)\) in \((X,d)\). The three pairwise resultants in \(X\) have degrees \(24,33,33\) in \(d\), with monic gcd \(d^4(d+1)^4\). Any common finite solution specializes all three resultants to zero, including specializations dropping degree. Thus \(d=-1\), forcing \(N(B)=Q(B)=0\), again impossible.

[The exact script](checks.py) checks every pivot, all denominator supports and both gcds directly. No numerical root approximations or generic-position assumptions enter the elimination. This completes \(f=6\).

## Degree four and conclusion

For completeness, \(f=4\) gives \(F=1/(N^2-C)\) for a constant \(C\ne0\). Set \(V_1=N/\sqrt C\), \(W=U/\sqrt C\). The normalized equation gives
\[
 \frac1{V_1^2(V_1^2-1)}=\frac1{W^2}+\frac1{(V_1\circ G)^2-1}.
\]
The rightmost term is \(O(V_1^{-6})\), giving \(W=V_1^2+b\) after choosing its sign, since the difference is a bounded polynomial at infinity. For \(Z_1=V_1^2\),
\[
 (V_1\circ G)^2=1+\frac{Z_1(Z_1-1)(Z_1+b)^2}{(2b+1)Z_1+b^2}.
\]
The right side must be polynomial in \(Z_1\) of degree three, since \(V_1^2\) assumes every finite complex value. Thus \(2b+1\ne0\), and divisibility gives \(b=0\) or \(-1\). The two resulting cubics \(1+(Z_1-1)Z_1^2,\ 1-Z_1(Z_1-1)^2\) have distinct nonzero roots by differentiation. They yield six simple roots as polynomials in \(V_1\). Any two such roots \(\lambda,\mu\) require \(V_1-\lambda\) and \(V_1-\mu\) both to be squares over \(\mathbb C[t]\), because the six factors are pairwise coprime. Factoring the difference of two squares rules this out. Together with degrees five and six this proves the theorem. ∎
