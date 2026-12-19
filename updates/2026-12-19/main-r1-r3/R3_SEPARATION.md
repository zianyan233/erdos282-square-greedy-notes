# Separating the variables at an independent step

**Conditional paper results.** The input TV is the rational point case of [Theorem A, truncated_height_inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292). The proof placeholder in that comparator file supplies no local proof. The geometric inputs include the stable-curve results used in the [original all-genera argument](repo-latest/docs/r3/audit/all_genera.md). No assertion here proves nontermination.

## Results

Use the moving-stop field of [degree descent](repo-latest/docs/r3/height/degree.md). Thus \(n_0=N,\ W=\log N\to\infty,\ \log q=o(W)\), with a fixed input margin, and
\[
  r_i=\sum_{l=i}^0 n_l^{-2},\qquad
  K_i=\mathbb Q(r_i,n_l:l<i),\qquad K_{i+1}=K_i(n_i).
\]
All indices are fixed offsets. All function-field elements are evaluated on one diagonal sequence as in the cited argument. Let \(v(f)=-\lim\log|f|/W\) be the real limiting valuation, with \(v(0)=+\infty\). Write \(E\) for the subfield of logarithmic height \(o(W)\) and \(I\) for the ring of functions with log denominator \(o(W)\). Then
\[
                     I\cap\{v\ge0\}=E,\qquad I\cap\{v>0\}=\{0\}.
\]
The second assertion uses the product formula on the actual rational values. Pass to further diagonal subsequences as needed. A step is **independent** when \(x=n_i\) is transcendental over \(K=K_i\), with no small functions supplied to the ground field.

Under TV the following hold.

1. **Separation.** Suppose \(L\) in the diagonal field is a finite extension of \(K(x)\), \(B\) the relative algebraic closure of \(K\) in \(L\), and \(x=c+g\) with \(c\in B\) and \(g\in E_L=E\cap L\). Put \(E_0=E\cap B\). Over algebraically closed constants \(\bar B\), every finite list from \(I\cap L\) can be represented on one fixed curve defined over \(k=\overline{E_0}\), after a finite covering. The map \(g\) is defined over \(k\). Every listed function is a **finite sum of products** of elements of \(\bar B\) and functions on this curve over \(k\). In particular its poles in the curve variable are fixed over \(k\). Finite extensions of constants in this statement need no rational specializations.
2. **Rounding restrictions.** For every independent step such an \(L,c,g\) exists with a near-integral approximation \(y\) to the next root, meaning \(y\in I,\ v(y-n_{i+1})\ge0\). Write \(\lambda=r_i^{-1/2}\) with the positive sign. Then for some \(d\in k\)
\[
         v(c-\lambda-d)>0,\qquad x-\lambda=g+d+\text{an error of positive valuation}.
\]
In particular the residue of the rounding error is algebraic over the residue of the negligible-height field. There is also an exact finite half-power expansion of \(y\) up to a summand in \(E_L\), given below. It works with arbitrary cancellations in the true denominators and arbitrary transcendence degree of the past.
3. **Terminal obstruction.** The third root from the end \(n_{-2}\) is dependent over \(K_{-2}\). More generally the proof works whenever the outgoing residual at an independent step is the sum of two inverse squares of near-integral elements algebraic over \(K(x)\), the first approximating the next greedy root and the second nonzero. The previous penultimate argument in degree descent handles one inverse square.
4. A further two-step obstruction applies without requiring an exact terminal identity at that step.

These conclusions are local to fixed offsets. In particular the representation uses a curve **over the past**. It does not require or imply that the full offset field has rank one over \(E\).

## Differential facts

By the [local comparison in degree descent](repo-latest/docs/r3/height/degree.md), \(D=d/dx\) over \(K\), extended to \(L\), preserves \(E_L\), and \(v(Df)\ge v(f)\) for every \(f\in L\). Also
\[
                              D(I\cap L)\subset I\cap L.                 \tag{1}
\]
Here are details of this extra assertion. As in that comparison, at a fixed earlier cut \(h\) use the chronological finite-place top form \(\eta=\alpha\wedge dx\) with the initial logarithmic differential of \(r_h\) and the retained earlier ordinary root differentials in \(\alpha\). Mark poles of \(f\in I\) in addition to the original boundary. This costs \(o_h(W)\) in truncated contacts. On the finite chart
\(\alpha\wedge df=(Df)\eta\) is logarithmically regular after twisting by the full pole divisor of \(f\), by writing \(df=-f\,d\log(1/f)\) near a pole. At the points the cost of that twist summed over finite places is \(\log\operatorname{den} f+O_h(1)\), by pullback from infinity on the line. At the real place use the ordinary bounded-defect estimate for \(\eta\) alone. The two local bounds for \(\eta\) thus give
\[
              \log\operatorname{den} Df\le 2h(r_h)+o_h(W).
\]
Here \(h(r_h)\) denotes height. Take the limsup after division by \(W\), then send the earlier cut to the past, using \(h(r_h)/W\ll (2/3)^{-h}+o_h(1)\). This proves (1). The same calculation with two independent consecutive roots \(x,z\) as the last two ordinary differential factors gives (1) for each partial derivative holding the other root fixed. Only the finite-place calculation for the replacement form is needed then. The real chart for the original wedge remains triangular.

We give a justification when differentiating asymptotics in an algebraic extension. A derivation satisfying \(v(Df)\ge v(f)\) extends with this bound to algebraic extensions in our setting. Complete first for the real-valued valuation, extending the derivation continuously. In a finite extension, lift a primitive element of the residue extension by a monic lift of its separable minimal polynomial and Hensel's lemma. The derivative of this integral lift is integral by implicit differentiation, and the residue basis of powers prevents cancellation at the minimal valuation in any linear combination over the base. Then enlarge the value group successively. For a new value of order \(e\) modulo the current group take an element \(u\) of that value, and choose \(b\) in the current field with the value of \(u^e\) and the same leading residue, using the already lifted residue field. By Hensel one may adjust \(u\) by a unit to have \(u^e=b\). The powers through \(e-1\) are valuation independent, and \(Du/u=Db/(eb)\). These steps exhaust the extension by [defectlessness in residue characteristic zero](https://www.fvkuhlmann.de/bookch11.pdf). This proves the assertion before completion by embedding for the selected extension of the valuation. Positive real radicals can be selected by evaluating them and passing to a diagonal subsequence, then extending the valuation further.

For an independent \(x\), degree descent gives \(v(x-\theta)\le0\) for every \(\theta\in\bar B\), by Taylor expansion. In particular \(v(g)=0\) and the residue of \(g\) is transcendental over \(\kappa(\bar B)\), the residue field of \(\bar B\). Throughout, \(v\) is trivial on \(\overline{E_L}\). By the differential linear disjointness in the [trace argument](repo-latest/docs/r3/height/degree.md), \(B,E_L\) are linearly disjoint over \(E_0\) and \(E_L/E_0(g)\) is finite. Indeed any finite independent list over \(E_0(g)\) stays independent over \(B(g)\) by clearing denominators and using that disjointness. The residue map identifies small constants and small functions with their residues. More generally on a curve over \(k\) with variable \(g\), its function field and \(\kappa(\bar B)\) are linearly disjoint over \(k\) in the residue field. The curve is geometrically integral, and the evaluation after extension of constants has generic image since \(g\) has transcendental residue. Thus for any finite list of \(k\)-linearly independent functions \(\phi_l\) on this curve and coefficients in \(\bar B\),
\[
                    v\left(\sum_l b_l\phi_l\right)=\min_l v(b_l).       \tag{2}
\]
Divide by a coefficient of minimal valuation to check this. No bound on other archimedean embeddings of a large coefficient is used.

## A fixed curve for the small variable

We now prove separation. This is the geometric step. It uses all coefficients of a characteristic polynomial and ratios of several stable pluricanonical sections. A single nonconstant small function would give less.

Let \(C/B\) be the smooth projective curve of \(L\). Work at first over \(\bar B\). Choose a finite set of distinct points including all poles of the listed functions \(f\in I\cap L\). Add enough distinct points over rational values of \(g\) to bring the cardinality to an even number at least six. There is a double cover \(C'\to C\) branched exactly there. Indeed the class of the reduced point divisor has a half by divisibility on the Jacobian after adjusting the degree. Take the square root of a function with that divisor modulo twice a divisor. Riemann–Hurwitz gives genus at least two. The construction descends to a finite extension of \(B\). At any cut mark the poles of the listed \(f\), and the zeros and poles of the finitely many \(g-a\) for the added values \(a\), in the base resolution. They cost \(o_h(W)\) since \(f\in I,\ g\in E_L\).

Use the [stable-family construction](repo-latest/docs/r3/audit/all_genera.md) on \(C'\). More explicitly, take a finite scheme cover of the proper moduli stack of stable curves carrying the universal family by pullback, and resolve the closure of the lifted moduli point. See [finite covers of stacks](https://stacks.math.columbia.edu/tag/04V1) and the references in the cited construction. The base \(T\) is smooth projective, and the resulting family \(X\to T\) has maximal variation, with smooth generic fiber, since the scheme cover is finite over the coarse space. The relative canonical bundle is big by [Patakfalvi–Xu, Proposition 2.15, smooth generic fiber case](https://content.algebraicgeometry.nl/2017-1/2017-1-002.pdf#page=6) or by ampleness on the smooth curve if \(T\) is a point. The generic lift and curve identification require only a finite extension of \(B\).

Consequently there are global sections \(\sigma_0,\ldots,\sigma_l\) of one positive power \(m\) of the relative dualizing bundle such that the ratios \(\sigma_i/\sigma_0\) generate the geometric function field of the generic curve over its constants. Indeed a multiple of a big line bundle gives a birational system, by multiplying a very ample system by a common section of an effective difference. Its rational inverse restricts on the generic fiber. The family is integral by flatness and the integrality of that fiber. These finitely many data descend to a finite extension of the constants as above.

### Why the section ratios are algebraic over the small field

For each section consider \(U=\sigma/(dx)^m\) on the lifted curve. Regard it as an element in a finite field extension of \(L\). We claim **all** elementary symmetric functions of its conjugates over \(L\) belong to \(E_L\). Here is the descent check including the effect of the branched cover.

Use the models at earlier cuts from [the local comparison](repo-latest/docs/r3/height/degree.md). As there, all fixed coefficients and identities descend to a sufficiently early cut. The relative constants, geometric integrality, branch divisors with the specified support and the chosen family can be fixed before sending the cut to the past. For example, use a primitive polynomial for the relative constants and an absolutely irreducible equation over them for the curve, descend the maps and the branch support inclusions, and enlarge the fixed cut to contain their finite data. Absolute irreducibility persists on extending constants. The finite extensions used for a characteristic polynomial can also be descended by retaining their primitive polynomials irreducible over the union. This uses only finitely many equations and inequations.

Write \(\beta=\alpha\) on the finite chart and \(\beta=\alpha_c\) on the real chart in the notation of the [moving-stop comparison](repo-latest/docs/r3/height/backwards.md), with the marked divisors added above. For each conjugate, at a divisorial valuation upstairs,
\[
                  U(\beta\wedge dx)^m
\]
is the evaluation of the stable section with the base wedge. Properness gives a center. In a smooth chart it has the form \(a(\beta\wedge du)^m\) with \(a,u\) regular, and at a node \(u u'=b\) it is \(a(\beta\wedge d\log u)^m\), by adjunction. Terms from the moduli base drop out because they are algebraic over the earlier field. Étale local coordinates can be taken in a further unramified extension at the center. In particular the form is logarithmically regular over the marked boundary.

Outside that boundary a horizontal valuation, trivial on the earlier field, is unramified in the auxiliary extension, including the conjugates. Constant extensions are unramified there and all branch points of the double cover are marked. Also a node would force positive order of the nonzero smoothing parameter \(b\) algebraic over the earlier field. Thus the section is regular there. At a vertical valuation, nontrivial on the earlier field, the restriction of \(\beta\) to the residue field vanishes by transcendence degree. Its logarithmic arguments are units off the boundary. For a downstairs parameter \(\pi\), write it as the sum of terms containing \(d\pi\) and terms divisible by \(\pi\). At ramification index \(e\), the pullback has order at least \(e-1\) and its part of order \(e-1\) contains the upstairs parameter differential. Hence even wedging with \(d\log u\) gives order at least \(e-1\). This argument works in a common normal closure, with the total ramification index.

Products of \(j\) conjugates with the corresponding wedge power therefore have the requisite orders upstairs, at least \(-jm\) on the boundary and \(jm(e-1)\) off it. Sums preserve the bounds. Since a downstairs top form of order \(a\) pulls back with order \(ea+e-1\), the \(j\)-th elementary symmetric function passes both chart tests for tensor power \(jm\). The real norm of the original reference wedge is controlled by the bounded greedy defect at \(x\), as in the cited comparison. Thus its nonzero coefficients have height at most \(2jm\,h(r_h)+o_h(W)\) for each fixed earlier cut, proving the claim. There was no use of TV at points on the auxiliary cover, whose field discriminants might be large.

It follows that \(U\) is algebraic over \(E_L\), and so are all the section ratios. Inside \(\overline{E_L}\) take the field generated over \(k\) by those ratios, \(g\), and generators of \(E_L/E_0(g)\). It has transcendence degree one. After extension to \(\bar B\) it gives the lifted curve, by generation and geometric integrality, since \(g\) is still transcendental. On this fixed model over \(k\), each pole of a listed \(f\) lies at a ramification point of the composite map \(g:C'\to\mathbb P^1\), by the choice of the double cover. All such points are defined over \(k\). Take a sufficiently large fixed multiplicity on that finite ramification set. Global sections of its divisor commute with extension of constants, so a basis over \(k\) expresses every \(f\) as a finite sum of the asserted kind. This proves separation.

## A finite expansion for a successor

If \(i\) is independent, take the first dependent root to its right, which exists by termination. Apply [degree descent](repo-latest/docs/r3/height/degree.md) through every intervening independent predecessor down to \(i+1\). This gives \(y\) algebraic over \(K(x)\) approximating \(n_{i+1}\) as above. In \(K(x,y)\) the differential trace step of that same argument produces \(g\in E_L,\ c=x-g\in B\). In detail, the residue of the next approximation requires the square root of the reciprocal of a transcendental residue, so the geometric degree exceeds one. The curve comparison supplies a nonconstant small function. Tracing the primitive \(x\) and specializing constants gives a small primitive \(g\) of \(1\) for \(D\). Enlarging \(L\) by any further finite extension within the diagonal field preserves this decomposition.

Put \(w=-v(\lambda)=-v(x)>0\) and \(a=c-\lambda\). We have \(v(a)\ge0\) since \(0\le x-\lambda<1\). The value of \(x-\lambda\) is zero by the independent-step test. The next positive inverse root is
\[
        Y=\frac{\lambda x}{\sqrt{x^2-\lambda^2}}
          =\frac{\lambda^{3/2}}{\sqrt{2}}\,(g+a)^{-1/2}
            \left(1+\frac{3(g+a)}{4\lambda}
                         +O_v(\lambda^{-2})\right),                \tag{3}
\]
where \(O_v(u)\) has valuation at least \(v(u)\). Here \(v(y-Y)\ge0\). By (2) on the separated curve, the residue of \(y/\lambda^{3/2}\) is a rational function on that same curve after extending constants to \(\kappa(\bar B)\). Its square is \(1/(2(g+\bar a))\) in residue notation. All points over \(-\bar a\) must therefore be ramified for \(g\), by evenness of the divisor of a square. The branch values are in \(k\). Thus \(\bar a\) comes from \(d\in k\). Put \(\Delta=a-d\), so \(v(\Delta)>0\), allowing \(\Delta=0\).

We need an exact version controlling even terms of very small archimedean size. There is \(f\in E_L\) such that
\[
      y=f+\sum_{d'\in S}\sum_{\nu=-M}^{1}
                       B_{d',\nu}(g+d')^{\nu-1/2},                 \tag{4}
\]
where \(S\) is the set of conjugates of \(d\) over \(E_0\), \(M\) is a fixed integer and \(B_{d',\nu}\in\bar B\). Select the square root for \(d\) compatibly with (3). Modulo coefficients of valuation at least zero, the displayed sum is the Taylor expansion in \(\Delta\) of
\[
       \lambda^{3/2}(g+d+\Delta)^{-1/2}/\sqrt2
       +\frac{3\lambda^{1/2}}{4\sqrt2}(g+d+\Delta)^{1/2}.           \tag{5}
\]
The other conjugate shifts have coefficients of valuation at least zero.

To prove this, expand (5) to leave a remainder of valuation at least zero, possible since \(v(\Delta)>0\). Write \(P\) for the monic differential operator in \(D=d/dg\) whose solution basis is the list of half powers in (4), taking \(M\) large enough. These functions are linearly independent over algebraically closed constants by the distinct square classes of the simple factors \(g+d'\) and ordinary polynomial independence at one shift. The Wronskian is nonzero. One proof of the Wronskian criterion divides through by one nonzero function, differentiates the remaining ratios, and uses induction, since a constant linear combination with derivative zero gives a dependence including the divided-out function. Solving the Wronskian system gives \(P\) over \(E_0(g)\) by invariance under changes of sign and permutation of the conjugates. All coefficients lie in \(E_L\).

Equations (1) and (3) give \(Py\in I\) and \(v(Py)\ge0\), hence \(Py\in E_L\). There is \(f\in E_L\) with \(Pf=Py\). Indeed normalized trace first to \(BE_L\) commutes with \(D\) by separability. Specialize the finitely many \(B\)-coefficients of that solution to a finite extension of \(E_0\) keeping its denominator nonzero. This is possible by linear disjointness, expanding the denominator in an \(E_0\)-independent list from \(E_L\) and taking a closed point after inverting a nonzero coefficient. The list stays independent over algebraic constants since \(E_0\) is relatively algebraically closed in \(E_L\), as follows by differentiation. Clearing denominators respects the differential identity since \(D\) kills \(B\). A second normalized trace gives \(f\). Thus \(y-f\) lies in the indicated solution span over \(\bar B\), since the constants in the algebraic closure are \(\bar B\). Finally compare with (5) by (2) on a common small curve also containing the radicals. This proves (4), including the coefficient bounds.

The improvement over an approximation alone is that **no unlisted power** can be hidden in an archimedean error, except through the single function \(f\) over small constants. This distinction matters in a different valuation at a pole of \(g\).

## Scaling at a pole and the terminal obstruction

Suppose
\[
               \lambda^{-2}=x^{-2}+y^{-2}+u^{-2}                 \tag{6}
\]
with \(y\) as above and \(u\in I\) nonzero and algebraic over \(K(x)\). Use separation on both in a common extension. Enlarge the small curve finitely if necessary to include the radicals in (4). Choose **any** geometric pole of \(g\), and a formal parameter \(s\) with \(g=s^{-m}\), \(m>0\) even, absorbing a unit by formal extraction of its root. The following scaling is algebraic and needs no real point at that pole.

For a separated function write its Laurent series there with coefficients in \(\bar B\). The exponents are bounded below and all coefficient valuations are bounded below, because it is a finite sum over small functions. Substitute
\[
            s=\lambda^{-1/m}S,\qquad t=S^{-m}=g/\lambda.
\]
The minimum of the new coefficient values is attained in a finite set of exponents since the \(j\)-th valuation increases by \(jw/m\). Call this minimum the scaled valuation. It is multiplicative in the valuation sense, as the leading Laurent polynomials multiply without cancellation. This defines a valuation also on fractions. At scaled valuation zero write the leading Laurent polynomial by reducing the scaled coefficients. The construction uses formal Laurent series with coefficients tending to zero in the valuation topology after scaling. Equivalently one may complete the valued field first. We can freely adjoin fractional powers of \(t\) in this notation.

The reduction of \(x/\lambda\) is \(1+t\). In \(y/\lambda\), the two displayed terms of (5) contribute
\[
                   A t^{-1/2}+B_1 t^{1/2},\quad
            A=1/\sqrt2,\qquad B_1=3/(4\sqrt2),
\]
up to a simultaneous sign which can be absorbed in the choice of \(\sqrt t\). Indeed \(g+d\) has leading scaled term \(\lambda t\), and any Taylor term with a positive power of \(\Delta\) gains positive valuation. Every coefficient error in (4) contributes positive scaled valuation since its exponent of \(g+d'\) is at most \(1/2\). The small function \(f\) has coefficients in \(k\). If its pole order exceeds \(m\), \(y/\lambda\) has negative scaled valuation. Otherwise the reduction of \(y/\lambda\) is exactly
\[
                          Z=A t^{-1/2}+B_1t^{1/2}+H t
\]
for some constant \(H\), including zero. The \(H t\) term accounts for a pole of order exactly \(m\).

In the first case the reduction of \((\lambda/u)^2\) in (6) would be \(1-(1+t)^{-2}\). It has a simple zero at \(t=-2\), precluding a square even after adjoining fractional powers of \(t\). In the second case the candidate reduction is
\[
     R=1-(1+t)^{-2}-Z^{-2}
       =\frac{P(z)}{(1+z^2)^2(A+B_1z^2+Hz^3)^2},
       \quad z^2=t,
\]
\[
     P(z)=z^2\left((z^2+2)(A+B_1z^2+Hz^3)^2-(1+z^2)^2\right).   \tag{7}
\]
This rational function is nonzero. We show it has a zero at a nonzero finite \(z\) with \(1+z^2\ne0\). If \(H=0\) the bracket is \(z^4(10+9z^2)/32\). Otherwise set \(h=4\sqrt2\,H\). Multiplying the bracket by \(32\) and removing \(z^3\) gives
\[
      h^2 z^5+6h z^4+(2h^2+9)z^3+20h z^2+10z+16h .
\]
Its five roots counted with multiplicity are nonzero and sum to \(-6/h\). At any root with \(z^2=-1\) the original bracket forces \(4+3z^2+h z^3=0\), hence \(hz=1\). If all roots satisfied that condition their sum would be \(5/h\), a contradiction. At any other nonzero zero of the bracket the second denominator factor is nonzero too. Thus in either case \(R\) has the required zero. Yet (6) forces \(u/\lambda\) to have scaled valuation zero and its reduction to be a Laurent polynomial with inverse square \(R\). This cannot give a zero anywhere on the multiplicative group, even after adjoining fractional powers. The contradiction proves the terminal obstruction.

In a moving terminal word the penultimate root is dependent by [degree descent](repo-latest/docs/r3/height/degree.md), and the last one by \(r_0 n_0^2=1\). Hence if \(n_{-2}\) were independent, both successors would be algebraic over \(K_{-2}(n_{-2})\) and (6) would apply. This also gives the following finite statement. Some fixed length \(l\), exponent \(A_*\) and threshold \(N_*\) suffice so that the last three roots of every terminal word with \(N>N_*,\ N\ge q^{A_*}\) belong to a fixed finite collection of algebraic correspondences, each finite over the incoming remainder at the start of this window and its first \(l-3\) roots, on the indicated locally closed domain. To see this, enumerate triangular polynomial triples with rational coefficients, imposing nonvanishing of the three leading coefficients. Use the remainder identity to change the earlier cut as needed. If no finite list sufficed, avoid the first \(j\) triples with \(N>j,\ N\ge q^j\), also requiring length at least that needed for those triples by increasing the exponent and threshold. A diagonal limit has all three dependencies, each witnessed by finitely many earlier coordinates. Their triple contradicts avoidance. The bound is ineffective. Earlier coordinates in the correspondences still vary.

### Why the scaled test alone stops here

For \(H=0\) the failed inverse square in (7) is exactly
\[
             R=\frac{t^3(10+9t)}{32(1+t)^2(A+B_1t)^2}.
\]
It **is** a sum of two inverse squares of Laurent polynomials in \(\sqrt t\). Their roots are \(\sqrt{32/10}\,(1+t)(A+B_1t)t^{-3/2}\) and \(\sqrt{32/9}\,(1+t)(A+B_1t)t^{-2}\). This identity concerns only the scaling. It has no implied lift to a terminal word.

## Two independent steps before a large jump

Let \(x=n_j,\ z=n_{j+1}\) both be independent, each over its own rational past. Put \(u=n_{j+2}\) and \(w_l=-v(n_l)\). Suppose \(u\) is algebraic over \(K_j(x,z)\). Then \(j+2<0\) and
\[
                          w_{j+3}/w_{j+2}\le 5/3.                   \tag{8}
\]
We prove more directly that with \(\Lambda=r_{j+1}^{-1/2}\), \(Y=r_{j+2}^{-1/2}\) one cannot have
\[
                          v(u-Y)>w_{j+1}/2 .                        \tag{9}
\]
The same proof allows a near-integral \(u\) algebraic over the indicated field and satisfying (9), with no condition that \(u\) be the next root. For an actual \(u\) followed by a further root, \(v(u-Y)=2w_{j+3}-3w_{j+2}\) by the remainder identity. Independence of \(z\) gives \(w_{j+2}=3w_{j+1}/2\). This proves (8) from the obstruction (9).

Write \(K=K_j,\ L=K(x,z,u)\), and let \(A'\) and \(B\) be the relative algebraic closures in \(L\) of \(K(x)\) and \(K\) respectively. Apply the degree-descent trace twice. It gives
\[
          z=a+e,\quad a\in A',\ e\in E_L,\qquad
          x=c+g,\quad c\in B,\ g\in E_{A'} .
\]
For the second application \(a\) is a near-integral approximation to \(z\) in \(A'\), which is finite over \(K(x)\). The first application uses \(u\) over \(K(x,z)\). At \(z\) take \(D_z\) over \(A'\). The rounding restriction yields \(d\) algebraic over \(E_{A'}\) with \(\delta=a-\Lambda-d\) of positive valuation. Set \(b=w_{j+1}\).

### Extracting a square root

Consider the expansion of \(Y\) at \(z=\Lambda+e+d+\delta\). By (3) through the next order, its terms have the form
\[
          c_h\,\Lambda^{3/2-h}(e+d+\delta)^{h-1/2}
                                     \quad (0\le h\le 2),
\]
where \(c_0=1/\sqrt2,\ c_1=3/(4\sqrt2)\), and the remainder has valuation at least \(3b/2\). Taylor expand these terms in \(\delta\) to leave an error of valuation **strictly greater** than \(b/2\). In the list of half powers of \(e+d\), the exponent \(1/2\) occurs from \(h=1\) with no \(\delta\), and possibly from \(h=2\) with a factor \(\delta\), already negligible at this precision.

Choose a differential operator \(P\) in \(D_z\) which acts identically on exponent \(1/2\) and kills all other exponents in this finite list, including \(3/2\), for all conjugate shifts over \(E_{A'}\). It exists over \(E_{A'}(e)\) by solving the square Wronskian system for coefficients of orders \(0,\ldots,l-1\), where \(l\) is the number of distinct basis functions. Independence and descent are as in (4). Define \(F=Pu\). It belongs to \(I\cap L\) by (1). By (9) and valuation preservation,
\[
           v(F-c_1\Lambda^{1/2}(e+d)^{1/2})>b/2,
           \qquad v(F^2-c_1^2\Lambda(e+d))>0 .                     \tag{10}
\]
The monic annihilator of the half powers \((e+d')^{1/2}\) over all these shifts sends \(F\) into \(I\) with strictly positive valuation, so it kills \(F\) exactly. Likewise \(D_z^2(F^2)=0\). Hence \(F\) lies in the constant span of these half powers and \(F^2\) is affine in \(e\). The cross terms of distinct square roots have distinct nontrivial square classes in \(\overline{A'}(e)\), by their simple branch sets. They are linearly independent together with \(1\) over this rational function field. Thus just one shift occurs. We obtain
\[
         F^2=c_1^2 T(e+d_*),\qquad T=D_z(F^2)/c_1^2\in I\cap A',
         \qquad v(T-\Lambda)>0 .                                   \tag{11}
\]
The last inequality follows by differentiating (10). The shift \(d_*=F^2/(c_1^2 T)-e\) lies in \(L\), is killed by \(D_z\), and is algebraic over \(E_{A'}\), so belongs to \(E_{A'}\).

### Incompatible behavior at infinity

On \(L\) let \(D_g\) be the derivative over \(K\) with \(D_g x=1,\ D_g e=0\). It is the sum of the partial derivative in \(x\) holding \(z\) fixed and \((D_g a)D_z\), with \(D_g a\in I\) by (1) on \(A'\). Hence \(D_g\) preserves \(I\) by the two-variable version of (1). It satisfies \(v(D_g h)\ge v(h)\) on \(A'\) by the one-variable comparison and therefore on \(A'(e)\) by the transcendental residue of \(e\) over \(\kappa(\overline{A'})\). This extends to \(L\) by the valuation argument above. In particular it preserves \(E_L\).

Write \(\lambda=r_j^{-1/2},\ w=w_j\). At the earlier independent step \(x\), (11) makes \(T\) a near-integral approximation to \(z\). By (4) it has only terms of exponent at most \(1/2\) in shifted \(g\), plus a small summand. At any point over \(g=\infty\) the coefficient of the growing half power, with compatible signs on the curve, has valuation \(-w/2\). Indeed (5) gives this value for the unique principal shift and all other contributions to that half power have valuation at least zero. If the small summand has a pole of larger order it also forces a pole, and for equal order its leading coefficient has valuation zero. Thus \(T\) has a pole over \(g=\infty\).

On the other hand put \(J=F/\sqrt{e+d_*}\) in an algebraic extension. Then \(J^2=c_1^2 T\). As \(v(T-\Lambda)>0\), \(J\) agrees up to positive valuation with a choice of \(c_1\sqrt\Lambda\). By (3) applied at \(x\), this is, to that precision,
\[
              \pm c_1\,2^{-1/4}\lambda^{3/4}
                    (g+d_0+\Delta_0)^{-1/4},
\]
with \(d_0\) algebraic over \(E\cap B\) and \(v(\Delta_0)>0\). The next term has valuation \(w/4>0\). Taylor expansion in \(\Delta_0\) now uses **only negative powers** \(-1/4-l\). Let \(Q\) be the monic annihilator of these powers, including conjugate shifts, through a truncation with remainder of positive valuation. It has coefficients in \((E\cap B)(g)\) by the same Wronskian argument, now using fourth roots of distinct linear factors, whose independence follows by continuing around their individual branch points or taking the distinct inertia characters there. Though \(J\) need not lie in \(L\), the expression
\[
             \sqrt{e+d_*}\,Q(D_g)J
             =Q\left(D_g-\frac{D_g(e+d_*)}{2(e+d_*)}\right)F
\]
does, with coefficients of \(Q\) placed on the left. It belongs to \(I\) and has positive valuation. It is therefore zero. By the Wronskian criterion \(J\) lies in the span of the negative powers over the algebraic closure of \(B(e)\), the constants for this derivative in the algebraic closure. Thus \(T=J^2/c_1^2\) vanishes over infinity, a contradiction. The earlier pole persists on extending constants since \(e\) is transcendental over \(A'\) and \(T\) and its displayed decomposition are algebraic over \(B(g)\).

### Precision matters

The argument does not prohibit consecutive independent steps without (9). An error of valuation merely zero in \(u\) may survive \(P\) and produce a term of negative valuation after squaring. Neither a uniform positive fraction of dependent indices nor a linear codimension estimate follows. The starting denominator is negligible only after taking a moving cut, and none of the statements gives a uniform bound for the original numerator count across late bins.

## A consequence at arbitrary positive cuts

The algebraicity assumption on the **actual** \(u\) in (8) can be dropped. If it were independent then the Taylor test of degree descent applied at \(u\) gives \(v(u-Y)\le0\), since \(Y\) is algebraic over its rational past. An exact stop at \(u\) is already dependent. Moreover the conclusion applies to ordinary segments with a positive outgoing remainder, even on an infinite trajectory, when the starting denominator has negligible log on the scale \(\log u\). Thus under TV,

> A root followed by a growth exponent strictly larger than \(5/3\) in the moving limit is itself dependent over its rational past, and at least one of its two immediate predecessors is also dependent over its own rational past.

For a positive endpoint one includes the incoming fraction at \(u\) in the field defining the diagonal limit. The identities at earlier cuts still hold by subtraction. The facts used in the proof are the local comparisons at the three roots, with no need for a dependent root further ahead. All fixed earlier offsets have positive normalized log by the repeated ceiling and denominator bounds. The graph heights and the bound \(h(r_h)\le4\log n_h+o(\log u)\) follow from the prefix product, exactly as for the [positive-endpoint comparison](R2_HEIGHT.md#unbounded-codimension-from-a-single-loss-or-jump). If the outgoing fraction is positive, its ordinary next root suffices for computing the jump even if the word is then continued arbitrarily.

For each fixed \(\epsilon>0\) the following is a finite consequence. There exist \(l,A,N_*\) and a finite list of triangular polynomial systems in an incoming window fraction and its \(l\) successive roots. Each system imposes two nontrivial polynomial equations with leading coefficients required nonzero, one at the last root and one at either of its two predecessors, each over only earlier coordinates and the incoming fraction. Every ordinary segment ending with \(u>N_*,\ u\ge q^A\) and either stopping exactly or selecting a next root at least \(u^{5/3+\epsilon}\) has its last \(l\) roots and their incoming fraction in this list. The same avoidance and diagonal argument used after (7) proves this, since the jump has a strict margin. The finite conclusion controls the locations of two equations. Their coefficients may use roots much further in the past.

