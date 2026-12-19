# Runs of positive unit remainders and a bound on odd departures

**OPEN_PARTIAL.** The problem asks for a rational input which never terminates. A way one might try to construct it is to keep all incoming remainders equal to positive unit fractions and their square defects perfect squares. This note rules out that construction assuming the [truncated Vojta comparison](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292), abbreviated TV. A separate result bounds the dimension for arbitrary runs of positive unit fractions under TV. Neither argument imposes any condition at a terminal index. Both allow the input and its denominator to vary.

Use ordinary square-greedy steps. A positive incoming remainder \(r=1/b\) selects \(x=\lceil\sqrt b\rceil\). Its defect is \(s=x^2-b\), so \(0\le s<2x-1\). In this note a square defect means \(s=y^2>0\) for an integer \(y\). Call a position **odd** or **even** according to the parity of \(y\) when the defect is square.

* **Unconditionally**, in any sufficiently large-root run of positive unit fractions with square defects, two consecutive even positions cannot be followed by an odd position and three more positions of the run. There is a tighter cap on each individual odd step with \(y>1\).
* **Under TV**, there is an absolute bound on the total number of odd positions in any such run. Consequently, apart from a bounded initial piece, every sufficiently long run of this kind consists of exact quarterings up to a bounded final piece. In particular no rational greedy orbit can stay in this class forever. The proof uses two explicit surfaces and a divisibility contradiction on a tower of curves.
* **Under TV**, even without requiring square defects, the dimension of arbitrarily long runs of unit remainders stays bounded by **three**, in the finite-window sense made precise in Section 5.

The arithmetic and geometric arguments below are on paper. The final section specifies the scope of the computational checks.

## 1. Exact transitions

Suppose the first two positions have square defects \(y^2,Y^2\) and unit remainders. Write \(X\) for the second root. Since
\[
  b'=1/(1/b-1/x^2)=x^4/y^2-x^2
\]
is an integer, \(y\mid x^2\). Put \(u=x^2/y\), so \(b'=u(u-y)\). Uniformly for large \(x\),
\[
 0<u-y/2-\sqrt{u(u-y)}
    =\frac{y^2}{4(u-y/2+\sqrt{u(u-y)})}=O(x^{-1/2}),
\]
using \(y<\sqrt{2x}\). Hence \(X=u-\lfloor y/2\rfloor\). This gives the exact identities
\[
 \begin{array}{ll}
  y\text{ even}: &Y=y/2,\quad X=x^2/y-y/2,\\[2mm]
  y=2d+1: &Y^2=x^2/y+d^2,\quad X=Y^2-d(d+1).
 \end{array}                                                    \tag{1}
\]
An even position quarters the defect. If another positive unit remainder follows the second position, \(Y\mid X^2\). Thus at every such odd position
\[
                     Y\mid d^2(d+1)^2.                           \tag{2}
\]
For \(y>1\) we obtain the strict bound \(x^2\le yY^2\le y d^4(d+1)^4 < y^9\).

If two even steps immediately precede this odd step, the two preceding defects have square roots \(4y,2y\). The first of their roots exceeds \(8y^2\) by the greedy bound, so the second exceeds \(16y^3-2y\), and \(x> (16y^3-2y)^2/(2y)-y >y^5\). This is impossible for \(y>1\).

If \(y=1\) immediately after an even step, then \(x=x_{-1}^2/2-1\) is odd by integrality. In (1) this gives \(X=x^2,Y=x\). One more odd step gives a defect square root \(Z\) satisfying
\[
   4Z^2=(x+1)(4x^2-3x+1),\qquad
   Z\mid ((x-1)/2)^2((x+1)/2)^2 .
\]
The divisibility uses one additional positive unit position. Since \(Z^2=x^3+((x-1)/2)^2\), one has \(\gcd(Z,(x-1)/2)=1\). Therefore \(4x^2-3x+1\mid (x+1)^3\). Its gcd with \(x+1\) divides 8, so \(4x^2-3x+1\le 8^3\). This is impossible for \(x\ge12\). These arguments give the unconditional assertion. The same \(y=1\) case can occur at the start of a run without an even predecessor. It does not create a difficulty because all square roots of defects immediately following an odd step tend to infinity with the preceding root.

## 2. Two consecutive odd positions

Here and below consecutive odd positions may have even positions between them. Take two odd positions with at least three further positions in the run and all roots sufficiently large. Write \(y,v\) for the corresponding square roots of the defects. Let \(t\in\{0,1\}\) be the number of intervening even positions, \(D=2^t\), and let \(Z\) be the square root of the defect immediately after the second odd position.

By (1), the square root of the defect just after the first odd position is \(Dv\). The root there is \(D^2v^2-(y^2-1)/4\). Put
\[
 w=Dv-\frac{y^2-1}{4Dv},\qquad T_1(w)=w,\quad T_2(w)=2w^2-1.
\]
Dividing an even root by the square root of its defect conjugates its transition to \(T_2\). Thus the root at the second odd position is \(v T_D(w)\). By (1) again,
\[
 \boxed{\quad y^2=4D^2v^2-4Dvw+1=P(w,v),\qquad
       (2Z)^2=4v T_D(w)^2+(v-1)^2=Q(w,v).\quad}                    \tag{3}
\]
All of \(y,v,Z\) are positive integers. There is no integrality assumption on \(w\).

By the greedy inequality at the first odd step,
\((Dv)^2\ge x^2/y>y^3/4\).
It follows that \(y^2=O(v^{4/3})\), \(w\sim Dv\), and
\[
             Z\asymp v^{D+1/2}.                                    \tag{4}
\]
If the third odd position lies in the same interior portion of the run, its defect square root is either \(Z\) or \(Z/2\). In particular the asymptotic ratio of logs of successive odd-position defect square roots, **from the second one to the third one**, is \((2D+1)/2\). The possible numerators are 3 and 5.

## 3. A regular form on both surfaces

Work over characteristic zero. The rational functions \(P,Q\) on \(\mathbb P^1_w\times\mathbb P^1_v\) represent independent classes modulo squares over the algebraic closure of the constant field. Indeed \(P\) cuts out a smooth irreducible affine curve, \(Q\) is reduced and nonconstant, and they have no common component, as checked below. We use the smooth projective surface obtained by resolving the normalization in the field adjoining both square roots. We claim
\[
                 \omega=\frac{dw\wedge dv}{\sqrt P\sqrt Q}             \tag{5}
\]
extends to a nonzero regular 2-form.

Here is a direct check, including the boundary. Form the intermediate double cover obtained by adjoining \(\sqrt{PQ}\). At finite points \(P=0\) has \(v\ne0\), and is smooth by its derivative in \(w\). On this curve \(w=Dv+1/(4Dv)\) and
\[
 Q=v(M+v)(M+v^{-1})/M,\qquad M=(2Dv)^{2D}.
\]
The roots are simple, since each factor gives a nonzero constant times a power of \(v\) equal to \(-1\) and the two factors cannot both vanish at \(v=\pm1\). This gives transversality. For \(Q\), vanishing of the derivative in \(w\) on \(Q=0\) requires either \(T_D=0,v=1\), or \(D=2,w=0,v=-1\). In the former case the zeros of \(T_D\) are simple and the quadratic part of \(Q\) is nondegenerate. In the latter case \(Q=(v+1)^2+16v(w^4-w^2)\), also an ordinary node. None lies on \(P=0\).

At \(v=\infty\) with \(w\) finite, both functions have pole order two with nonvanishing leading coefficients. The order-two pole of \(dv\) cancels exactly in (5). For \(s=1/w\) near zero and \(v\) finite, put
\[
 P_0=sP=(4D^2v^2+1)s-4Dv,\qquad
 Q_0=s^{2D}Q=4v(s^D T_D(1/s))^2+(v-1)^2s^{2D}.
\]
Then (5) is up to sign
\[
             \frac{s^{D-1}\,ds\wedge dv}{\sqrt{sP_0Q_0}} .
\]
On \(s=0\), the only point with another branch is \(v=0\), where the three tangents \(s=0,\ s-4Dv=0,\ v=0\) are distinct. Near \(s=0,t=1/v=0\) the identical expression holds with \(dv\) replaced by \(dt\) and
\[
 P_0=(4D^2+t^2)s-4Dt,\qquad
 Q_0=4t(s^D T_D(1/s))^2+(1-t)^2s^{2D}.
\]
The three tangents are again distinct.

For completeness, if the local denominator is \(\sqrt f\) for a reduced branch equation of multiplicity \(m=2\) or \(3\) with distinct tangents, blow up the point. In a chart \((a,b)=(a,au)\), the numerator differential acquires a factor \(a\) and one removes \(a^2\) under the square root. The resulting branch consists of the strict transforms together with the exceptional divisor when \(m=3\). Its only remaining singularities are transverse double points, resolved by the same calculation with \(m=2\). The double cover with smooth branch has no differential pole since \(dz/\sqrt z\) is regular in the square-root coordinate. This proves regularity on the resolved intermediate surface. Pullback to a smooth model of the full cover dominating this resolution proves (5).

### Consequence under TV

On a Zariski-generic sequence of rational points from (3) with \(v\to\infty\), the heights of the displayed coordinates are \(O(\log v)\) by (4) and the formula for \(w\). This also bounds an ample height of their lifts on any fixed smooth projective model by birationality on a dense open. Resolve the map to the \(v\)-line and the reduced pole divisor \(B\) of \(v\) to simple normal crossings. Since \(v\) is an integer, the truncated finite count of \(B\) is bounded, by spreading out this morphism outside a fixed finite set of primes. TV gives \(h_{K+B}=o(\log v)\) as an upper bound on the generic sequence.

Yet (5) makes \(K\) effective, and some fixed multiple of \(B\) dominates the full pole divisor of \(v\). Effective divisors have height bounded below off their support. This gives \(h_{K+B}\ge c\log v-O(1)\) with \(c>0\), impossible. In particular either surface imposes a proper closed condition on these tuples. This conclusion uses TV only for surfaces with a nonzero regular 2-form and the integral coordinate \(v\).

## 4. The degree obstruction on curves

Suppose the number of odd positions is unbounded. Discard any bounded initial range of roots and the last three positions. This still leaves runs with arbitrarily many odd positions. Indeed the roots are strictly increasing past a fixed absolute threshold in the ordinary greedy regime. Use offset 0 for the final remaining odd position, negative offsets for earlier odd positions, and write \(y_j\) for their defect square roots. For each fixed offset \(j<0\) pass to a subsequence fixing \(D_j\in\{1,2\}\) from position \(j\) to \(j+1\). Every fixed \(y_j\) tends to infinity, since after any preceding odd step the next defect square root is at least \(x^{3/4}/2^{1/4}\) by (1) and at most one quartering intervenes.

Pass to a diagonal subsequence deciding eventual vanishing of each rational polynomial in finitely many \(y_j\). Equivalently the resulting finite tuples are generic on their irreducible closures. For the triple \((y_{-2},y_{-1},y_0)\), the surface (3) has \(y=y_{-2},v=y_{-1},Z=D_{-1}y_0\). Its field of coordinates on the sequence has transcendence degree at most one by Section 3. In particular
\[
                     K=\mathbb Q(y_{-1},y_0)
\]
has transcendence degree exactly one. The same conclusion without TV holds if this last pair is already known to satisfy a fixed nonzero polynomial relation on a subsequence.

Now solve (3) backwards. Knowing \(v=y_{j+1}\) and \(Z=D_{j+1}y_{j+2}\), adjoining \(T_{D_j}(w)\), then \(w\), then \(y_j\) uses only quadratic extensions. Indeed the second equation gives a square, \(T_1\) is linear, \(T_2\) is quadratic, and the first equation gives another square. Therefore
\[
         [K_k:K]=2^{e_k},\quad K_k=\mathbb Q(y_{-k},\ldots,y_0),
                     \qquad k\ge1.
\]
On the smooth projective curve of \(K_k\) let \(d_k(f)\) denote the degree of the pole divisor of \(f\). There is no extension of constants since the field admits rational specializations generic on that curve. For each nonconstant coordinate \(f\),
\[
 \frac{d_k(f)}{d_k(y_0)}=\lim\frac{h(f)}{\log y_0}.
\]
This is the elementary height comparison on a curve. In both directions, approximate the degree ratio by rational numbers and use that divisors of strictly positive degree have effective positive multiples by Riemann–Roch. Generic rational specializations lift birationally away from the exceptional finite set. In particular no assumption on the genus or the number of poles is needed.

Using (4) for every pair of successive odd positions gives, for fixed \(k\),
\[
    2^{e_k}d_1(y_0)=d_k(y_0)
     =d_k(y_{-k})\prod_{j=-k}^{-1}\frac{2D_{j-1}+1}{2}.
\]
Thus the product of \(k\) odd integers, each 3 or 5, divides the fixed positive integer \(d_1(y_0)\). Taking \(k\) arbitrarily large is impossible. This proves the uniform bound on odd positions under TV. It also gives the following unconditional alternative.

> If there are runs with arbitrarily many odd positions, then for every fixed nonzero rational polynomial in two variables, the last two interior odd defect square roots eventually avoid its zero set as the number of odd positions goes to infinity.

Such a pair would force Zariski density on one of the two explicit surfaces (3). Conversely the surface argument is needed only to exclude that possibility. Repeated exact quartering by itself cannot continue forever because a fixed positive integer cannot be divided by 2 indefinitely. As a result an infinite run of positive unit remainders with square defects is impossible under TV. This gives an obstruction to a proposed explicit orbit. It does not assert that remaining a unit fraction is necessary for nontermination.

## 5. Arbitrary unit runs have dimension at most three under TV

Here the defects may be nonsquares. For each fixed \(k\ge1\), suppose the incoming fractions at positions \(0,\ldots,k+1\) are positive units \(1/b_j\) in an ordinary greedy segment, with selected roots \(x_0,\ldots,x_k\). Put \(s_j=x_j^2-b_j\). Under TV the tuples
\[
                    (x_0,s_0,x_1,\ldots,x_k)
\]
belong to a finite union of varieties of dimension at most three, independent of the initial denominator. In fact on a generic sequence satisfying these hypotheses **every root from position 2 onward is algebraic over \(\mathbb Q(x_0,s_0,x_1)\)**. All the \(b_j\) are rational functions of the displayed tuple.

Here is a proof adapting the [chronological inequality](repo-latest/docs/r3/height/chronological.md) with a different initial choice of differentials. We give details of the finite-place refinement, since replacing the cost of \(b_0\) by the cost of \(x_0\) is important.

### Integral coordinates and logarithmic forms

All \(s_j\) are positive integers satisfying
\[
              s_j\mid x_j^4,\qquad
              b_{j+1}=x_j^4/s_j-x_j^2=x_j^2 b_j/s_j.              \tag{6}
\]
In particular every prime of \(s_j\) divides both \(x_j\) and \(b_j\). Every prime of \(b_j\) divides \(b_0\) or an earlier root. If \(x_0\) is bounded there are only finitely many possible tuples by determinism. Otherwise take a generic sequence with \(x_0\to\infty\) and let \(W=\log x_0\). All tuple heights are \(O_k(W)\) since \(x_{j+1}\le x_j^2+1\). Each \(\log x_j\ge(3/2)^j W-O_k(1)\) by greedy growth.

Start a transcendence basis over \(\mathbb Q\) with \(x_0\), including \(s_0\) as well if independent. Write \(\beta=d\log x_0\) or \(d\log x_0\wedge d\log s_0\) accordingly. Continue forward, retaining \(i\in J\subseteq\{1,\ldots,k\}\) when \(x_i\) is independent of the preceding coordinates. On a smooth proper model of the tuple closure resolve all the functions in use and the reduced boundary consisting of

* zeros and poles of \(x_0,s_0\) and of \(x_i,s_i\) for \(i\in J\),
* poles of all the other integral coordinates.

The boundary can be taken simple normal crossings. We will also principalize finitely many intersections as described below. The form
\[
                   \eta=\beta\wedge\bigwedge_{i\in J}dx_i
\]
is nonzero. In the corresponding logarithmic canonical bundle each wedge \(\eta_U\) obtained by replacing \(dx_i\) by \(d\log x_i\) or by \(\frac12 d\log s_i\) for \(i\in U\subseteq J\) (using \(d\log x_i\) for all \(i\notin U\)) is a global section. Indeed all are wedges of logarithmic differentials with boundary as above. Since \(db_i\) is in the span of earlier retained differentials, triangular differentiation gives
\[
         \eta_U=\eta\prod_{i\in J}x_i^{-1}\prod_{i\in U} x_i^2/s_i.
\]
At each good finite place, choose \(i\in U\) when \(v_p(s_i)>2v_p(x_i)\), giving a local gain from \(\eta_U\) relative to \(\eta\). Sum over finite places to obtain
\[
 -\sum_{p<\infty}\log\|\eta\|_p\ge
       \sum_{i\in J}\log(x_i D_i)-O(1),\qquad
       D_i=s_i/\gcd(s_i,x_i^2).                                    \tag{7}
\]
The same local choice at the fixed bad places costs a bounded constant by compactness for the finitely many sections. At infinity \(c_i=s_i/x_i\in(0,2)\) has zeros and poles in the boundary. Since
\[
     \eta=\left(\prod_{i\in J}\frac{c_i}{1+b_i/x_i^2}\right)
               \beta\wedge\bigwedge_{i\in J}d\log c_i ,
\]
the archimedean gain is at least \(\sum_{i\in J}\log(2/c_i)-O_k(1)\). By (6) the truncated boundary count costs at most \(\log\operatorname{rad}(x_0\prod_{i\in J}x_i)+O(1)\).

### Primes on the earlier coordinates

For a fixed retained \(i\) let \(R_i\) be the product of primes of \(x_i\) not dividing \(b_0\) or any earlier root. We claim the inequalities above and TV imply
\[
             \log(x_i/R_i)+\log D_i+\log(2/c_i)
                           \le W+o(W).                             \tag{8}
\]
A prime shared with \(x_0\) or another retained root already costs no additional radical when we bound the boundary by allowing \(\log x_0\) and all the \(\log x_j\) for \(j\in J\setminus\{i\}\). Consider a good prime of \(x_i\) outside these supports, shared with \(b_0\) or an earlier omitted root. Principalize the inverse images on the integral charts of the ideals \((x_i,b_0)\) and \((x_i,x_l)\) for earlier omitted roots \(x_l\). Thus such a reduction meets a divisor lying over the corresponding intersection. On that divisor the earlier basis coordinates satisfy an extra nonzero polynomial relation, since \(b_0\) and each omitted root are nonzero functions algebraic over the earlier basis. Explicitly, use the nonzero constant coefficient of their polynomial equation after clearing denominators.

Every log argument in \(\eta_U\) outside position \(i\) is a unit at the reduction by (6). Their restricted differentials are dependent on this divisor by the earlier relation, so the logarithmic residue of \(\eta_U\) is zero there. In a logarithmic top form this is precisely vanishing as a section along the divisor. This check holds on the open where the other arguments are units and spreads out after excluding finitely many primes. Therefore (7) gains at least \(\log p\) at every such prime. The cost of losing finitely many primes from this refinement is bounded since only their radicals occur. Applying TV to this fixed graph and keeping only the nonnegative terms for the indicated index now gives (8).

By (6), \(\gcd(s_i,x_i^2)\mid (x_i/R_i)^2\). Consequently
\[
 \log(x_i/R_i)+\log D_i+\log(2/c_i)
   \ge \log(2x_i)-\tfrac12\log s_i+\tfrac12\log D_i
   \ge \tfrac12\log(2x_i).
\]
For \(i\ge2\) this exceeds \((9/8)W-O_k(1)\), a contradiction to (8). Thus only the first three coordinates can contribute transcendence degree. If the finite-union assertion failed, an irreducible component of dimension greater than three in the Zariski closure of the rational tuples would admit such a generic sequence, by avoiding successive finite lists of rational polynomials. This proves the claim.

A rank bound still permits genuine surfaces or curves, and arbitrary greedy orbits may cease being units on their very next step. Section 5 gives no bound on the length of arbitrary unit runs. Section 4 gives a length restriction for the square-defect subclass only.

## 6. Scope of verification

[**R3Explicit.lean**](proofs/R3Explicit.lean) verifies eight arithmetic statements. These include (6)'s divisibility from the cross-multiplied equation, the strict two-sided ceiling inequality for \(x\ge32\) given \(x^2=uy\), the odd identities and divisor bound, the incompatible power bounds after two even steps, the small exceptional case with \(y=1\), and the abstract obstruction to absorbing an odd product larger than the fixed degree in a power of two. For the exceptional case Lean proves a stronger estimate. Putting \(d=(x-1)/2\), one has \(Z^2=(d+1)(8d^2+5d+1)\). The second factor divides \((d+1)^3\) and therefore \(4^3\), forcing \(d\le2\). The file has no external comparison assumption and makes no assertion about the upstream termination target.

The [finite replay](experiments/r3_explicit/check.py) checks exact ceilings and identities in the range \(32\le x\le5000\) and verifies the finite-intersection and boundary-tangent calculations symbolically. The regular form argument, the geometric and asymptotic statements, and the applications of TV remain paper results.
