# Inert-prime slices and short terminal expansions

These are unconditional paper arguments. The first result raises the inert-prime cutoff in [S2](repo-latest/docs/r2/slices/findings.md). Sections 2 and 3 use a determinant estimate for the final three terms to sharpen the terminal bound suggested by the [checkpoint](repo-latest/docs/PAUSE_CHECKPOINT_2026-12-19.md). Section 4 improves the inert cutoff further to \(127/50\) using an exact numerical certificate. None bounds the height of every finite stop.

## 1. A larger inert-prime slice

Let \(\ell\equiv3\pmod4\) be prime, \(q=\ell m\le\ell^C\), \(\ell\nmid m\). Put \(N=+\infty\) at nontermination and \(N(0)=0\). For any fixed
\[
       0<x<x_*:=\frac{72171}{28661}=2.518090785\ldots
\]
the number of reduced inputs \(p/q\) in the two full admissible windows with \(N(p/q)\le\ell^x\) is
\[
                    \ll_{C,x} q\ell^{-\delta(x)+o(1)}
                    \qquad (\delta(x)>0).                         \tag{1}
\]
In particular (1) applies to the union of all late bins \(E_\ell(j)\) up to \(j+1\le(x-7/3)\log_2\ell\), with \(x-7/3\) arbitrarily close to \(15886/85983\) from below. The upper end of each included bin is at most \(\ell^x\).

We can assume \(5/2\le x<x_*\) by monotonicity. Use the [endpoint reduction](repo-latest/docs/ENDPOINTS.md) and S2. Remove the initial 1 when present and the consecutive prefix. The largest removed root is \(K=O_C(\log\ell)\), and the remaining roots in reverse order satisfy
\[
 n_0=N,\quad n_j\le4\ell^{x(2/3)^j},\quad \#\{j\}=O(\log\log\ell).
\]
There are no \(\ell\)-multiples in the prefix or at \(j\ge3\), since \(8x/27<1\). Also \(n_1<\ell^2\). The maximal \(\ell\)-valuation is attained at least three times by the odd denominator valuation and the nonsquareness of \(-1\bmod\ell\). Hence \(n_i=\ell a_i\), \(\ell\nmid a_i\), for precisely \(i=0,1,2\), and
\[
              \sum_{i=0}^2 a_i^{-2}\equiv \ell p m^{-1}\pmod{\ell^2}.       \tag{2}
\]
Knowing the triple leaves \(O(m)\) choices of \(p\).

Write \(b_j\) for the part of \(n_j\) away from primes dividing \(2q\) or at most \(K\). As in S2, the list of removed parts has \(\ell^{o(1)}\) possibilities by stars and bars and the geometric bound on the small roots. Let \(u_j=\log_\ell b_j\). Then
\[
 u_i\le x(2/3)^i-\mathbf 1_{i\le2}+o(1).
\]
Every prime dividing a \(b_j\) has its maximum exponent attained at least twice. This is because the input and removed prefix are integral at that prime and a unique maximal summand could not sum to an integral value.

Partition indices \(j\ge7\) into three groups \(T_1,T_2,T_3\) such that the geometric capacity in each is \((2/3)^7\). This is possible on the infinite sequence by putting each next weight into the group with largest remaining capacity. Before a weight \(w=(2/3)^j\) is placed the remaining capacities sum to \(3w\), so the largest is at least \(w\). Restrict the assignment to existing indices. Use the symbols \(7,8,9\) for these three groups in the table below, with \(3,4,5,6\) still singletons. Missing vertices can be ignored.

### Two ways to spend the first digit

An A row with indices \(I\) discloses the roots on \(J=\{2\}\cup I\). A B row discloses \(J=\{1,2\}\cup I\). Put
\[
 l_J=\log_\ell\operatorname{lcm}_{j\in J}b_j,\quad
 h_J=\sum_{r\mid b_0}\big(v_r(b_0)-\max_{j\notin J\cup\{0\}}v_r(b_j)\big)_+\log_\ell r,
 \quad K_J=l_{J\cup\{0\}}-2h_J.
\]
An empty maximum is 0. The base-\(\ell\) cost of specifying the special triple is at most
\[
               \max(l_J,K_J-\mathbf1_{\mathrm B})+o(1).               \tag{3}
\]

Indeed, pay \(l_J\) for the lcm and specify the disclosed factors as divisors at subpower cost. For this last assertion, use the standard divisor bound on a fixed number of leading indices and the geometric range bound \(\ell^{3x(2/3)^t+o(1)}\) on the product beyond index \(t-1\). Then let the fixed \(t\) tend to infinity. Specify
\[
 d=\gcd\big(b_0,\operatorname{lcm}_{j\in J} b_j\big),\qquad
 H=\ell^{h_J}
\]
as divisors of that lcm, since \(H\mid d\) by the repeated maximum. Exactly as in S2, two candidates have congruent squares of \(b_0/d\) modulo \(H^2\). At a prime \(r\mid H\) write \(v=v_r(d)=v_r(b_0)\) and \(t=v-v_r(H)\). In the difference of the sums all of \(J\) cancels, and outside \(J\cup\{0\}\) the valuation is at least \(-2t\). Thus the squares of the stripped units agree modulo \(r^{2(v-t)}\). The number of classes for \(b_0/d\) modulo \(H^2\) is \(\ell^{o(1)}\).

For B, (2) also gives at most two classes of \(b_0/d\) modulo \(\ell\), coprime to the previous modulus. For A we wait until \(b_0\) is disclosed, then (2) gives at most two classes for \(a_1\) modulo \(\ell\), hence at most two values because \(2x/3-1<1\). The range exponent of \(b_0/d\) is \(l_{J\cup\{0\}}-l_J\). This proves (3). All costs can be evaluated in dyadic boxes for the finitely many lcms and the integers \(H\), together with the row choice, word length, removed parts and prefix. There are \(\ell^{o(1)}\) possible records. The successful row may depend on the word.

### The weighted inequalities

Use all the rows in this table. Each row with a free index is used once per indicated choice, with the weight in the last column each time.

| Type | \(I\) | Weight |
|---|---|---:|
| A | \(\{3\}\) | 6 |
| A | \(\{4,5\}\) | 3 |
| A | \(\{4,6,i\}\), \(7\le i\le9\) | 1 |
| A | \(\{5,6,i,j\}\), \(7\le i<j\le9\) | 1 |
| B | \(\varnothing\) | 8 |
| B | \(\{i\}\), \(7\le i\le9\) | 4 |

All \(l_J\) are at most \(28231/28661+o(1)\) even at \(x=x_*\), by summing the geometric capacities of their vertices. With the indicated weights \(w_J\),
\[
 \sum_J w_J K_J\ \le\ 9u_0+12u_1+23u_2+
              14\sum_{i=3}^6u_i+12\sum_{i\ge7}u_i.                      \tag{4}
\]
Here is a layer proof. For a prime \(r\) and exponent level \(k\ge1\) mark the vertices with \(v_r(b_i)\ge k\). At least two are marked on any occupied layer. A group may contain more than one mark and those repetitions count separately on the right. The total row weight is 35, the B weight is 20, each singleton \(3,4,5,6\) belongs to rows of weight 6 and each group to rows of weight 7.

* With vertex 0 marked the left side, in units of \(\log_\ell r\), is 35 minus twice the weight of rows containing every other mark. One additional mark gives covering weight \(20,35,6,7\) for vertex 1, vertex 2, a singleton or a group respectively. Each yields (4). Three or more additional marks make the right side at least \(9+3\cdot12\). With exactly two additional marks only the case of both coefficients 12 needs checking. They then occur together in some row of weight at least one, including when the marks are in different groups.
* Without vertex 0 the left side counts the weight of rows touching any mark. With a mark on vertex 2, the right side is at least \(23+12\). With neither 1 nor 2 marked use the individual incidence bounds 6 and 7. With 1 marked but not 2, two or more additional marks suffice by \(12+2\cdot12>35\). One additional singleton gives weight \(20+6=26\), while one group gives \(20+3=23\). These are at most \(12+14\) and \(12+12\) respectively.

The right side of (4) is at most
\[
            \frac{28661}{729}x-44+o(1).
\]
If every \(K_J-\mathbf1_{\mathrm B}\) were at least \(1-\delta\), the left side would be at least \(55-35\delta\), impossible for sufficiently small fixed \(\delta>0\) because \(99\cdot729=72171\). Equations (2) and (3) now prove (1).

### Consequences and limitations

The [positive proportion argument](repo-latest/docs/PRIME_SLICE.md) on the inert progression gives a lower proportion \(\frac12\log(1/\gamma)\) of all reduced admissible inputs with \(q\le Q\) having \(N>Q^\xi\), for \(\max(1/2,\xi/x_*)<\gamma<1\). As before these inputs may be nonterminating.

For a fixed-margin window, one can also cut the word at its largest \(\ell\)-multiple \(B_\ell\), with unrestricted later roots. Interpret the symbols above relative to this cut. In defining \(h_J\), include all later roots in the maximum outside \(J\cup\{0\}\). Formula (3) is unchanged, because their prime valuations are now included and they do not affect (2). If
\[
 \rho=\log_\ell\gcd\left(\operatorname{lcm}(b_0,b_1,b_2),
                   \operatorname{lcm}_{\text{later }j}n_j\right),
\]
the right side of (4) need only be increased by \(35\rho\). At a layer touching a special vertex and the later tail the left side is at most 35. Layers with no special vertex satisfy (4) even without repetition, by the individual incidence bounds. Other layers keep the full argument. Thus for \(B_\ell\le\ell^x\) and \(35\rho\le99-(28661/729)x-\varepsilon\) with fixed \(\varepsilon>0\), the same power saving follows. For smaller \(x<5/2\) one may use the direct argument with the actual capacities whenever three multiples are possible. If \(x<9/4\) no such large-prime pattern occurs. The fixed margin keeps the initial prefix bounded independently of the final root.

This last restriction permits arbitrarily long later words but does not control cases of large overlap or late \(B_\ell\). In particular it does not establish a summable bound in the late bins.

## 2. Three exact terminal terms on a shifted grid

Here is a separate saving for short stops. The proof uses no assumption on the order of selection except for arranging the three terms by size. In particular it applies to a terminal suffix with forbidden roots. The initial rational shift can depend on the denominator.

**Theorem.** Fix \(C>0\). Uniformly for rational \(r\) whose numerator in absolute value and positive denominator are at most \(b^C\), the number of integers \(a\) for which
\[
          \frac ab-r=\frac1{n^2}+\frac1{m^2}+\frac1{l^2},
                     \qquad 1\le n\le m\le l                              \tag{5}
\]
is at most \(b^{33/100+o_C(1)}\). Repetition of roots is allowed. The corresponding bound with at most two terms is \(b^{o_C(1)}\). For three greedy terms the direct checkpoint bound from a positive unit return at the second step gives exponent \(1/3\).

We use \(H=b^{1/3}\) and the standard divisor estimate throughout. A fixed set of primes dividing a nonzero integer of size \(H^{O_C(1)}\) supports only \(H^{o_C(1)}\) integers of size \(H^{O_C(1)}\), uniformly in that set. Indeed it has \(o(\log H)\) elements by the factorial lower bound on a product of distinct primes, and the total exponent is \(O_C(\log H)\). Use stars and bars. In (5) all three roots are polynomially bounded in \(H\). First the positive difference is at least \(1/(b\operatorname{den}r)\), and the same reasoning after removing each successive term proves the assertion for the remaining roots.

For the two-term version, put \(B=b\operatorname{den}r\). In a sum of two reciprocal squares, all primes outside \(B\) have equal exponents in the two roots, since otherwise the unique maximal exponent cannot cancel. Write the roots as \(cu,cv\), where \(u,v\) are supported on \(B\) and \((c,B)=1\). Now \(c^2\mid u^2+v^2\), so there are subpower many possibilities for the roots and for \(a\). For one term its squared root divides \(B\).

### Preliminary ranges

For three terms, \(n\le H^{0.99}\) gives \(H^{0.99+o(1)}\) choices of \(a\) by the two-term result with shift \(r+1/n^2\). If \(n>H^{1.005}\) then \(0<a-br\le3b/n^2\) gives \(O(H^{0.99})\) choices. From now on \(H^{0.99}<n\le H^{1.005}\). We count factorizations or use the two-term estimate at fixed \(n\).

For \(m>H^{1.538}\) one has
\[
                 0<a-br-b/n^2\le 2H^{-0.076}.
\]
To count such \(n\), write the admissible ones in increasing order and separate those with no successor within \(H^{0.015}\). There are \(O(H^{0.99})\) of the latter. For a fixed positive gap \(h\le H^{0.015}\), the difference \(f_h(t)=b/t^2-b/(t+h)^2\) at \(t=n\) must be within \(2H^{-0.076}\) of an integer. In range, \(0<f_h\ll hH^{0.03}\) and \(-f'_h\gg hH^{-1.02}\). Each of \(O(hH^{0.03})\) integers therefore accounts for \(O(1+H^{0.944}/h)\) possible \(n\)'s. Summing over gaps gives \(O(H^{0.989})\), sufficient by the two-term estimate.

### A triangle of common factors

Outside \(B\), the highest prime exponent occurs at least twice. Put the minimum exponent into a common factor \(c\), and the excess shared by exactly two roots into their pair factor. Thus
\[
       n=s_2 cXY,\qquad m=s_1 cXZ,\qquad l=s_0 cYZ,
\]
where \(s_i\) are supported on \(B\), while \(c,X,Y,Z\) are coprime to \(B\) and \(X,Y,Z\) are pairwise coprime. Multiplication of (5) by \(B c^2X^2Y^2Z^2(s_0s_1s_2)^2\) gives
\[
 X^2\mid s_1^2 Z^2+s_2^2Y^2,\quad
 Y^2\mid s_0^2 Z^2+s_2^2X^2,\quad
 Z^2\mid s_0^2 Y^2+s_1^2X^2.                                  \tag{6}
\]
For each choice of \(s_i,X,Y,Z\), the product \(P=c^2(a-br)\) is determined. Equivalently \(c^2\) divides a known positive integer after clearing denominators in (5), since \(c\) is coprime to \(B\) and all the \(s_i\). Even if \(c\) meets \(XYZ\), multiplying through by all the above factors shows this divisibility. Thus the choices of \(a\) cost only a further subpower. Given \(X,Y\) alone one can recover \(Z\) at subpower cost by (6). We discard \(XY\le H^{0.99}\) at cost \(H^{0.99+o(1)}\), leaving only the larger products.

We record the following useful estimate. In dyadic boxes of upper endpoints \(X_*,Y_*,Z_*\), the triples (6) have count
\[
             \ll H^{o(1)}\big(Y_*+\sqrt{X_*Z_*}\big).                  \tag{7}
\]
Fix \(Y\). The middle congruence gives \(Z\equiv v X\pmod{Y^2}\) for at most \(H^{o(1)}\) classes of \(v\), since all coefficients and stripped variables are units, with at most four roots at a power of 2. If \(L=Y\sqrt{X_*/Z_*}\ge1\), use pigeonholing of multiples of \(v/Y^2\) to find \(1\le d\le\lfloor L\rfloor\), \(u=dv-eY^2\) with \(|u|\le 2Y^2/L\). Then
\[
              dZ=uX+kY^2,\qquad |k|\ll \sqrt{X_*Z_*}/Y.
\]
By the third congruence in (6), multiplying by \(u^2\) and reducing modulo \(Z\) gives
\[
                     Z\mid s_0^2u^2+s_1^2 k^2Y^2.
\]
This integer is positive because \(u=k=0\) would imply \(dZ=0\). Recover \(Z\) by divisors, then \(X\) by the first congruence in (6). If \(L<1\), specifying \(X\) costs at most \(X_*<\sqrt{X_*Z_*}/Y\), after which the third congruence suffices. Summing over \(Y\) proves (7).

For \(Y\le H^{0.99}\), use \(XZ\le H^{1.538}\) and (7), with dyadic boxes. The cost is \(H^{0.99+o(1)}\). In the remaining case, \(cX\le n/Y\le H^{0.015}\). This bound on the product will allow us to hold both factors fixed.

**Related graph estimate.** The same proof with each squared modulus in (6) replaced by its first power gives \(H^{o(1)}(Y_*+\sqrt{X_*Y_*Z_*})\), by choosing \(L=\sqrt{Y X_*/Z_*}\) and obtaining \(Z\mid s_0^2u^2+s_1^2 k^2\). Pivoting at the smallest label saves at least half the total logarithmic weight of an isolated triangle, even with first-power moduli. This applies after all other incident factors are fixed and coprime to the three labels. A whole graph need not decompose into isolated triangles.

### The surface when \(Y>H^{0.99}\)

First remove \(Z<H^{0.975}\). Specifying \(X,Z\) then costs at most \(H^{0.99+o(1)}\), and the second congruence of (6) recovers \(Y\) before specifying \(c\). Now fix \(s_i,c,X\), at total cost at most \(H^{0.015+o(1)}\) by the product bound and the divisor estimate. Use \(a'=a-\lfloor br\rfloor\), \(\theta=br-\lfloor br\rfloor\). Equation (5) becomes
\[
 D Z^2=B_1 Y^2+B_2,\quad
 D=(a'-\theta)(s_2 c X Y)^2-b,\quad
 B_1=bs_2^2/s_1^2,\quad B_2=bs_2^2 X^2/s_0^2.                 \tag{8}
\]
The coefficients are rational of polynomial height and \(B_i>0\). Throughout the proof of (8) we have
\[
  0<a'\le H^{1.0201},\quad 0<Y\le H^{1.005},\quad
  H^{z-0.001}<Z\le H^z,\quad
  0<D\le H^{5.02-2z}
\]
for sufficiently large \(H\), where one may use \(z\) a multiple of \(0.001\) up to \(1.538\). The last bound uses \(D=b n^2(m^{-2}+l^{-2})\le2b n^2/Z^2\).

We next prove two auxiliary estimates, with details to make the dependence on coefficients and on degrees explicit.

#### Auxiliary equation in the plane

All the points \((Y,a')\) in the box just described lie on one nonzero rational polynomial of degree \(O(H^{0.4642})\). If the box is empty this is trivial.

Let \(T=\lceil H^{0.4642}\rceil\), \(w_Y=1.005\), \(w_A=1.0201\), \(e=5.09-2z\). Write \(D_0=a'(s_2cXY)^2-b=D+\theta n^2\). Then \(D_0\) is an integer with \(0<D_0\le H^e\), since \(e\ge 2.014\). This replacement keeps a large denominator of the shift out of the determinant. Consider the polynomials
\[
       Y^i(a')^j D_0^h Z^k,\qquad
       w_Y i+w_A j+eh+zk\le T,\quad (i<2\text{ or } j=0),
                           \quad (h=0\text{ or } k<2) .
\]
They are independent over \(\mathbb Q\) modulo the equation (8). Their leading monomials for total degree with any monomial tiebreaker are distinct \(Y^{i+2h}(a')^{j+h} Z^k\), none divisible by \(Y^2 a' Z^2\), which is the leading monomial of (8). To recover \(h\), take the minimum of the second exponent and half the first exponent rounded down. Thus even a linear combination cannot be a nonzero multiple of (8).

The number of polynomials and the sum of their indicated weights are respectively
\[
 M=\tfrac12 C_0 T^2+O(T),\qquad S=\tfrac13 C_0 T^3+O(T^2),\qquad
 C_0=\left(\frac2{w_A}+\frac1{w_Y}\right)\left(\frac1z+\frac2e\right)\ge\left(\frac2{w_A}+\frac1{w_Y}\right)\frac8{5.09}>4.645 .
\]
Count first \(h=0\) and then \(h>0\), with two choices for \(k\) in the latter case. In each part there are two strips \(i=0,1\) and the remaining strip \(j=0, i\ge2\). The counts are the areas of right triangles in two unbounded indices up to a boundary error \(O(T)\), and the weight sum follows by integration of the counting function. The inequality uses \(2z+e=5.09\).

If no auxiliary relation exists on the given points, some square determinant \(\Delta\) of the evaluations of all \(M\) polynomials is nonzero. Its real absolute value is at most \(M! H^S\).

We supply the determinant estimate to specify the normalization. Discard primes dividing 2 or any numerator or denominator of the nonzero coefficients in (8), also those dividing \(b s_2 c X\). Their product is polynomial in \(H\). At every remaining prime \(p\), there are at most \(p^2+4p\) residue classes of triples on (8), all smooth. When \(YZ\ne0\) the equation is linear in \(a'\) with nonzero coefficient. At \(Y=0\) it gives \(-bZ^2=B_2\) with nonvanishing derivative in \(Z\). At \(Z=0\) it gives \(B_1Y^2+B_2=0\) with nonvanishing derivative in \(Y\).

For \(q\) rows in a single such class, any minor on those rows is divisible by \(p^{E(q)}\), where \(E(q)\) is the sum of the \(q\) smallest total degrees of monomials in two variables with multiplicity. To see this, fix one point in the class. Solve the equation around it for a coordinate with unit derivative as a power series over \(\mathbb Z_p\) in the two other coordinate differences. The series is obtained successively in each total degree by division by the unit derivative. It converges on the class and gives the correct coordinate by uniqueness of a root modulo each higher power of \(p\) with fixed residue. Expand every column in these two differences, both divisible by \(p\). Multilinearity kills determinants containing any repeated monomial. Truncation to any fixed precision justifies the expansion. The monomial count gives \(E(q)=(2\sqrt2/3)q^{3/2}+O(q)\).

Expanding by classes and using convexity yields
\[
 v_p(\Delta)\ge\frac{2\sqrt2}3\frac{M^{3/2}}p
                        -O(M+M^{3/2}/p^2).
\]
Summing with weights \(\log p\) up to \(T\) gives
\[
 \log|\Delta|\ge \frac{2\sqrt2}3M^{3/2}(\log T-o(\log H)).
\]
For the prime sums, \(\sum_{p\le T}\log p=O(T)\) follows from the central binomial coefficient. Taking logarithms in \(\lfloor T\rfloor!\) gives \(\sum_{p\le T}(\log p)/p=\log T+O(1)\), since higher powers contribute \(O(T)\). The excluded primes cost \(O_C(\log\log H)\) by separating at \(\log H\). Comparing the two determinant bounds would give \(0.4642\sqrt{C_0}\le1+o(1)\), impossible.

The resulting nonzero relation has degree \(O(T)\). Over \(\mathbb Q(Y,a')\), the quotient \((B_1Y^2+B_2)/D\) is a nonsquare, since it has a simple pole in \(a'\). The two coefficients of (8) as a polynomial in \(Z\) are coprime in \(\mathbb Q[Y,a']\). Thus (8) is irreducible and the auxiliary relation is nonzero in its function field. Substitute \(Z^2=(B_1Y^2+B_2)/D\), clear denominators and multiply the resulting linear form in \(Z\) by its conjugate. Clearing the remaining denominator gives a nonzero polynomial in \(Y,a'\) of degree \(O(T)\) vanishing on all these points, since \(D>0\) there.

#### A plane point bound uniform in the degree

For clarity we give the elementary real determinant estimate we use. For a nonzero polynomial of degree \(d\) in two variables, the integral points on its nonlinear irreducible components in a square \([0,L]^2\), \(L\ge2\), number at most
\[
            O\big((d L^{0.5001}+d^2 L^{0.025})\log(2L)\big).              \tag{9}
\]
The constant is absolute. The distinction between \(d^2\) and a larger power is relevant. We detail the uniformity argument.

For the plane intersections below, the following elementary version of Bézout suffices. Coprime plane polynomials of positive degrees \(f,g\) have at most \(2fg\) common points. Indeed the resultant in one coordinate is nonzero after a generic linear change, by the Sylvester matrix criterion over the rational function field in the other coordinate. Its degree is at most \(2fg\) by the determinant expansion. This first shows finiteness, as neither polynomial can share a vertical line with the other. Choose the projection separating the finitely many intersection points for the stated bound. For a fixed vertical projection, the order of the resultant at \(x_0\) is at least the degree of any common factor of the two specializations in \(y\). All rows of the specialized Sylvester matrix represent polynomials divisible by this common factor, so the rank drops by at least that degree. Constant row operations then exhibit at least that many factors of \(x-x_0\) in the determinant.

Take a complex irreducible factor \(F\) of degree \(f\ge2\). If it is not real up to scaling, intersect it with its conjugate at cost \(O(f^2)\) real points. Otherwise normalize the coordinates by \(L\), so the square is the unit square. Choose a system of \(M_1\) monomials of bounded degree with sum of degrees \(S_1\), independent modulo \(F\), with
\[
              \lambda=\frac{2S_1}{M_1(M_1-1)} .
\]
For \(f>128\) use all monomials through degree 128, giving \(\lambda=8/(3\cdot131)<0.025\). For each of the finitely many smaller degrees use the monomials through a sufficiently large fixed degree \(R\) not divisible by the leading monomial of \(F\) in a graded order. They are independent. Their number is \(fR+O_f(1)\) and the sum of degrees is \(fR^2/2+O_f(R)\), by subtracting the multiples of the leading monomial. Thus \(\lambda\le0.5001\) is possible for every \(2\le f\le128\). The chosen degrees and the two counts are bounded by absolute constants.

Split the curve into \(O(f^2)\) points and analytic arcs, with all constants allowed to depend on the fixed monomial sizes. On each arc choose one coordinate \(t\) as parameter, with the other a graph \(g(t)\). Arrange that derivatives of \(g\) through order \(M_1+1\) have constant signs or vanish identically, and that all initial Wronskians of the ordered monomials restricted to the graph are nonzero. Here are details of the splitting.

* Cut at the square boundary, at singular points, at zeros of either first partial, and where the tangent has slope \(\pm1\). The latter cuts are optional. The number of exceptional points is \(O(f^2)\) by Bézout. A directional derivative cannot vanish identically on this nonlinear irreducible plane curve in characteristic zero. On the open pieces the implicit function theorem gives graphs over a coordinate, with the coordinate strictly monotone along each piece.
* Repeated implicit differentiation shows that each derivative and each indicated Wronskian is rational with numerator degree \(O(f)\) and denominator a bounded power of the appropriate first partial. A derivative identically zero needs no cuts. No initial Wronskian vanishes identically on a real arc, since the corresponding analytic functions are linearly independent there by Bézout and their independence modulo \(F\). The ordinary Wronskian criterion here follows by successively dividing by a nonvanishing first function on a smaller interval, differentiating the other quotients and inducting. Thus all extra cuts, for either coordinate choice, cost \(O(f^2)\).
* To count incidences with endpoints, for a graph over the first coordinate at an exceptional point \((x_0,y_0)\) let \(m\) be the order of the root \(y_0\) in \(F(x_0,y)\). This polynomial is not identically zero. At most \(2m\) arcs meet the point, by Rolle's theorem on nearby vertical lines since the \(m\)-th derivative is nonzero there. Moreover the sum of \(m-1\) over the exceptional points on that vertical line is at most the order of the resultant of \(F,F_y\) at \(x_0\), by their common specialized factors \((y-y_0)^{m-1}\). Thus the sum of these endpoint bounds is \(O(f^2)\). The other coordinate choice is the same. Every open piece has endpoints among the cuts, since it is bounded and the coordinates are monotone. This proves the asserted arc count.

On each resulting arc, any nonzero linear combination of the \(M_1\) monomials has at most \(M_1-1\) distinct zeros. Indeed divide by the first function and differentiate. The initial Wronskians of the resulting functions are the next initial Wronskians divided by powers of the first function, by elementary column operations. Induct and use Rolle's theorem.

On an interval at distance at least \(\rho\) from the endpoints of the parameter interval, the \(j\)-th derivatives of the monomials are \(O(\rho^{-j})\) for \(0\le j<M_1\). The case \(j=0\) follows from boundedness. For the graph itself and positive \(j\), take \(j\)-th finite differences with step \(\rho/(2j)\) to the side where the absolute \(j\)-th derivative is increasing. Its monotonicity and fixed sign, and the fact that the graph lies in \([0,1]\), give this bound. The product rule gives the monomial claim.

For \(M_1\) distinct parameter values on a subinterval of length \(h\) there, the absolute evaluation determinant is
\[
                  O\left((h/\rho)^{M_1(M_1-1)/2}\right).
\]
This follows by divided differences in the rows and the derivative bounds. It is nonzero by the zero count, and at scaled integral points is at least \(L^{-S_1}\), by multiplying each column by its power of \(L\). Consequently a subinterval of length \(c\rho L^{-\lambda}\) contains fewer than \(M_1\) such points for a sufficiently small fixed \(c>0\). Divide the parameter interval into dyadic distance bands from the endpoints down to \(1/L\). Each band costs \(O(L^\lambda)\) points, and the last strips of width \(1/L\) contain only boundedly many grid values of the parameter. This gives \(O(f^2 L^\lambda\log(2L))\) per irreducible component. For bounded \(f\), \(f^2\ll f\), and the sum of all component degrees is at most \(d\). This proves (9).

#### Lines and the final exponent

Apply (9) with \(L=H^{1.0201}\), \(d=O(H^{0.4642})\). For a vertical line \(Y\) is fixed, so the two-term bound applies at the fixed \(n\). A horizontal line has just one \(a'\). Any other line containing at least two integral points has equation \(a'=uY+v\), with \(u\ne0\) and rational coefficients of polynomial height by those two points. After substitution in (8), clear all denominators to obtain
\[
                      F_3(Y)Z^2=F_2(Y)
\]
with integral polynomials of polynomial height. The cubic \(F_3\) has nonzero leading coefficient, zero linear coefficient and nonzero constant. The quadratic \(F_2\) is a positive multiple of \(B_1 Y^2+B_2\) and is irreducible over \(\mathbb Q\). It cannot divide the cubic since the linear coefficient would then be nonzero. The nonzero resultant therefore bounds the possibilities for \(F_3(Y)\) to its divisors. The resultant has polynomial height, so each line contributes \(H^{o(1)}\) choices.

Including the cost of \(s_i,c,X\) and the bounded number of boxes for \(Z\), the large-\(Y\) case after removing small \(Z\) costs at most
\[
      H^{0.015+\max(0.4642+1.0201\cdot0.5001,\,0.9284+1.0201\cdot0.025)+o(1)}
                 \le H^{0.9894+o(1)} .
\]
The other cases cost at most \(H^{0.99+o(1)}=b^{33/100+o(1)}\). This proves (5) with the claimed count.

### Absorbing the subpower loss

In fact the three-term count is \(O_C(b^{33/100})\) with no exponent loss. For completeness here is explicit slack. In the preceding proof use \(0.98999,1.00501\) as lower and upper exponents on \(n\), with the same lower threshold \(0.98999\) for \(XY\) and \(Y\). Use \(0.01502\) as the gap exponent and the upper exponent of \(cX\), and discard \(Z<H^{0.97497}\) in the large-\(Y\) case. The high \(n\) range costs \(O(H^{0.98998})\). In the difference estimate use \(0.03003\) and \(1.02004\) for the growth and derivative exponents. The two terms from summation over gaps have exponents at most
\[
  2(0.01502)+0.03003,\qquad 0.01502+0.03003+1.02004-0.076=0.98909 .
\]
Keep \(w_A=1.0201\) since \(3-2(0.98999)=1.02002\), and take \(w_Y=1.00501\). Rounding the \(Z\)-exponent upward in steps of \(0.001\) still starts at \(0.975\). The bounds for \(D,D_0\) retain slack since \(3+2w_Y+0.002<5.02\) and \(2w_Y<2.014\). The lower bound \(8(2/w_A+1/w_Y)/5.09>4.645\) persists. The final surface exponent before the subpower loss is at most \(0.98937201\), and \(0.01502+0.97497=0.98999\). Thus the total is \(H^{0.98999+o_C(1)}\), which implies the asserted uniform constant. A bound only on the denominator of \(r\) suffices, since subtracting \(\lfloor r\rfloor\) from \(r\) translates \(a\) by an integer multiple of \(b\).

## 3. Terminal counts for an arbitrary number of choices

Fix \(L,C\). Allow at most \(L\) initially forbidden roots, even depending on \(a\), and a rational shift \(r\) of height as in Section 2. For positive inputs \(a/b-r\), the number of distinct integral numerators terminating in at most \(k\) least-unused reciprocal-square choices is
\[
 \begin{cases}
       b^{o_C(1)} & (1\le k\le2),\\[2mm]
       b^{1-(67/100)(2/3)^{k-3}+o_{C,L,k}(1)} & (k\ge3\text{ fixed}).
 \end{cases}                                                       \tag{10}
\]
There is also a bound with a constant independent of the time limit,
\[
   \ll_{C,L} b^{1-(67/100)(2/3)^{k-3}}
                              \qquad (k\ge3)                       \tag{11}
\]
uniform in \(k\), for **all integer denominators**. The saving coefficient \(67/100\) improves on \(2/3\) from applying the positive-unit checkpoint one choice earlier. In particular the proportion is \(o(1)\) for \(k\le\log_{3/2}\log b-\omega(1)\). A prescribed finite prefix of the original input is included by putting its sum into \(r\), since a fixed number of polynomially bounded roots gives a polynomial-height shift. A zero already at that prefix adds at most one numerator.

We give details of the uniformity using the threshold choice of [the growing-window proof](GROWING_WINDOW.md). Take \(e_0=33/100\), \(\beta=3/2\), and first count terminations at exactly \(j+3\) choices. Let
\[
   s=(1-e_0)\beta^{-j}\log b,\qquad
   C_L=\sum_{i\ge0}\beta^{-i-1}\log(2i+L+2),\qquad
   \lambda=s-C_L .
\]
Assume \(\lambda\ge1\). In forward order let \(R_0=1\), \(X_i=(i+1)e^{\lambda/2}\sqrt{R_i}\), \(Y_i=\lceil X_i\rceil+L+i\) and \(R_{i+1}=R_iY_i\) for \(0\le i<j\). Thus \(R_{i+1}\ge2R_i\) and
\[
 \log R_{i+1}\le\beta\log R_i+\lambda/2+\log(2i+L+2),\qquad
 R_j\le\exp(s\beta^j-\lambda)=b^{1-e_0}e^{-\lambda}.
\]
At the first root larger than \(Y_i\) the incoming remainder is smaller than \(1/X_i^2\), since among the consecutive roots from \(\lceil X_i\rceil\) to \(Y_i\) at least one is available. The number of earlier words is at most \(R_i\), so the count at this overshoot is at most \(R_i+b e^{-\lambda}/(i+1)^2\). Summing gives \(O(be^{-\lambda})\).

If no overshoot occurs, each of at most \(R_j\) words gives a shift obtained by adding the prefix sum to \(r\). Its denominator is at most \(b^C R_j^2\) and its numerator is at most polynomial in \(b\) since the prefix roots are distinct. Section 2 gives \(O_C(b^{e_0})\) choices at the shifted grid, so all these words together cost \(O_{C,L}(b e^{-s})\). For \(s_*=(1-e_0)\beta^{-(k-3)}\log b\ge C_L+1\), sum over times, using \(\sum_{h\ge0}e^{-s_*\beta^h}\ll e^{-s_*}\). The one- and two-term cases are absorbed since \(b e^{-s_*}\ge b^{e_0}\). If \(s_*<C_L+1\), the trivial bound \(2b+1\) suffices by the sum of the distinct reciprocal squares. This proves (11) and hence (10).

The estimates still leave all later choices uncontrolled when \(k\) passes the transition scale. The earlier [cylinder bounds](repo-latest/docs/CYLINDERS.md) and the estimates here do not preclude eventual termination on each individual rational.

### Verification boundary for Sections 1 through 3

[The replay](experiments/counting/check.py) checks finite layer inequalities, rational exponents and sample arithmetic. Neither the surface determinant argument nor the new asymptotic counting arguments have been checked in Lean. [Counting.lean](proofs/Counting.lean) contains the layer and numerical inequalities for Section 1 and the triangle divisibility used in Section 2. [Terminal.lean](proofs/Terminal.lean) verifies the propagation from a **hypothesis** on the three-choice base case, using the alternative induction of [Uniform.lean](proofs/Uniform.lean). For that statement the numerators lie in \([0,b]\). In a nonempty family whose translated values have common denominator \(B\), the shift has denominator dividing \(bB\), so Section 2 supplies the required base hypothesis on paper, with the entry unit handled by divisors. The initial rational shift in that induction has no numerator restriction.

## 4. An inert-prime count through \(\ell^{127/50}\)

A second pivot in Section 1 gives a further improvement. With the same hypotheses on \(q=\ell m\), the number of reduced inputs in both full windows with final root at most \(\ell^{127/50}\) is
\[
                         \ll_C q\ell^{-1/1000+o(1)}.                 \tag{12}
\]
In particular, on the prime slice of the question,
\[
  \sum_{j\ge0,\ j+1\le(31/150)\log_2\ell} E_\ell(j)
                      \ll \ell^{999/1000+o(1)} .
\]
The upper end of each included bin is at most \(\ell^{127/50}\). The power saving at this cutoff uses the finite certificate below. Section 1 has a shorter hand proof at its own exponent.

Set \(x=127/50\) and \(B=999/1000\). Retain the setup from Section 1, including the three groups of indices at least 7. The inequalities \(8x/27<1\) and \(2x/3-1<1\) still hold, so (2) and the two ways to use its first digit are unchanged.

### Layers and two successive pivots

Use the ten symbols \(0,1,\ldots,9\). The support \(M\) of a valuation layer is the set of its marked symbols, with a group marked as soon as one of its members is marked. Every occupied layer has at least two marked vertices before grouping. There are 1,016 allowed nonempty masks after grouping, since a singleton mark must be one of \(7,8,9\). Let \(w_M\ge0\) be the total weight of layers with that mask, each layer for prime \(r\) having weight \(\log_\ell r\). Define
\[
 L(J)=\sum_{M\cap J\ne\varnothing} w_M,\qquad
 g_i=(2/3)^{\min(i,7)} .
\]
Thus \(L(J)\) is the log lcm of the stripped roots in \(J\), and for any limit of these weights
\[
                  L(\{i\})\le g_i x-\mathbf1_{i<3}.              \tag{13}
\]
This uses the geometric capacity for a whole group.

For \(i\in\{0,1,3,4,5,6\}\) outside \(J\), set
\[
 D(i,J)= L(J\cup\{i\})-L(J)-
              2\sum_{i\in M\subseteq J\cup\{i\}}w_M.
\]
Once the roots of \(J\) are known, the cost exponent for root \(i\) is at most \((D(i,J))_++o(1)\). In fact the last sum is the log of the integer \(H\) in the proof of (3) with \(i\) replacing 0. That same proof specifies the gcd with the known lcm, obtains classes for the stripped quotient modulo \(H^2\), and pays for its remaining range. Only singleton vertices are used as pivots. When \(i=0\) and both 1 and 2 are known we may additionally subtract 1 **before** taking the positive part. When 1 is missing but 2 is known, after obtaining 0 we recover 1 from (2) at bounded cost. A second use of the gcd argument after a first pivot is legitimate because the entire first pivot root has already been recovered. All dyadic sizes needed in these steps cost \(\ell^{o(1)}\) possibilities. For example one can record a dyadic box for the integer product from each mask, the lcms, the gcds and the moduli used in the chosen order.

Take any initial set \(J\) containing 2 but omitting 0. The direct order of Section 1 costs
\[
             L(J)+\big(D(0,J)-\mathbf1_{1\in J}\big)_+ .         \tag{14}
\]
For any \(u\in\{1,3,4,5,6\}\setminus J\), another order first buys the lcm on \(J\), then uses \(u\), then 0. With \(J'=J\cup\{u\}\) the cost is at most
\[
       L(J)+\big(D(u,J)\big)_+
                     +\big(D(0,J')-\mathbf1_{1\in J'}\big)_+.       \tag{15}
\]
In (14) and (15) subpower costs are suppressed. The order choice can depend on the actual word.

### Finite certificate and its replay

The [tree](experiments/counting/sequential.json) and its [exact verifier](experiments/counting/sequential.py) prove that under (13), some cost in (14) or (15) is less than \(B\). Run `python3 experiments/counting/sequential.py` with assertions enabled. Here is the proof checked by that replay.

Suppose every cost is at least \(B\). The first ten rows are (13) in increasing index, multiplied by the denominator of \(g_i\). Use the 45 direct choices with \(\sum_{i\in J}(g_i x-\mathbf1_{i<3})< B\). Their maximum such capacity is \(53783/54675\), and hence each forces
\[
           -L(J)-D(0,J)\le -B-\mathbf1_{1\in J}.
\]
These are rows 10 through 54. Here and in (15) list all sets \(J\) by increasing binary mask, bit \(i\) having value \(2^i\). In (15) take all 640 choices of \((J,u)\), sorting within each \(J\) by increasing \(u\). Since a sum of two positive parts is the maximum of four sums, at least one of the four inequalities
\[
     -L(J)-a D(u,J)-b D(0,J')\le -B-b\mathbf1_{1\in J'},
                        \qquad a,b\in\{0,1\}
\]
must hold. For order number \(j\) starting at 1 their rows are \(55+4(j-1)+a+2b\).

Each internal node lists an order number followed by its four children, one for each possibility. Each leaf supplies positive integer multipliers on the fixed rows and the rows selected along its own path. The verifier checks that the combined coefficients of all 1,016 variables are nonnegative and the combined right side is strictly negative. This gives a contradiction on each of the 43 leaves, with maximum depth 10. The search for the multipliers used floating-point optimization, and the replay checks them entirely by rational arithmetic.

By compactness and continuity, the bound applies up to \(o(1)\) when the capacity bounds have \(o(1)\) errors. This yields at most \(\ell^{B+o(1)}\) special triples. Combining with (2) gives (12). The [Lean certificate](proofs/Inert.lean) proves incompatibility of the numerical rows over nonnegative real variables, using only the rows and disjunctions needed by the tree. The [exporter](experiments/counting/export_inert.py) translates the rational rows and the certificate into Lean. Interpreting the rows in terms of greedy words and passing to the asymptotic count remain paper arguments.

### Allowing later roots

On a fixed-margin window one may again cut at the largest \(\ell\)-multiple \(B_\ell\), taking \(B_\ell\le\ell^{127/50}\). This time let \(\rho'\) be the base-\(\ell\) log gcd between the lcm of **all** the stripped roots through the cut and the lcm of the unrestricted later roots. In the layer profile omit the layers touching those later roots. The retained layers have the repeated-maximum property and obey (13). In the actual encoding include the later roots in the maximum outside the disclosed set, as in Section 1. Each omitted layer increases the lcm or the newly disclosed range at most once, at the first encounter of that layer, and contributes no modulus-level saving because of the later occurrence. In particular each full order costs at most its reduced-profile bound plus \(\rho'\). The same divisor and CRT argument still works without disclosing a later root. Therefore the bound in (12) becomes \(O_C(q\ell^{-1/1000+\rho_0+o(1)})\) for the union with \(\rho'\le\rho_0<1/1000\) fixed, with the implied constant also depending on the window. This leaves the high-overlap or larger-\(B_\ell\) cases open.
