# An unconditional bound on odd square gaps

**Theorem.** There is an absolute constant bounding the number of odd integers
\(u_i\) in any consecutive run of ordinary greedy steps of the form
\[
 r_i=1/(n_i^2-u_i^2),\qquad n_i,u_i\in\mathbb Z_{>0},\quad
 u_i^2+1<2n_i,\qquad r_{i+1}=r_i-1/n_i^2.
\]
Here \(r_i\) is the incoming remainder, and \(n_i\) is the selected root.
In particular no infinite rational greedy expansion can have eventual
positive integral square gaps \(n_i^2-1/r_i\). Multiplicities count. The
theorem allows arbitrarily long runs of even gap roots.

This is a paper proof. It removes the truncated Vojta hypothesis in the
[earlier surface argument](contrarian/odd-resets.md) by using many successive
integer divisibilities in one polynomial. The last step uses only degrees
of quadratic equations and real growth. No Diophantine conjecture or
classification of exceptional varieties is needed.

## 1. The recurrence in odd gap roots

If another unit remainder follows, then
\[
  1/r_{i+1}=n_i^4/u_i^2-n_i^2
\]
is integral, so \(u_i\mid n_i^2\). Write \(n=n_i,u=u_i,k=n^2/u\).
For large \(n\) the next root is \(m=k-\lfloor u/2\rfloor\). Indeed
its square exceeds \(k^2-uk\) by
\[
  \begin{cases}
    (u/2)^2,&2\mid u,\\
    k+t^2,&u=2t+1.
  \end{cases}
\]
Each excess lies strictly between 0 and \(2m-1\), because \(u^2<2n\)
while \(k>n^{3/2}/\sqrt2\). In particular \(m>n\).

Here are three consequences, including the exceptional gap 1.

* For odd \(u\), put \(h(u)=(u^2-1)/4=t(t+1)\).
  If the next gap is \(z^2\), then
  \(z^2=k+t^2\) and \(m=z^2-h(u)\). If the following remainder
  is also a unit fraction, \(z\mid m^2\), so \(z\mid h(u)^2\).
  For \(u>1\) this implies \(n^2\le u h(u)^4\).
* An interior odd entry \(u=1\) at large \(n\) cannot be reached from
  another odd entry directly, since \(k+t^2\) there is large. It must
  follow a halving of 2, so \(n\) is odd. Indeed its predecessor root
  \(N\) is even and \(n=N^2/2-1\). The next root and gap root are
  \(n^2,n\). Write \(n=2s+1\). The next gap is
  \(n^3+s^2=(s+1)(8s^2+5s+1)\) and must divide \((s(s+1))^4\)
  if the run persists. Thus \(f=8s^2+5s+1\), coprime to \(s\),
  divides \((s+1)^3\). Since \(f\equiv4\pmod{s+1}\), this gives
  \(f\mid64\), impossible for \(s\ge3\).
* An interior stretch of two or more halvings is impossible. If the
  last two halve \(4v,2v\) before an odd \(v>1\), the root for \(4v\)
  exceeds \(8v^2\), the next exceeds \(14v^3\), and the root for
  \(v\) exceeds \(97v^5\), contradicting the first bullet.
  The second bullet handles \(v=1\).

The [Lean proof](UnitRuns.lean) covers this departure phenomenon even if the gap immediately following an odd one need not be a square.

Suppose the theorem fails. Take longer runs and center them at odd
entries with the number of odd entries on **both** sides tending to
infinity. For any fixed offset from the center, the selected root tends
to infinity by strict increase. The three bullets apply throughout
each fixed window for all sufficiently late members of the sequence.
Hence every fixed odd gap root tends to infinity, and each pair of
successive odd entries has zero or one intervening halving.
Pass to a diagonal subsequence on which all these counts eventually
stabilize at every fixed offset.

Write \(U_j\) for the odd gap roots indexed by \(j\in\mathbb Z\),
and \(a_j\in\{0,1\}\) for the halving count between \(U_j\) and
\(U_{j+1}\). All identities on these moving blocks are understood for
sufficiently late members at each fixed index. For
\((u,v,w)=(U_j,U_{j+1},U_{j+2})\) put \(a=a_j,b=a_{j+1}\). We have
\[
 w\mid(v^2-1)^2,\quad
 A_0=v^2-h(u),\quad A_1=4v^2-h(u),\quad B=A_1^2-2v^2,
\]
and exactly the equation appropriate to \(a\),
\[
 \begin{aligned}
 a=0:&\qquad A_0^2+v(v-1)^2/4=v(2^bw)^2,\\
 a=1:&\qquad B^2+v^3(v-1)^2=4v^3(2^bw)^2.
 \end{aligned}                                                     \tag{1}
\]
In fact the root for \(v\) is \(A_0\) or \(B/(2v)\), respectively.
Also \((2^a v)^2\ge n^2/u>u^3/4\), so \(u=o(v)\).
In (1) the dominant left terms are therefore \(v^4\) and \(256v^8\).
In particular
\[
    \frac{\log U_{j+2}}{\log U_{j+1}}\longrightarrow
         \frac{3+2a_j}{2}.                                      \tag{2}
\]

## 2. No fixed relation at the center

We explain explicitly how to interpret the moving sequences algebraically.
For every polynomial over \(\mathbb Q\) in finitely many offsets, take
a diagonal subsequence deciding eventual zero or eventual nonzero.
This makes eventual identities a prime ideal. Work in the fraction field
\(F\) of the resulting ring, using the same symbols \(U_j\).
Rational expressions in \(F\) have well-defined rational evaluations
eventually. Write \(V=U_1\). The log of each fixed coordinate is
comparable with \(\log V\) by (2). Thus every nonzero polynomial
evaluation is an integer divided by a fixed denominator and is at most
a fixed power of \(V\) in absolute value. The same bounds by powers
above and below hold for nonzero rational functions. Pass diagonally
again to make
\[
        d(f)=\lim\frac{\log |f|}{\log V}\quad (0\ne f\in F)
\]
exist. This degree adds on products. In a nontrivial sum equal to zero,
the maximum degree must occur at least twice. The degree group on
\(\mathbb Q(V)\) is \(\mathbb Z\), since \(V\) tends to infinity.

**Claim.** \(U_0,V\) are algebraically independent in \(F\).
Otherwise \(K=\mathbb Q(U_0,V)\) has finite degree \(D_0\) over
\(\mathbb Q(V)\). There can be at most \(D_0\) distinct degrees modulo
\(\mathbb Z\) in \(K^\times\), since functions of distinct degrees modulo
\(\mathbb Z\) are linearly independent over \(\mathbb Q(V)\).

On adjoining elements of degree at most two, twice the degree value
of each nonzero element lies in the previous degree group. Indeed
compare two maximal terms of its linear or quadratic equation.
Equation (1) recovers each preceding \(u\) from \(v,w\) using at
most three square roots, solving first for \(B\) when needed, then
for \(A_a\), then for \(u\). These are elements of \(F\) itself.
Consequently \(2^{3r}d(U_{1-r})\) belongs to the degree group of
\(K\) for every \(r\ge1\). By (2) its denominator in lowest terms
is a product of \(r\) odd factors, each 3 or 5. Its multiples give
at least \(3^r\) distinct residues modulo \(\mathbb Z\), a contradiction.
This proves the claim.

[ValueGroup.lean](ValueGroup.lean) verifies independence from distinct
degree classes, the quadratic descent and the final finite-extension
contradiction once the degree function and the stated backward elements
are given.

## 3. A polynomial using 32 transitions

Put \(l=32\), \(b_* = \sum_{j=0}^{l-1}a_j\), and
\[
    G=\frac{3^{l-b_*}5^{b_*}}{2^l},\qquad D=\lfloor 8G\rfloor.
\]
By (2), \(d(U_{l+1})=G\). Consider in the rational polynomial ring on
\(X_0,\ldots,X_{l+1}\) the list
\[
 X_0^i X_1^j\prod_{s=2}^{l+1} X_s^{\epsilon_s},\qquad
 0\le i,j<D,\quad \epsilon_s\in\{0,1\}.                        \tag{3}
\]

**Independence after evaluation.** The list evaluated at the \(U_s\)
is linearly independent over \(\mathbb Q\) in \(F\).
Here we use a *different* degree function, starting with ordinary rational
function degree in \(V\) over \(\mathbb Q(U_0)\), allowed by the claim.
It gives \(U_0,V\) degrees 0,1. Suppose the current last pair \(u,v\)
has strictly increasing degrees, and all degrees so far are multiples
of \(2^{-j}\), with the degree of \(v\) an odd multiple of \(2^{-j}\).
Solving (1) for \(w^2\) gives degree \((3+2a_j)d'(v)\) in this new
degree \(d'\). Indeed the same leading terms dominate as before.
This is not twice any degree in the current group, so the indicated
element cannot be a square. Adjoining \(w\) doubles the field degree.
Extend the degree by
\[
 d'(f+gw)=\max\{d'(f),d'(g)+d'(w^2)/2\},
\]
omitting zero entries. This works because the two values are in
distinct cosets, so a product has a unique leading product whose
degree cannot cancel. The triangle inequality follows directly.
Thus the induction continues with \(j+1\). The squarefree monomials
in the new elements form a basis over \(\mathbb Q(U_0,V)\).
This proves the independence of (3).

**Divisibility constraint.** Take the polynomial ring over \(\mathbb Q\)
modulo the \(l\) equations (1) on consecutive triples of variables, and
the two additional equations
\[
          X_{l+1}^{20}=0,\qquad (X_l^2-1)^{40}=0.                 \tag{4}
\]
Its dimension over \(\mathbb Q\) is at most
\[
              1600\cdot4^l 2^{b_*}.                              \tag{5}
\]
Indeed the last two variables alone have a spanning set of
\(20\cdot80\) monomials. Each preceding variable satisfies an equation
with nonzero constant leading coefficient of degree 4 or 8 in that
variable. Ordinary division, in order from \(X_0\) to \(X_{l-1}\)
and then in the last pair, gives the stated spanning bound.

The list (3) has \(D^2 2^l\) elements, strictly exceeding (5).
For instance \(D\ge7G\) and
\[
  \frac{49G^2 2^l}{1600\cdot4^l 2^{b_*}}
   =\frac{49}{1600}\left(\frac98\right)^l
      \left(\frac{25}{18}\right)^{b_*}>1 .
\]
There is a nonzero rational linear combination of (3) zero in this
quotient. Clear the denominators in the combination **and** in an ideal
membership expression, giving a fixed integral polynomial \(P\)
with nonzero coefficient vector. At our actual integer specializations
the equations (1) vanish and both generators in (4) are divisible by
\(U_{l+1}^{20}\), since \(U_{l+1}\mid(U_l^2-1)^2\). It follows that
\[
                    U_{l+1}^{20}\mid P(U_0,\ldots,U_{l+1}).
\]
This use of (4) imposes a divisibility on the evaluation. It does not
assert that the last two equations vanish at the integer points.

**Size contradiction.** Return to the real degree \(d\) of Section 2.
Both initial variables have degree at most one. By (2) the sum of
degrees of the last \(l\) variables is at most \(3G\), by the geometric
series with ratio \(2/3\). Each monomial (3) thus has degree at most
\(2D+3G\le19G\). By independence, \(P(U)\) is eventually nonzero.
Its divisibility forces degree at least \(20G\), a contradiction.

This proves the theorem. The length 32 applies to the forward polynomial
calculation inside a hypothetical sequence with arbitrarily many earlier
odd entries. **It is not a bound of 32 on an actual run.**

[PolynomialGap.lean](PolynomialGap.lean) verifies the dimension and
budget comparisons, and the contradiction from a fixed matrix of
congruences with the required height and independence properties.
Constructing that matrix from polynomial division and proving these
properties for the blocks are paper steps.

## Consequence and limit

An infinite run cannot eventually consist solely of even gap roots,
since each would have to halve at the next step. The theorem rules out
the other possibility of infinitely many odd gap roots in one run.
The calculation uses the square-gap hypothesis both for the finite
quadratic extensions in (1) and for the integral divisibility in (4).
For arbitrary rational remainders those two inputs to the proof are
missing. Exiting this class is compatible with termination as well as
with nontermination.
