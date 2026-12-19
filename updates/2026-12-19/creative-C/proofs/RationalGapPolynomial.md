# Rational square gaps with slowly growing denominators

**Theorem.** There exist absolute constants \(\delta>0\) and \(L<\infty\)
with the following property. Take a consecutive block of positive
ordinary greedy steps. Write \(r_i\) for the incoming remainder,
\(n_i=\lceil r_i^{-1/2}\rceil\) and \(r_{i+1}=r_i-n_i^{-2}\).
Suppose throughout the block
\[
  n_i^2-1/r_i=d_i^2,\qquad d_i=p_i/q_i>0,\qquad
  (p_i,q_i)=1,\qquad q_i\le n_i^\delta
\]
with positive integers \(p_i,q_i\). At most \(L\) transitions within
the block have \(d_{i+1}\ne d_i/2\). There is no bound here on
the number of halvings.

In particular an infinite ordinary expansion cannot eventually stay in
this class. The identities
\[
  n_i^2\frac{r_{i+1}}{r_i}=d_i^2,\qquad
  r_i=\frac{q_i^2}{n_i^2q_i^2-p_i^2}
\]
show the interpretation. For an infinite trajectory eventually in a
single rational square class, the reduced numerator must exceed
\(n_i^{2\delta}\) infinitely often. Nothing here forces a trajectory
into a single square class.

This is an unconditional paper argument extending [the integral case](OddGapPolynomial.md).
[The Lean file](RationalGap.lean) verifies the local algebra and divisibilities.
The limiting argument uses moving coefficients and is not formalized.

## 1. Local arithmetic

Suppose the theorem fails. Choose blocks with \(\delta\to0\) and
unboundedly many nonhalving transitions. Center them at nonhalvings
with arbitrarily many nonhalvings on both sides. We may restrict to
roots at least 5, where roots strictly increase. For the application to
the upstream greedy algorithm the roots are distinct. More generally
for ordinary dynamics any small roots at the beginning can be discarded
here. Indeed, for bounded \(n\) the bound on \(q\) gives only finitely
many possible \(d\), and \(r\) strictly decreases.
Thus the roots tend to infinity at every fixed offset in the list of
nonhalvings and at bounded ordinary distances from those offsets.

Use unprimed, primed and doubly primed letters for consecutive steps,
writing \(n,m\) for the first two selected roots. Set
\[
   k=n^2/d,\qquad c=d+2m-2k,\qquad C=q q' c.
\]
Then
\[
  1/r'=k^2-n^2,\quad d'^2=m^2+n^2-k^2
     =ck+((d-c)/2)^2=cm+(d^2-c^2)/4.                      \tag{1}
\]
In particular the denominator of \(k\) is \(q'\), since the denominators
of \(k^2\) and \(d'^2\) coincide. Hence \(C\) is an integer,
\(p\mid q'n^2\) and \(p'\mid q''m^2\). Clearing (1) gives
\[
  4C m q q'=4p'^2 q^2-p^2q'^2+C^2,
  \qquad p'\mid q''(p^2q'^2-C^2)^2.                      \tag{2}
\]
The divisibility follows by reducing the equality modulo \(p'\),
squaring and multiplying by \(q''\).

Here \(d^2<2n\), \(k>n^{3/2}/\sqrt2\), and
\(n^{3/2}/2 < m\le n^2 q+1\) for large \(n\). Thus logs are comparable
over any fixed number of ordinary steps, and all the corresponding
denominators are \(n^{o(1)}\). Since
\[
  0< k-d/2-\sqrt{k^2-n^2}
   =\frac{d^2}{4(k-d/2+\sqrt{k^2-n^2})}=O(n^{-1/2}),
\]
the ceiling puts \(-O(n^{-1/2})<c<2\). By integrality of \(C\) we have
\(c\ge0\) eventually, with \(c\ge n^{-o(1)}\) whenever positive.
By (1), \(c=0\) is equivalent to halving since \(m-c/4>0\).
In that case
\[
 p^2+2mpq=2n^2q^2,
\]
so coprimality forces \(q=1\) and \(p\) even. Thus all halvings
start with even integers, and no infinite sequence can consist of
halvings alone.

## 2. Spacing the nonhalvings

At a nonhalving we have
\[
  d'=(1+o(1))\sqrt{ck}=n^{1+o(1)}/\sqrt d
      \ \ge\ n^{3/4-o(1)}.
\]
This follows since the remaining term in (1) is \(O(n)\).
If \(d\ne c\), (2) now implies
\[
       n^{1-o(1)}/\sqrt d \le p'\le n^{o(1)}(d^2+4)^2,
       \qquad d\ge n^{2/9-o(1)}.                            \tag{3}
\]

The exception \(d=c\) gives \(d<2\) and \(m=k\).
Its predecessor cannot be a nonhalving by the preceding lower bound on
the output of any nonhalving. Hence \(d\) is integral and equals 1,
and the previous gap root was 2. For the previous selected root \(N\)
this implies \(n=N^2/2-1\), so \(N\) is even and \(n=2s+1\) odd.
Now \(m=n^2\), \(d'=n\), and the next selected root is
\(n^3-s\) by the integer ceiling calculation in the integral case.
Hence
\[
   d''^2=n^3+s^2=(s+1)f,\qquad f=8s^2+5s+1.
\]
In particular \(q''=1\), and \(p''\mid q'''(n^3-s)^2\), so
\(p''\mid q'''(s(s+1))^2\). Squaring and using \((s,f)=1\)
gives \(f\mid(q''')^2(s+1)^3\). As \(f\equiv4\pmod{s+1}\),
also \(f\mid64(q''')^2\), impossible since \(q'''=n^{o(1)}\).

Thus (3) applies at each fixed interior nonhalving. Two immediately
preceding halvings from \(4d\) through \(2d\) would imply
\(n>97d^5\), as in the integral proof. This contradicts (3).
Consequently the number \(a_j\) of halvings from nonhalving index \(j\)
to index \(j+1\) stabilizes on a diagonal subsequence at 0 or 1.
All fixed offsets now have comparable logarithms, including the logs of
their gap roots by (3).

## 3. Coefficients of negligible height

For the rest of the proof indices refer to **nonhalvings only**.
Write the corresponding gap roots as \(U_j=X_j/Q_j\) in lowest terms,
and their coefficients as \(c_j\). Write \(u,v,w\) for
\(U_j,U_{j+1},U_{j+2}\), \(c,e\) for \(c_j,c_{j+1}\), and
\(a,b\) for \(a_j,a_{j+1}\). Formula (1) gives
\[
  A=\frac{4^a v^2-(u^2-c^2)/4}{c},\qquad
  M_0=A,\qquad M_1=\frac{A^2-2v^2}{2v},\qquad
  (2^b w)^2=eM_a^2/v+((v-e)/2)^2.                          \tag{4}
\]
Here \(A\) is the root immediately after the step at \(u\), and
\(M_a\) is the selected root at \(v\). The lower bound on \(d'\)
implies \(u\le v^{2/3+o(1)}\). All the \(c_j,Q_j\) at fixed offsets
have rational height \(V^{o(1)}\), for \(V=X_1\), where height means
the maximum absolute numerator and denominator. Thus the log ratios of
\(X_{j+2}\) to \(X_{j+1}\) tend to \((3+2a_j)/2\).

Use the same diagonal construction as [§2 of the integral proof](OddGapPolynomial.md),
this time including the sequences \(c_j,Q_j\) as generators.
Let \(E\) be the subfield they generate over \(\mathbb Q\). Every
nonzero element of \(E\) has height \(V^{o(1)}\), by elementary height
bounds for a fixed number of rational operations. It has real degree zero.
All elements of the larger field generated also by the \(X_j\) have
height bounded by a power of \(V\). In particular the limiting degree on
\(E(V)\) has value group \(\mathbb Z\).

The independence proof goes through over \(E\). More explicitly,
(4) solves backwards via at most three quadratic adjunctions, recovering
\(M_a,A,u\). If \(X_0,V\) were dependent over \(E\), the degrees
of elements of the finite extension \(E(X_0,V)/E(V)\) would have
only finitely many residues modulo \(\mathbb Z\). The backwards chain
again forces odd denominators at least \(3^r\) after \(r\) steps,
even after multiplying the degrees by \(2^{3r}\).
Forwards, starting with degree in \(V\) over \(E(X_0)\), (4) gives
\(X_{j+2}^2\) degree \((3+2a_j)\) times that of \(X_{j+1}\).
Thus the same degree doubling proves the independence of the list (3)
in the integral proof over \(E\), evaluated on the **integer** \(X_j\).

## 4. The final modulus

Use the integral proof's \(l=32,G,D\) and the same list of monomials.
The triple equations (4) are polynomials over \(E\) in the integer
numerators after multiplying by \(v\) or \(4v^3\) as appropriate.
Their leading coefficients in the earliest variable are nonzero
constants in \(E\), and the degrees in that variable are 4 or 8.
In the quotient use the two additional generators
\[
     X_{l+1}^{20},\qquad (X_l^2-Q_l^2 c_l^2)^{40}.           \tag{5}
\]
The dimension comparison is unchanged. A nontrivial combination of the
monomials lies in the ideal, with coefficients in \(E\).

At index \(l\) let \(q',q''\) denote the denominators one and two
**ordinary** steps later. The immediate next numerator \(p'\) is
\(X_{l+1}\) or \(2X_{l+1}\), because an intervening halving starts at an
even integer. Formula (2) gives
\[
     X_{l+1}\mid q''\big(q'^2(X_l^2-Q_l^2 c_l^2)\big)^2
\]
with integral expression on the right. Consequently after multiplying
the second generator in (5) by \((q'')^{20}(q')^{80}\) its evaluation
is an integer multiple of \(X_{l+1}^{20}\).
For each specialization clear all coefficients of the relation and its
ideal membership expression by a common positive integer, then multiply
by this extra factor. The combined multiplier is \(V^{o(1)}\), since
there are only finitely many coefficients, all in \(E\), and both
ordinary denominators have subpower height.

The resulting integer has absolute value at most \(V^{19G+o(1)}\)
by exactly the geometric sum in the integral proof. It is nonzero
eventually by independence over \(E\), but is divisible by
\(X_{l+1}^{20}=V^{20G+o(1)}\). This contradiction proves the theorem.
No numerical value of \(\delta\) or \(L\) is extracted.
