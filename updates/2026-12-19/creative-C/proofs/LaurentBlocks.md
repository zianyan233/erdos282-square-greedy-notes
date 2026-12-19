# Testing a direct construction on a multiplicative parameter

A rational telescoping identity would be useful in the opposite direction
from a counting bound. One could iterate a parameter with integral outputs,
check that the listed terms are the greedy choices, and sum the infinite
word exactly. We tested a class suggested by parameterizations of Pell
equations. The following proof eliminates the entire class in the stated
range. It is independent of the polynomial elimination in the
[earlier two-output work](../sq-repo/docs/r2/polynomial/findings.md).

**Theorem.** Let \(1\le h\le3\), let \(N_0,\ldots,N_{h-1}\) be real
Laurent polynomials with pole orders \(d_i\) at **each** of zero and
infinity, and let \(d_0=1\). Put \(d_h=D\), and assume
\(2d_{i+1}\ge3d_i\) throughout, including the last step. For
\(T(t)=a t^{\pm D}\), \(a\in\mathbb R^\times\), no real rational
function \(F\) satisfies
\[
         F(t)-F(T(t))=\sum_{i<h}\frac1{N_i(t)^2}.                 \tag{1}
\]
The asserted bound on \(h\) is a restriction on the repeated block,
not on the number of iterations. The theorem makes no integrality or
approximation assumptions. A completely general greedy orbit need not
admit a rational telescope.

## Real poles and the total pole count

By rescaling the real variable by a positive constant normalize
\(T(t)=\eta t^{\pm D}\) with \(\eta=\pm1\). Write \(R\) for the
right side of (1). At every nonzero real argument it is strictly positive
or has a pole of even order and positive leading coefficient. Both zero
and infinity are regular for \(F\), by iterating twice and comparing pole
orders there. At any real point of absolute value different from 0 and 1,
iterate until the absolute value is close to zero or infinity. The
identity expresses \(F\) near the starting point as a finite sum of
squares of real rational functions plus a regular function. Thus every
pole there is even with positive leading coefficient.

The map on \(\{1,-1\}\) has a cycle. At a cycle point of period \(r\),
sum (1) around the cycle. If \(F\) were finite there, the sum would
have to vanish, which is impossible. In the local parameter
\(t=t_0\exp(s)\), the period map is \(s\mapsto (\pm D)^r s\).
The leading term of the difference of the two \(F\) values survives,
so the pole is even and positive. At least one cycle point is a zero
of an output. Any remaining point of the pair maps to the cycle and
inherits an even positive pole by (1).

Let \(H\) denote the total pole order of \(F\). It is even by complex
conjugation and the real pole calculation, and \(H\ge4\). The pole
order of \(F\circ T\) totals \(D H\). The sum of the individual
pole orders on the other side of \(F\circ T=F-R\) totals
\(H+4\sum_{i<h} d_i\). At a cycle point shared by a pole of \(F\)
and a zero of an output this count loses at least 2, since the actual
pole order is at most the largest of the individual orders. Hence
\[
             (D-1)H\le 4\sum_{i<h}d_i-2.                         \tag{2}
\]
For \(h=1\) this is already impossible. For \(h=2\), put \(b=d_1\ge2\).
If \(H\ge6\) then \(9b-6\le4b+2\), impossible. For \(h=3\), put
\(b=d_1\ge2,\ k=d_2\ge3b/2\). If \(H\ge6\) then
\(9k-6\le4b+4k+2\), hence \(5k\le4b+8\). The only possibility
is \(b=2,k=3\), but \(D\ge5\) gives \(24\le22\) in (2).
Therefore \(H=4\), with double poles only at \(1,-1\).

## Form of the first term

At each end \(R\) vanishes to order 2. Since \(D\ge3\), no linear
term occurs in the expansion of \(F\) at either end. Subtracting a
constant, comparison of the numerator coefficients over
\((t^2-1)^2\) gives
\[
             F(t)=A\frac{t^2+C}{(t^2-1)^2},\qquad A>0.
\]
Indeed the terms in \(t^3\) and \(t\) disappear, and the leading
coefficient at infinity comes from \(N_0^{-2}\). Now \(F-F\circ T\)
is even. Its \(t^{-3}\) coefficient at infinity forces the constant
term of \(N_0\) to vanish since the other outputs have orders at least
2. Comparing at both ends gives
\[
      N_0=\alpha(t+\lambda/t),\qquad
      A=1/\alpha^2,\qquad 1+2C=1/\lambda^2 .
\]
If the power in \(T\) is negative, the constant terms of \(F\) at
zero and infinity must also agree, which is consistent with these
comparisons only when \(C=0\).

If \(\lambda<0\), the two real zeros must be \(\pm1\) since \(F\)
and \(F\circ T\) have no other real poles in \(\mathbb R^\times\).
Then \(\lambda=-1,C=0,F=N_0^{-2}\). Equation (1) would say that the
remaining positive terms sum to \(-F(T)\), impossible. Thus
\(\lambda>0\). The coefficient of \(t^{-4}\) in
\(F-F\circ T-N_0^{-2}\) is
\[
       A(2+C+2\lambda)=A(3/2+1/(2\lambda^2)+2\lambda)>0,
\]
so \(d_1=2\).

## Symmetry forced by nonreal poles

Consider the \(2D-2\) nonreal points \(\xi\) with \(\xi^{2D}=1\).
They are double poles of \(R\). Keep only those at which none of the
outputs before the last vanishes. Write \(V=N_{h-1}\), of order
\(k=d_{h-1}\). There are at least \(k\) retained points.

* For two outputs, (2) gives \(D\le3\), so \(D=3\).
  All four points are retained, since the only possible unit-circle
  zeros of \(N_0\) are \(\pm i\), absent for odd \(D\).
* For three outputs, discard at most four points for \(N_1\) and
  at most two for \(N_0\), the latter only for even \(D\).
  For \(k\ge4\) this leaves at least \(2D-8\ge3k-8\ge k\).
  For \(k=3,D=5\) at least four remain, and for \(k=3,D\ge6\)
  at least four remain as well.

At a retained point \(V\) has a simple zero. The coefficient of
\(s^{-2}\) in \(R(\xi\exp s)\) is negative real since it comes from
\(-F\circ T\) at a real double pole. Hence \(\xi V'(\xi)\) is purely
imaginary. As \(V\) is real and \(\bar\xi=1/\xi\), the Laurent
polynomial \(V(t)-V(1/t)\) has a double zero there. It also vanishes
at \(\pm1\). Multiplication by \(t^k\) gives a polynomial of degree
at most \(2k\) with more than \(2k\) zeros counted with multiplicity.
Thus \(V(t)=V(1/t)\).

It follows that \(R(t)-R(1/t)\) is regular at every retained point,
because its last term disappears and the earlier terms are regular
there and at their conjugates. But
\[
     F(t)-F(1/t)=AC\frac{1+t^2}{1-t^2},
     \qquad T(1/t)=1/T(t).
\]
If \(C\ne0\), substituting \(T\) into this difference gives a simple
pole at each retained point, a contradiction to (1). Thus
\(C=0,\lambda=1\).

## The exact identity that stops the construction

The last output cannot vanish at \(1\), since inversion symmetry would
make the zero multiple, whereas \(R\) has only a double pole there
and real leading terms cannot cancel in a sum of squares. The first
output is also nonzero at 1. This settles two outputs.

With three outputs we must have \(N_1(1)=0\). Its
odd powers vanish because the coefficient of \(t^{-5}\) in
\(R-N_0^{-2}\) is zero, and the coefficient of \(t^5\) at the other
end is zero as well. The last term starts at order at least 6 at
each end. More explicitly, we have
\[
    F-N_0^{-2}=\frac{4A}{(t^2-t^{-2})^2}.
\]
Comparing the extreme coefficients gives
\(N_1=l t^2+m+j t^{-2}\) with \(l^2=j^2=1/(4A)\).
If \(j=l\) its zero at 1 is multiple, impossible. Otherwise \(j=-l\)
and \(m=0\). Thus \(N_1^{-2}=F-N_0^{-2}\) exactly.
Equation (1) now reads \(V^{-2}=-F(T)\), impossible on the real line.
This proves the theorem.

[Exact checks](../experiments/pellprobe.py) verify the rational identities,
leading terms and finite degree inequalities. The argument about poles
and multiplicities is on paper.
