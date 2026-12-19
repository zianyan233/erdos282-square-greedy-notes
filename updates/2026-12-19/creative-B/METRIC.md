# Size of the exceptional set for the strict process

This is an unconditional paper result about **real** inputs. It quantifies a difficulty in the conditional proof. The recurrent divisibility and gcd conditions there hold together on a set of Hausdorff dimension exactly \(2/3\). In particular they can recur infinitely often without even one actual equality. This gives a check on how much can be inferred from the arithmetic tests alone.

## Setup

Fix an integer \(B\ge1\). On \(0<x\le1/16^2\) run
\[
 r_0=x,\quad n_i=1+\lfloor r_i^{-1/2}\rfloor,\quad
 r_{i+1}=r_i-1/n_i^2.
\]
The next remainder is always positive. Put \(M_i=B\prod_{h<i}n_h\), \(k_i=n_{i+1}-1\), and \(g_i=\gcd(n_i,k_i)\). Define
\[
  D_B=\{x:k_i\mid M_{i+1}\text{ infinitely often}\},\quad
  J_B=\{x:k_i\mid M_{i+1}\text{ and } n_i<4\cdot16^i g_i^4
                                  \text{ at the same infinitely many indices}\}.
\]
The claim is
\[
                 \dim_H J_B=\dim_H D_B=2/3.
\]
Imposing the extra condition \(n_i\mid g_i\gcd(n_i,M_i)\) at the same indices in \(J_B\) also gives dimension \(2/3\), since the construction below has \(g_i=n_i\) there. Removing all rational inputs from any of these sets preserves this value. The digit bounds depend on the strict rule even at equality.

## Upper bound by interval covers

For a fixed strict prefix through digit \(n_i=n\), the corresponding initial inputs are in a translate of \((n^{-2},(n-1)^{-2}]\), of length less than \(4n^{-3}\). The bound on the next remainder implies \(n_{i+1}>n^{3/2}/2\). Write \(\beta=3/2\). Then
\[
  \log(n_i/4)\ge \beta^i\log(n_0/4),\qquad
  \sum_{h=0}^i\log n_h\le 3\log(n_i/4)+(i+1)\log4.
\]
Consequently \(M_{i+1}\le n_i^{3+o(1)}\) as \(i\to\infty\), uniformly over such prefixes for fixed \(B\).

At depth \(i\), the sum of \(n_i^{-3}\) over distinct prefixes is at most \(C^{i+1}\) for an absolute constant \(C\). This follows by induction from \(\sum_{m>n^{3/2}/2}m^{-3}\ll n^{-3}\) and convergence of the initial sum. This is the real prefix estimate used in [the cylinder note](sq-repo/docs/CYLINDERS.md).

Once the prefix is given, there are at most \(n_i^{o(1)}\) choices for the next digit with \(k_i\mid M_{i+1}\). Indeed the number of divisors of an integer \(L\) is \(O_\epsilon(L^\epsilon)\) for every \(\epsilon>0\). In its factorization, \(a+1\le2^a\le p^{\epsilon a}\) except at finitely many small primes, where \((a+1)/p^{\epsilon a}\) has a bounded supremum. Each choice gives an interval of length \(O(n_i^{-9/2})\). For any \(s>2/3\) choose \(\delta>0\) with \(9s/2>3+2\delta\). The sum of \(s\)-powers of lengths of all these intervals at depth \(i\) is eventually at most
\[
          C_s C^{i+1}\exp(-\delta\beta^i\log4).
\]
The series converges. Using every depth from an arbitrarily late cutoff covers \(D_B\) with total cost tending to zero.

## A Cantor construction for the matching lower bound

For any \(\eta>0\) choose a finite subset \(F\subset\{1,2,\ldots\}\) such that
\[
       3/2<\gamma=1+\sum_{h\in F}(2/3)^h<3/2+\eta .
\]
For example, every number in \([0,2]\) is a subsum of the infinite geometric list. In the greedy selection of summands each term is no larger than the sum of all subsequent terms, so the remaining target always lies between zero and the remaining sum. Truncate an expansion of a number strictly between \(1/2\) and \(1/2+\eta\).

Fix a sufficiently large starting digit \(n_0\), say at least 100. At free transitions let the next root range over **all** integers in
\[
                 [n_i^{3/2},2n_i^{3/2}].
\]
At a sparse infinite set of indices \(i\), with gaps tending to infinity and exceeding \(\max F+1\), prescribe instead
\[
                 n_{i+1}=1+n_i\prod_{h\in F}n_{i-h}.
\]
Start these prescriptions sufficiently late. The previous \(\max F\) transitions were free, so \(\log n_{i-h}=(2/3)^h\log n_i+O_F(1)\). Thus \(\log n_{i+1}=\gamma\log n_i+O_F(1)\) uniformly at these transitions and always \(n_{i+1}\ge n_i^{3/2}\). Here \(k_i\mid M_{i+1}\) and \(g_i=n_i\), for every \(B\).

All paths code legitimate and distinct strict expansions by summing the reciprocal squares. Indeed the sum after a root \(n\) is at most \(n^{-3}/(1-1/n)\), strictly smaller than the gap to \((n-1)^{-2}\). Furthermore two paths first differing at roots \(v<w\) give sums separated by at least
\[
 v^{-2}-(v+1)^{-2}-\frac{(v+1)^{-3}}{1-1/(v+1)}
                  \ \ge\ \tfrac12 v^{-3}.
\]
This also separates cylinders at every free transition.

Assign equal conditional mass to the choices at each free transition and all mass to the unique forced child otherwise. For a cylinder \(C_i\) through index \(i\), put \(L_i=\log n_i\) and \(q_i=-\log\mu(C_i)/L_i\). The masses define a probability measure on the resulting compact set. The transition rules give, uniformly,
\[
 q_{i+1}=1+\tfrac23 q_i+o(1)\quad\text{when free},\qquad
 q_{i+1}=q_i/\gamma+o(1)\quad\text{when forced}.
\]
Indeed \(q_i\) is bounded since \(-\log\mu(C_i)\le\sum_{j\le i}L_j+O(i)\le3L_i+O(i)\). The first recurrence contracts to 3. At the ends of the increasingly long free runs we therefore have \(q_i=3+o(1)\), and immediately after a forced transition the ratio is \(3/\gamma+o(1)\). Between them the first recurrence keeps it at least \(3/\gamma-o(1)\). For each \(0<s<1/\gamma\) this proves \(\mu(C_i)\ll_s n_i^{-3s}\) uniformly.

For completeness take a ball of sufficiently small radius \(r\) centered at a path, and take the last \(i\) for which \(r<c n_i^{-3}\) with \(c=1/8\). The separation estimate puts the portion of the ball in the construction wholly inside \(C_i\). If the next transition is forced, the mass of this cylinder equals that of its child and is \(O_s(n_{i+1}^{-3s})=O_s(r^s)\). Otherwise put \(N=n_i^{3/2}\). There are \(\asymp N\) equal-mass children separated by \(\gg N^{-3}\), so the ball meets at most \(O(1+rN^3)=O(rN^3)\) of them, since \(r\ge c n_{i+1}^{-3}\). Its mass is at most
\[
              O_s(n_i^{-3s} r N^2)=O_s(r^s)
\]
using \(r n_i^3<c\). Summing this estimate over a cover yields dimension at least \(s\), hence at least \(1/\gamma\). Letting \(\eta\downarrow0\) proves the lower bound for \(J_B\). Removing a countable set of points does not change a positive Hausdorff dimension.

## Consequence and limitation

The strict orbit of a real irrational can never hit \(r_i=1/k^2\), as all subtractions are rational. Nevertheless even simultaneous divisibility and large shifted gcd occur on the irrational subset above. The tests are necessary at an equality for the chosen rational seed, and are genuinely weaker than an equality test.

The upper bound gives no rational witness. A set of dimension \(2/3\) can contain a specified countable family, including all rational points in the interval. The construction makes no assertion about whether the exact seed \(2^{-87}\) lies in \(J_{2^{44}}\).

## Exact dimensions for the individual gcd tests

Here is a separate refinement that permits a comparison of the arithmetic conditions. Use the same real process and set \(h_i=\gcd(n_i,M_i)\). For \(0<\theta\le1\), let \(G_\theta\) consist of the inputs with \(g_i\ge n_i^\theta\) infinitely often and \(H_\theta\) those with \(h_i g_i\ge n_i^\theta\) infinitely often. Then
\[
           \dim_H G_\theta=\dim_H H_\theta=1-\frac{2\theta}{9}.
\]
This gives the following values for conditions required to recur under universal termination, interpreted on the space of real inputs.

| Event at infinitely many indices | Hausdorff dimension |
|---|---:|
| \(g_i^5>n_i\) | \(43/45\) |
| \(4\cdot16^i g_i^4>n_i\) | \(17/18\) |
| \(n_i\mid h_i g_i\) | \(7/9\) |
| \(k_i\mid M_{i+1}\), even with all the preceding requirements at the same indices | \(2/3\) |

For the first two rows sandwich the sets using exponents arbitrarily close to \(1/5\) and \(1/4\), respectively. The weight \(4\cdot16^i\) is \(n_i^{o(1)}\) uniformly. For the third use \(G_1\) for the lower bound and \(H_1\) for the upper bound. The last row follows from the earlier construction with \(g_i=n_i\).

### Upper bound for \(H_\theta\)

Fix a prefix through \(p=n_{i-1}\), so \(M_i\le p^{3+o(1)}\) is fixed. Take dyadic intervals \([X,2X)\), \([Y,2Y)\) for \(n=n_i,\ m=n_{i+1}\), respectively. Growth requires \(X\gg p^{3/2}\), \(Y\gg X^{3/2}\). Set \(h=\gcd(n,M_i)\). The event requires a divisor \(d\mid n\) with \(d\ge n^\theta/h\) and \(m\equiv1\bmod d\). For each such \(d\) there are \(O(Y/d)\) choices since \(Y\gg n\). Thus the number of choices per \(n\) is \(O(\tau(n)Y h/n^\theta)\), where \(\tau\) counts divisors. To sum over \(n\) use
\[
 \sum_{X\le n<2X}\gcd(n,M_i)
 \le \sum_{\substack{a\mid M_i\\a\le 2X}}a\lfloor2X/a\rfloor
 \le 2X\tau(M_i)=X^{1+o(1)}\ \text{as an upper bound}.
\]
For \(s>1-2\theta/9\) the total cost in this rectangle is at most
\[
             O\big(X^{1-\theta+o(1)}Y^{1-3s}\big).
\]
Summing in \(Y\) gives \(O(X^{5/2-\theta-9s/2+o(1)})\), with exponent strictly below \(-2\) for large \(i\). Summing in \(X\) gives \(O(p^{-3-\epsilon})\) for some \(\epsilon>0\). The prefix estimate and superexponential growth used above make this summable over all depths.

### Lower bound for \(G_\theta\)

Use the free construction above, but now place sparse blocks of two transitions with gaps tending to infinity. Each block starts at \(p=n_{i-1}\) and selects \(n=n_i\) and then \(m=n_{i+1}\). Put \(X=p^{3/2}\). If \(\theta<1\), restrict \(n\in[X,2X]\) to those having a divisor \(d\in[2X^\theta,3X^\theta]\). There are \(X^{1-o(1)}\) such roots. Indeed, for large \(X\), summing counts of multiples over these divisors gives \(\gg X\) pairs and any root occurs at most \(X^{o(1)}\) times. Choose one such divisor deterministically for each retained \(n\). At \(\theta=1\) keep every \(n\) and take \(d=n\). In either case \(d\ge n^\theta\) and \(d\asymp n^\theta\).

For the second transition retain all \(m\in[n^{3/2},2n^{3/2}]\) with \(m\equiv1\bmod d\). There are \(\asymp n^{3/2}/d\) choices and \(g_i\ge d\). As before give equal mass to the children of each parent. Every transition except the second in a block has \(q_{j+1}=1+(2/3)q_j+o(1)\), including the first in the block because of its \(X^{1-o(1)}\) choices. Thus \(q_i=3+o(1)\) at the intermediate root. At the second transition,
\[
              q_{i+1}=1-2\theta/3+(2/3)q_i+o(1)
                      =3-2\theta/3+o(1).
\]
Contraction in the intervening steps yields \(\mu(C_j)\ll n_j^{-3s'}\) for every \(s'<1-2\theta/9\).

To check intermediate radii take \(0<s<s'<1-2\theta/9\) and the last \(j\) with \(r<c n_j^{-3}\), exactly as earlier. Write \(N=n_j^{3/2}\) and let \(D=d\) for the second transition of a block, \(D=1\) otherwise. The children are separated by \(\gg D N^{-3}\). This follows from the same reciprocal-square difference estimate, summing the successive differences between two permitted roots and subtracting the later tail only once. The number of children is at least \(N^{1-o(1)}/D\).

If \(r<D N^{-3}\), only boundedly many children meet the ball and each has mass \(O(N^{-3s'})=O(r^s)\) since \(r\gg N^{-3}\). Otherwise the ball meets \(O(rN^3/D)\) children. Its mass is bounded by
\[
            O\big(n_j^{-3s'}rN^{2+o(1)}\big)=O(r^s),
\]
using \(r n_j^3<c\) and \(s'>s\) to absorb the subpower factor. This gives the lower bound. All these dimensions persist on deleting the rationals.
