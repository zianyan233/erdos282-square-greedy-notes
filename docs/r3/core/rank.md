# Compressing an algebraically free prefix

This argument uses the [truncated height inequality](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292) externally, in exactly the geometric setting of [Gauss, Round 2](../../r2/polynomial/gauss.md). It concerns algebraic dependence on the irreducible closure of a fixed-length family. Dependence here is over the constant field of the function field, never a statement that one rational number is transcendental over another.

Let \(n_0<\dots<n_k=N\) be positive integers, \(r=a/b=\sum_{i=0}^k n_i^{-2}\) reduced. Along a generic sequence of rational points in the graph of this equation, write
\[
  w_i=\log n_i,\quad W=w_k\to\infty,\quad H=\log b,\quad A=\log a,
  \qquad L_J=\operatorname{lcm}_{i\in J}n_i,\quad D_J=\log L_J,
  \quad B_J=\log\frac b{\gcd(b,L_J^2)} .
\]
Write \(D\) for the log lcm of all roots. Empty lcms are one. Here \(A=H-2w_0+O_k(1)\). A generic sequence eventually avoids every fixed proper closed subset. All estimates below tolerate \(o(W)\) errors. This convention follows by applying truncated Vojta for each fixed positive error coefficient on a fixed resolution, then taking a limsup on a generic sequence. All heights used are \(O_k(W)\).

## Two lost dimensions

**Theorem.** For each fixed \(k\ge2,\delta>0\), the tuples with
\[
                        8H-4w_0\le (1-\delta) W                       \tag{1}
\]
lie in a finite union of subvarieties of dimension at most \(k-1\). This includes a uniform bound, depending on \(k,\delta\), on the number of tuples per fixed list of \(k-1\) coordinates on each of finitely many strata, with the choice of those coordinates allowed to depend on the stratum.

For a last block in a greedy word as in Round 2, a sufficient condition is
\[
                8\frac{\log q}{\log N}+28(2/3)^k\le1-\delta.        \tag{2}
\]
Indeed, \(H\le\log q+4w_0+o(W)\), \(w_0\le(2/3)^k W+O(1)\). For \(q=N^{o(1)}\) one may take \(k=9\), and for \(N\ge q^{10}\) one may take \(k=13\). The proof of (1) itself needs no greedy growth, and admits all denominator primes.

**Proof.** The differential matroid is on the roots alone. Call a root free if every basis includes that root, equivalently if it is transcendental over all the others. For any basis of roots, write \(F\) for its complement among the roots. The full exchange inequality in [Gauss, (1)–(3)](../../r2/polynomial/gauss.md) implies
\[
                         D\le 2D_F+B_F+A+o(W).                    \tag{3}
\]
Indeed the full coefficient height is \(2D+\log r+O(1)\) and the omitted coefficient height including the star is at most \(2D_F+B_F+\log r+O(1)\). For \(F=\varnothing\), this upper bound is \(A+O(1)\), sufficient for the singleton. The radical costs at most \(D+A\). In particular full independence forces \(W\le H+A+o(W)\).

Suppose \(I=\{0,\ldots,i-1\}\) is an initial block of free coordinates with nonempty complement \(T\). For nonempty \(I\), choose a differential basis containing \(I\). The only omitted column that can replace any member of \(I\) is \(d\log r\). The exchange inequality with just these columns gives
\[
                       2D_I+B_I\le D+H+o(W).                     \tag{4}
\]
Indeed the coefficient subtuple is \((r,(n_j^{-2})_{j\in I})\) up to constant factors. Its height is \(2D_I+B_I+\log r+O(1)\) and the radical bound is \(D+A\). For \(I=\varnothing\), (4) holds trivially.

Compress \(T\) to the single rational function \(t=\sum_{j\in T}n_j^{-2}\). Along a genuine strict greedy family with \(W\to\infty\), this is nonconstant. Even without greediness, a fixed positive rational has only finitely many representations by a bounded number of increasing reciprocal squares. Its first root is bounded by the number of terms and the value, then induction applies to the residual. Since \(I\) is free, \(t\) together with the roots in \(I\) is algebraically independent. Apply the full exchange inequality on the projection with coordinates \((r,t,(n_j)_{j\in I})\). Its image is Zariski dense in the graph of \(r=t+\sum_{I}n_j^{-2}\), so there is no hidden exceptional subvariety on that projection.

The rational \(t\) has denominator dividing \(\operatorname{lcm}(b,L_I^2)\), of logarithm \(2D_I+B_I\). This follows by subtraction from \(r\). Thus if \(A_t=\log\operatorname{num}(t)\), then
\[
 A_t\le 2D_I+B_I-2w_i+O_k(1).
\]
The full coefficient tuple on the projection has height \(2D_I+B_I+\log r+O_k(1)\). To see this, clear all fractions by their lcm, observe that the cleared vector is primitive and use that \(r\) is the largest entry before fixed constants. This also holds for empty \(I\) since then \(r=t\). The log radical is at most \(D_I+B_I+A+A_t\). Indeed all denominator primes outside \(L_I\) divide \(b/\gcd(b,L_I^2)\). The only omitted coefficient in the projected exchange is the star. We obtain
\[
  2D_I+B_I+\log r\le D_I+B_I+A+A_t+o(W),\qquad
  D_I\ge2w_i-H-B_I-o(W).                                         \tag{5}
\]

Now suppose the rank is \(k\), so the space of relations among the logarithmic root differentials has dimension one. A column belongs to its unique circuit precisely when its coefficient is nonzero in a generator of that relation. Let \(i\) be the first index in the circuit. Then the preceding \(I\) is free and one may omit just \(i\) in (3). Combining (3)–(5),
\[
 4w_i\le D+3H+B_I+o(W),\qquad D\le2w_i+H+A+o(W),
 \qquad W\le D\le 6H+2A+o(W).
\]
This contradicts (1), as did full independence. The Zariski closure is taken over a fixed algebraic closure of \(\mathbb Q\) and the finite collection of components and models is defined over a fixed number field. Any positive-dimensional component of the closure with a dense supply of points admits a generic sequence with \(N\to\infty\), since only finitely many tuples have bounded \(N\). This proves the dimension bound. On each component choose a transcendence basis from root coordinates and polynomial equations for each remaining coordinate over that basis. Off the vanishing of the leading coefficients, the product of the degrees bounds all fibers after fixing the basis. Apply Noetherian induction to the proper closed remainders, and add arbitrary coordinates to reach \(k-1\) on each stratum. ∎

## More than one dependency

There is a simultaneous restriction on all dimensions. For each nonempty suffix \(T=\{i,\ldots,k\}\), let
\[
  m(T)=\min_{J\text{ a differential basis of }T}\sum_{j\in J}w_j.
\]
Let \(I\) be its complement and \(F\subseteq I\) the omitted prefix positions for a choice of basis of the full space extending a basis of \(T\). Then
\[
   3D_I\le 3D_F+\sum_{j\in I}w_j +m(T)+2H+o(W).                   \tag{6}
\]
This inequality uses ordinary differentials of the integer roots. It applies with any such \(F\). In particular if the prefix is free, (5) and (6), with the reverse growth estimate \(\sum_I w_j\le2w_i+o(W)\), imply
\[
                        m(T)\ge4w_i-8H-o(W).                     \tag{7}
\]
Hence, if the initial height is negligible compared to the first nonfree variable, the remaining suffix cannot have rank one. Rank two would require its cheapest second independent coordinate to have logarithm at least \(3w_i-o(w_i)\) when the Vojta errors are also \(o(w_i)\), as holds for fixed \(k\) with \(w_i\gg W\).

**Proof of (6).** Use a basis \(J\subseteq T\) attaining \(m(T)\). The choice of basis in the span of \(T\) does not affect which prefix columns give a basis modulo that span. There are finitely many choices for fixed \(k\), so dependence of the minimum on the point is harmless. On a resolution of the graph take a reduced simple normal crossings divisor \(D_0\) supported on the poles of the roots in \(I\cup J\) and the zeros and poles of \(r\). The poles contribute only finitely many fixed bad primes to truncated counting, by integrality of all the root coordinates. The contribution from \(r\) is at most \(A+H+O(1)\). Let \(E_j\) denote the full pole divisor of \(n_j\), pulled back from infinity. Ordinary \(dn_j\) lies in \(\Omega^1(\log D_0)\otimes\mathcal O(E_j)\). This follows by writing a meromorphic function as a regular function times the reciprocal of the local equation of its pole divisor. Hence the maximal exterior products of
\[
                   d\log r,\quad (dn_j)_{j\in I\cup J}
\]
are sections of \(K+D_0+\sum_{j\in I\cup J}E_j\). Their joint projective height is at most
\[
                 A+H+\sum_{j\in I}w_j+m(T)+o(W)
\]
by the same height-of-sections and truncated Vojta argument as [Gauss](../../r2/polynomial/gauss.md). The twist contributes exactly the sum of heights of the integer roots up to a bounded error.

For each retained prefix coordinate, the differential relation
\[
          r\,d\log r+\sum_j 2n_j^{-3}dn_j=0
\]
expresses its coefficient via the omitted prefix coefficients and the star, using a common basis minor. No other suffix differential contributes to that coordinate because it lies in the span of \(J\), which is wedged in full. Thus the projective height of \((r,(n_j^{-3})_{j\in I})\) is at most the joint minor height plus the height of \((r,(n_j^{-3})_{j\in F})\) and a bounded error. This remains trivial for an empty retained prefix. Clearing by the denominator lcm gives a lower bound \(3D_I+\log r\) for the first and upper bound \(3D_F+H+\log r\) for the second, including the singleton case. Thus the rightmost error in (6) directly obtained this way is \(A+2H\). One saves the extra \(A\) by using ordinary \(dr\) instead of \(d\log r\) as follows.

Use the same boundary except that the zeros of \(r\) are left out. Replace the first differential by \(dr\) and add the full pole divisor of \(r\) to the twist. The truncated count is now at most \(H+O(1)\), and the additional twist has height \(H+O_k(1)\) since \(r\le k+1\). The star coefficient is now 1, so the two coefficient heights are exactly \(3D_I,3D_F\) up to bounded errors. This proves (6) with the stated \(2H\). ∎

**Scope.** Equations (3), (4), (5), (6) must hold for every allowed choice of basis and prefix. Dropping freeness from (5) is unjustified. If \(t\) is algebraic over the prefix, the projected graph can lie entirely inside an exceptional set. If the prefix is internally dependent, its own omitted coefficients also contribute. Finite fibers after fixing a list of predecessors leave the number of possible lists uncontrolled.
