# How many different primes does a stopping family need?

These are paper arguments. The finite bound in §1 is proved in [SupportCount.lean](proofs/SupportCount.lean) and [RankSupport.lean](proofs/RankSupport.lean). Sections 2–4 give additional estimates using real intervals. They require no Diophantine approximation theorem.

Let \(I=[1/20,1/12]\), \(Q=\log q\), and let \(D\) be **one set of primes for the entire family**, chosen even after seeing the words. Write \(s=|D|\). A positive integer is supported on \(D\) if all its prime factors belong to \(D\). All heights and multiplicities after the inspected prefix are unrestricted.

## 1. A finite count from the first cut

Take distinct positive numerators with \(a/q\le 1/12\). Stop inspection at the first remainder strictly below \(1/q\), including zero. Write \(P\) for the set of earlier roots, \(X\) for the crossing root, \(l(P)=\prod_{n\in P}n\), and \(k_P=|P|\). The family of actual earlier sets is \(\mathcal P\). Let \(A\) be any finite alphabet containing the roots through the cut and \(A(Y)=\#\{n\in A:n\le Y\}\). No assumption on the number of possible choices of \(A\) is needed.

For each fixed \(P\), subtract \(\sum_{n\in P}1/n^2\) from the input. The resulting number \(u\) satisfies
\[
 1/q\le u\le 4^{k_P}/(12l(P)),\qquad 0\le u-X^{-2}<1/q.
\]
Indeed, when a step chooses \(n\), the incoming value \(x\) satisfies \(xn^2\ge1\), and the outgoing value \(y\) satisfies \(yn^3<4\). Thus \(ny\le4x\), which telescopes. The trace and the cut are extracted directly in [GreedyTrace.lean](proofs/GreedyTrace.lean).

The grid spacing is \(1/q\). The lower endpoint \(1/q\) removes the usual extra one in the first interval count. Also, \(X\) determines at most one input for this \(P\). If \(X>Y\) then \(u<Y^{-2}+1/q\). Consequently the number \(M\) of distinct inputs satisfies
\[
 M\le\sum_{P\in\mathcal P}\min\left\{
 \frac{q4^{k_P}}{12l(P)},\ A(Y)+q/Y^2+1\right\}.
\tag{1}
\]
This is `SquareProbe.count` in [GridPricing.lean](proofs/GridPricing.lean).

Choose \(k\ge0\) with \(2^{2^k}>q\) and put \(K=2k+4\). Then \(k_P\le K\). Indeed \(i<j<l\) in the trace imply \(i^3<4j^2, j^3<4l^2\), hence \(i^2<4l\) since \(i\ge4\). Five roots include one at least 8. Thus \(2k+5\) roots force one at least \(4\cdot2^{2^k}\), contradicting \(l(P)\le q4^{k_P}/12\) and the lower bound 4 for every other root.

For \(0<\sigma\le1\), bound the minimum in (1) by \(x^\sigma y^{1-\sigma}\). For any \(z\ge1\) the remaining prefix sum is at most
\[
 \sum_{P\in\mathcal P}(4^{k_P}/l(P))^\sigma
 \le z^K\prod_{n\in A}\left(1+\frac{(4/n)^\sigma}{z}\right).
\]
If the inspected roots use only \(D\), take \(z=E=\prod_{p\in D}(1-p^{-\sigma})^{-1}\). Unique factorization gives \(\sum_{n\in A}n^{-\sigma}\le E\) after taking the actual alphabet, so \(A(Y)\le Y^\sigma E\). Bounding the product by exponentiation gives the fully finite inequality
\[
 \boxed{M\le (q/12)^\sigma
  (Y^\sigma E+q/Y^2+1)^{1-\sigma} E^K\exp(4^\sigma).}
\tag{2}
\]
[SupportPrice.lean](proofs/SupportPrice.lean) proves the Euler product bound using finite exponent vectors. For whole-word blocks, take the union of the prime divisors of \(q\) and all the row gains. Every prime in that union outside \(q\) causes a rank loss in the probe. This is `support_rank` and (2) becomes `orbit_count`. The earlier `support_count` also permits a smaller set covering just the inspected roots.

Take the least such \(k\) and \(Y=\lceil q^{1/(2+\sigma)}\rceil\). For fixed \(\sigma\) the log bound becomes
\[
 \log M\le\frac{3\sigma}{2+\sigma}Q+
          (K+1-\sigma)\log E+O(1).
\tag{3}
\]
If \(s\le Q^{\alpha+o(1)}\) with fixed \(\alpha\ge1\), choose fixed \(1-1/\alpha<\sigma<1\). In increasing order the \(j\)-th prime of \(D\) is at least \(j+1\). Hence \(\log E\ll_\sigma \sum_{j\le s}(j+1)^{-\sigma}\ll_\sigma s^{1-\sigma}\). Thus \(K\log E=o(Q)\). Letting \(\sigma\) decrease to the endpoint after taking the limsup gives
\[
 \boxed{M\le q^{1-2/(3\alpha-1)+o(1)}.}
\tag{4}
\]
This includes a subpower count at \(\alpha=1\). The optimization and the limiting argument here are on paper. The rational identity for the exponent is `SquareProbe.exponent`.

## 2. A density bound for substantially larger supports

Now restrict to \(I\). Let \(M_D\) count terminating inputs whose full words are supported on \(D\), even if the primes have arbitrarily large exponents. The following bound is uniform in the common set \(D\).
\[
 \boxed{\frac{M_D}{|I|q}\le
 \min\left(1,\frac{9\log(s+1)}{2Q}\right)+O\left(\frac{\log Q}{Q}\right).}
\tag{5}
\]
In particular \(s=q^{o(1)}\) suffices for \(M_D=o(q)\). The same estimate holds for odd numerators on the dyadic grid with denominator \(|I|q/2\) on the left. In both cases we can require support only for the first root reaching the threshold \(N\) below, and allow all words that stop before reaching it.

**An elementary prime sum.** For arbitrary sets of \(s\) primes,
\[
 \sum_{p\in D}\frac{\log p}{p-1}\le\log(s+1)+O(\log\log(s+3)+1).
\tag{6}
\]
Take \(T=\lceil(s+1)\log^2(s+3)\rceil\) and \(Z=\lceil T\log^2(T+3)\rceil\). Primes above \(T\) contribute at most \(s\log T/(T-1)\) by monotonicity. For those at most \(T\), truncate \(\sum_{a\ge1}p^{-a}\) at \(p^a\le Z\) and replace each retained term by \(\lfloor Z/p^a\rfloor/Z\). The total weighted error is at most \(3T\log Z/Z\), since each prime loses at most \(\log Z/Z\) to rounding after weighting, and its unweighted tail is at most \(2/Z\). The rounded sum is at most \(\log(Z!)/Z\le\log Z\), proving (6).

**A single remainder interval.** Put \(g(n)=(n-1)^{-2}-n^{-2}\). At a prefix whose remaining value ranges over \([0,h)\), the next-root intervals have lengths
\[
 w_n=|[0,h)\cap[n^{-2},(n-1)^{-2})|.
\]
The first positive length is at \(n_0=\lfloor h^{-1/2}\rfloor+1\). It may be clipped. The subsequent lengths decrease. For any integer \(d\ge1\) and cutoff \(H\),
\[
 \sum_{n\le H,\ d\mid n} w_n\le h/d+2g(n_0).
\tag{7}
\]
Charge the first interval separately. For a decreasing sequence the discrepancy of the sum at multiples of \(d\) from \(1/d\) times the total is at most the first term, by partial summation. This proves (7). Also \(g(n_0)\le4h/n_0\) for \(n_0\ge4\).

When \(n_0\ge N\ge4\), every supported \(n\) in this sum has
\(\log N\le \log n=\sum_{p\in D,\ p^a\mid n,\ a\ge1}\log p\).
Sum (7) over these prime powers. The fraction of the interval occupied by supported next roots through \(H\) is at most
\[
 \frac{1}{\log N}\left(\sum_{p\in D}\frac{\log p}{p-1}
                         +\frac{8s\log H}{N}\right).
\tag{8}
\]

**All prefixes before the first root at least N.** Work in the larger interval \([1/25,1/9)\), where the first root is 4 or 5. Every subsequent choice is the ordinary ceiling by the upper gap. Each fixed prefix describes a half-open interval starting at its reciprocal-square sum. Indeed each step restricts the incoming remainder to \([n^{-2},(n-1)^{-2})\). Later positive summands ensure all earlier lower constraints, while the upper constraints intersect. A previous upper constraint can clip the interval. Intersect once more with the requirement that the outgoing remainder is in \([0,(N-1)^{-2})\). These disjoint intervals partition the larger interval, with stops included at left endpoints. For a nonempty interval meeting \(I\) we use its full length \(h\). The sum of these lengths is at most \(|I|+2/(N-1)^2\).

There are \(O(N^3\log N)\) such intervals. To check this without a lower bound on clipped lengths, count all increasing lists beginning at 4 or 5 and obeying the adjacent spacing inequality. Their counts \(F(n)\) by last root satisfy \(F(n)\le\sum_{m<(4n^2)^{1/3}} F(m)\) for \(n>5\). Induction gives \(F(n)\le Cn^2\log n\), since the sum of \(m^2\log m\) in that range is \((8/9+o(1))n^2\log n\) by integration. Increase \(C\) for the finitely many smaller indices.

Use \(N=\lfloor q^{2/9}/Q^2\rfloor\) and \(H=\lfloor q^{1/3}\rfloor\). In each interval, next roots above \(H\) and a possible stop are confined to \([0,H^{-2})\). Rounding all retained intervals to the grid costs at most \(H+1\) points per prefix. Together these errors are
\[
 O\big(N^3\log N\,(H+1+q/H^2)\big)=O(q/Q^5).
\]
For \(s\le N/Q\), (6) and (8) now give (5). For larger \(s\) use the entire grid, since \(\log(s+1)\ge (2/9)Q-O(\log Q)\). Spacing the grid by \(2/q\) instead only halves the length contribution.

## 3. Near-complete coverage forces at least \(q^{1/3-o(1)}\) primes

For any fixed \(0<\alpha<1/3\), if \(s\le q^\alpha\) then a fixed positive fraction of the grid in \(I\) must use a root with a prime outside \(D\), even with unrestricted continuation. The fraction can depend on \(\alpha\). This improves the threshold \(2/9\) in (5) for the particular goal of excluding near-complete coverage.

Choose \(\alpha<\beta<\eta<\gamma<1/3\). We will find disjoint full prefix intervals of total length bounded below independently of \(q\), whose last roots are all between \(q^\beta\) and \(q^\gamma\). Keep track of their parents as well.

Start with \(4,m\), for \(m\) chosen below in a fixed large range. This is a full interval of length \(g(m)\) inside \(I\). At generation \(j\ge0\) from \(m\), each current full interval with last root \(n\) has remainder length \(g(n)\). Keep all **full** child intervals with next root
\[
 n'\le \lfloor 2^{j+5} n^{3/2}\rfloor .
\]
At most one child is clipped. Since \(n'>n^{3/2}/2\), the clipped portion has length at most \(32 n^{-9/2}\). The discarded upper-root tail has length at most \(4\cdot 2^{-2j-10}n^{-3}\). Since \(g(n)\ge n^{-3}\) the fractional loss is at most \(32 n^{-3/2}+4\cdot2^{-2j-10}\). For sufficiently large initial \(m\), roots increase at least by a factor 2 and the sum of these uniform generation losses is less than \(1/2\). At least half the starting length survives any number of generations.

For every surviving path, writing \(n_0=m\),
\[
 \left|(3/2)^{-j}\log n_j-\log m\right|
 \le \sum_{l\ge0}(3/2)^{-l-1}(l+5)\log2 = C_0.
\]
Fix \(T\) so large that \(\eta(C_0+1)/T<\min(\eta-\beta,\gamma-\eta)\) and the preceding estimates apply. Choose \(k\) so \(t=\eta Q/(3/2)^k\in[T,3T/2)\), then \(m=\lceil e^t\rceil\). The initial length has a positive uniform lower bound. The displayed estimate puts every surviving generation-\(k\) root in the stated band. Here \(k\to\infty\).

At the last transition the discarded fraction tends uniformly to zero. In each parent, the retained children are a consecutive list of full intervals of decreasing lengths, all with \(n'\ge q^\beta\). Their largest length is at most \(8q^{-\beta}\) times the parent length, since \(1/(n')^2\) is at most that length. The same partial-summation proof as (7)–(8) bounds the fraction occupied by supported children by \(\alpha/\beta+o(1)\), using (6) and \(s\le q^\alpha\). Thus the retained unsupported children have total length bounded below. Each has length at least \(q^{-3\gamma}\), so conversion to the grid loses at most \(O(q^{3\gamma})=o(q)\) points. This proves the claim, also for the odd dyadic grid. For prime \(q\) the grid in \(I\) is already reduced.

## 4. Scope

For any family of actual terminating inputs take \(D\) to be the union of the prime factors over all roots of all words, enlarged by the prescribed primes in \(S\) if desired. In particular (5) rules out positive-density families with \(q^{o(1)}\) different primes. Section 3 forces at least \(q^{1/3-o(1)}\) different primes in any near-complete family. The same conclusions apply to the whole-word gain support enlarged by primes of \(q\), by [RankSupport.lean](proofs/RankSupport.lean). Removing the small prescribed set in the original question does not affect those powers.

These are **lower** bounds on the needed diversity of the prime support. The estimates permit a large family using different primes on different words. No bound on the size of that union follows from the single-word cancellation law.
