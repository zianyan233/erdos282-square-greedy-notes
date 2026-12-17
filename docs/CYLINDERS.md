# What the real dynamics predicts at bounded arithmetic height

There is a range where continuous distribution estimates transfer rigorously to the rational problem. It ends before the principal terminal-root cutoff. Write \(\beta=3/2\). Remove the root 1 if present and number the remaining roots in forward order starting at 0. Draw the input uniformly from all reduced admissible rationals with denominator \(\le Q\). For fixed \(0<\theta<2/3\), let \(T_Q\) be the first index whose root is \(\ge Q^\theta\), or \(\infty\) if the expansion stops earlier. Then
\[
 \Pr(T_Q=\infty)\to0,\qquad
 T_Q=\log_\beta\log Q+O_{\mathbb P}(1).
\]
The latter statement means tightness of the difference, with the exceptional infinity event counted as a failure.

There is also a limiting real variable. Draw a uniform real input in the same two windows, run the real greedy rule, and set
\[
 W_i=\beta^{-i}\log(n_i/4),\qquad W=\lim_{i\to\infty} W_i.
\]
Then \(0<W<\infty\) almost surely. On the discrete rational sample, use the same formula at the crossing index and set it to zero if the index is infinite. We have convergence in distribution
\[
 W_{T_Q}\ \Longrightarrow\ W.
\]
This latter assertion makes no continuity assumption about the law of \(W\).

**Proof.** The normalized rational counting measures converge to the uniform measure on the real windows. For every fixed subinterval of length \(h\), Möbius inversion of the common gcd gives \(hQ^2/(2\zeta(2))+O(Q\log Q)\) reduced points there by summing the integer counts over common divisors. Also any interval of length \(t\) contains at most \(Q^2t+1\) distinct sample points, by the determinant bound for fractions. Almost every real input is irrational, so has no zero remainder. Every finite real prefix is locally constant at such an input because its branch boundaries are rational. At positive remainders, choosing the least affordable unused root always defines a next root. For any fixed finite number of choices, the distributions of bounded continuous functions of these choices therefore converge, defining any missing values to be zero. This follows also by taking finitely many open cylinders covering all but arbitrarily small real measure and applying the interval count. Finally a crossing fails only on a short terminating input, an event of probability tending to zero by [the height count](ENDPOINTS.md).

Fix a margin \(\eta>0\) at the two upper endpoints. By [the initial-segment and growth argument](global/findings.md), including for the real rule, there is an \(i_\eta\) such that every existing choice at \(i\ge i_\eta\) has root \(\ge5\) and is ordinary. On that part of the word, \(W_i\) is nondecreasing since \(n_{i+1}>n_i^\beta/2\). For any fixed depth \(i\ge i_\eta\), sum \(n_i^{-3}\) over all distinct prefixes up to and including index \(i\). This is bounded by \(C_\eta C^i\) for an absolute \(C>1\). For the first part one can use \((\sum_{n\ge2}n^{-3})\) for the last root after any bounded consecutive prefix, then iterate
\[
 \sum_{m>n^\beta/2}m^{-3}\le C n^{-3}.
\]
Indeed the initial segment before the first large skip has finitely many possibilities depending on \(\eta\), and the two choices about root 1 only double the bound.

Fix \(A>1\) with \(A^2>C\). A jump \(n_{i+1}>A^{i+1}n_i^\beta\) after such a prefix puts the input within \(4 A^{-2(i+1)} n_i^{-3}\) above its partial sum. Thus the measure of the union of these events for \(i\ge J\ge i_\eta\) is \(O_\eta((C/A^2)^J)\) on the real sample. For the discrete sample we count jumps only before the crossing, including the jump that reaches it. Then \(n_i<Y=Q^\theta\), so there are at most \(C_\eta C^i Y^3\) prefixes at each depth by the preceding weighted count. Reverse growth gives \(i=O_\eta(1+\log\log Q)\). The additional normalized error from the 1 in the spacing bound is therefore at most
\[
 Q^{3\theta-2}(\log Q)^{O_\eta(1)}=o(1).
\]
Outside these events the increments on the relevant part of the word satisfy
\[
 0\le W_{i+1}-W_i\le \beta^{-i-1}((i+1)\log A+\log2),
\]
a summable bound. On the real sample this proves existence and finiteness almost surely, and strict positivity follows from \(n_{i_\eta}\ge5\). For fixed \(J\), the probability of a crossing before \(J\) tends to zero by finite-prefix convergence and tightness of the finitely many root values. It follows that \(W_{T_Q}\) and \(W_J\) differ by at most the displayed series tail outside events of probability \(O_\eta((C/A^2)^J)+o(1)\) on the fixed-margin region. Compare bounded Lipschitz test functions, first letting \(Q\to\infty\), then \(J\to\infty\), then \(\eta\downarrow0\). This proves the asserted convergence in distribution on the whole windows.

Finally \(W_i\ge\beta^{-i_\eta}\log(5/4)\) for \(i\ge i_\eta\) gives a deterministic upper bound on the crossing time up to an additive margin-dependent constant when it is finite. Tightness of \(W_{T_Q}\) and \(\beta^{T_Q} W_{T_Q}\ge\theta\log Q-\log4\) give the lower bound in probability. ∎

The argument locates the exact error in this transfer method. At \(\theta=2/3\) the crude spacing error ceases to vanish. It does not imply a dynamical phase transition at that value, and real almost-sure nontermination alone would give no conclusion for rational inputs.
