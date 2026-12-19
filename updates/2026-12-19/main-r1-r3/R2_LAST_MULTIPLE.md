# What must pass the last denominator-prime multiple

This is an unconditional paper consequence of the selected prefix arguments. It addresses a whole union of terminal heights using **the reduced denominator of the remainder at a cut**. The size of a prime power in a later lcm can overstate what is visible in that denominator.

Write \(q\) for an inert prime, \(p/q\in I=[1/20,1/12]\), and \(B\) for the last root divisible by \(q\) in a terminating word. There is such a root by the input denominator. Use the prefix families of [the split four-root count](R2_SPLIT.md) and [the five-root count](R2_INERT.md), respectively. The prefix data contain distinguished distinct inert primes \(P_j\) occurring singly, with all other prefix factors of total log weight at most \(\varepsilon\). The argument also works if each of these distinguished factors is a product of distinct inert primes, provided all the primes are distinct across the prefix and absent from the other factors. Let \(P\) denote the product of the distinguished primes, and \(A\) the product of **all** the prefix roots.

For the five-root construction take the cofactor parameter \(\eta\) small enough after the fixed number of selected transitions has been chosen. Each distinguished prime then exceeds all earlier roots, since \((3/2)(1-\eta)>1\). Every selected cofactor is smaller than the least distinguished prime, since the earliest selected root still has exponent bounded below by a positive constant and the cofactor exponents are \(O(\eta)\). The split construction enforces the corresponding disjointness explicitly.

If \(B<N\), write \(a'/b'\) in lowest terms for the positive remainder immediately after \(B\), and put
\[
                 E_1=\prod_{\substack{r\mid P\\r\mid b'}}r,\qquad
                 E_2=\prod_{\substack{r\mid P\\ r^2\mid b'}}r
\]
where the products are over primes. If \(B=N\), put \(b'=E_1=E_2=1\). Every prime in \(E_1\) must occur on a strictly later root in the finite word.

* For every fixed \(4\le x<729/173\), outside \(O_x(Q^{1-\delta})\) primes \(q\equiv3\bmod4\) in \([Q,2Q]\), there are at least \(c_x q\) inputs in \(I\) such that any finite word must satisfy
\[
   B>q^x\quad\text{or}\quad
   \big(B<N,\ E_1>q^{0.97},\ E_2>q^{0.83}\big).                       \tag{1}
\]
  Equivalently the count in the selected intervals of words violating this alternative is power-saving **even after summing over all \(N\)**, with the exceptional denominator convention just stated. The construction actually gives a power-saving aggregate exceptional input count before removing denominators.
* For every sufficiently large inert \(q\), at least \(cq\) inputs in \(I\) satisfy the analogous alternative
\[
   B>q^{3.01}\quad\text{or}\quad
   \big(B<N,\ E_1>q^{0.58},\ E_2>q^{0.54}\big).                      \tag{2}
\]

The constants in these two assertions need not agree. The intervals and the distinguished primes are those for the corresponding assertion. No membership of the same input in two different selected families is needed.

## A cut with positive remainder

Suppose \(B<N\), and write \(D\) for the product of all roots through \(B\). Since the remaining terms have denominators prime to \(q\), \(q\nmid b'\). Writing \(p/q\) minus the partial sum over the common denominator \(D^2\) shows \(b'\mid D^2\). Inertness requires at least three roots of maximal \(q\)-valuation in the cut. Hence \(q^3\mid D\). The ordinary greedy bound gives \(0<a'/b'<(B-1)^{-2}-B^{-2}\ll B^{-3}\), and thus
\[
          \tfrac32\log B-O(1)\le\tfrac12\log b'.
\]
If \(r\mid P\) and \(v_r(b')\le1\), the maximum \(r\)-valuation among roots through the cut is attained at least three times. Otherwise clearing that maximum and reducing modulo \(r\) contradicts either a single nonzero square or the nonsquareness of \(-1\). The term \(p/q\) is integral there and the remainder loses at most one digit. Thus \(v_r(D)-v_r(b')/2\) is at least 3 when \(r\nmid b'\) and at least \(5/2\) when \(v_r(b')=1\). Together these give, for \(i=1,2\) with \(\lambda_1=3\), \(\lambda_2=5/2\),
\[
 \boxed{\quad
  \tfrac32\log B+\lambda_i\log(P/E_i)
             \le \log D-3\log q+O(1).\quad}                        \tag{3}
\]
In particular the restriction on nonreturning primes follows from the true denominator and needs no hypothesis on the height of the later word.

## Four roots through the cut

Use the intervals of [the split construction](R2_SPLIT.md#1-cylinders-and-parameters), take \(B\le q^x\), and write \(X=\log_Q B\le x'\) for the auxiliary \(x'<729/173\) there. As in that proof, \(d\) is the first selected root after the prefix, \(d<q\), with \(\alpha=\log_Q d>16x'/81\). Its lower bound forces at most four roots from \(d\) through \(B\). There must be exactly four since three \(q\)-multiples are required. The product bound by reverse growth gives
\[
            \log_Q D\le\log_Q A+\alpha+(19/9)X+o(1).
\]
The prefix has \(\log_Q A=2\alpha+o(1)\). The upper bound follows from reverse growth. For the lower bound, for each fixed number of steps before \(d\) the transition upper bounds in §1.2 have logarithmic error \(O(\log(k+1))=o(\log Q)\) where \(k=O(\log\log Q)\) is the prefix length. Hence the last \(j\) prefix exponents are \(\alpha(2/3)^i+o_j(1)\), \(1\le i\le j\). Let \(j\) tend to infinity after taking the limit inferior. In particular \(\log_Q P\ge 2\alpha-\varepsilon-o(1)\).

Substitute into (3) and use \(16x'/81<\alpha\), with \(X\le x'\), to get
\[
 \begin{aligned}
 \log_Q E_1 &\ge 1+\alpha-(11/54)X-\varepsilon-o(1)
                 \ \ge 1-x'/162-\varepsilon-o(1),\\
 \log_Q E_2 &\ge 6/5+(4/5)\alpha-(11/45)X-\varepsilon-o(1)
                 \ \ge 6/5-7x'/81-\varepsilon-o(1).
 \end{aligned}
\]
At \(x'=729/173\) the right sides before errors exceed \(0.973\) and \(0.835\). We may require \(\varepsilon<10^{-3}\) when choosing the cylinders. Converting base \(Q\) to \(q\) incurs \(o(1)\). Inside these cylinders the only exceptions to (1) therefore have \(B=N\le q^x\). Their count is bounded in [§5 of the split proof](R2_SPLIT.md#5-uniform-choice-of-disclosure-order), giving (1). With the simpler [single-prime-per-root construction](R2_TILING.md#4-beyond-the-fourth-power-for-almost-all-inert-prime-denominators) for \(x<1539/376\), the same calculation gives \(E_2>q^{0.84}\), since the second bound before errors exceeds \(0.846\).

## Five roots through the cut

For (2) take the intervals and discard the spacing exceptions from [§4 of the individual estimate](R2_INERT.md). The first two roots after the prefix have exponents at most \(0.3966\) and \(0.595\) in base \(q\). Both are less than \(q\). Under \(B\le q^{3.01}\) we again need exactly five roots from the first of these through the cut. With \(X=\log_q B\) we have
\[
 \log_q D\le\log_q A+0.9916+(19/9)X+o(1),\qquad
 \log_q A\ge 2(0.3965-0.00003)-o(1).
\]
The lower bound follows by the same reverse argument and the interval for the first post-prefix exponent. Use \(\log_q P\ge\log_q A-1/10000\). In (3) the bounds become
\[
  \log_q E_i\ \ge\
   (1-1/\lambda_i)\, 0.79294+
         (3-0.9916-(11/18)3.01)/\lambda_i-0.0001-o(1).
\]
They exceed \(0.58\) and \(0.54\) for large \(q\). The spacing and short-termination exceptions both have a power saving in that construction. This proves (2).

## What is still possible

The estimates allow the distinguished primes to occur again arbitrarily far beyond \(B\), or \(B\) itself to be very large. The lower bounds on \(E_i\) do not give an upper bound on the number of inputs in either case. They also explain why a small overlap of entire lcm powers is a restrictive assumption. For a positive remainder the gcd of the lcms on the two sides of \(B\) is already at least \(\sqrt{b'}\gg B^{3/2}\) when \(q\) is prime. Radical overlap and the overlap of just a few roots have different sizes.

[The Lean lemmas](proofs/R2Passage.lean) check the two valuation losses and their weighted sum under the local hypotheses, the four-root linear estimate including its error budget, the numerical margins at \(1539/376\), and the five-root margins at \(3.01\). [Exact rational checks](experiments/r2_global/checks.py) also evaluate the bounds at the split threshold. The arithmetic reduction, asymptotics and selected-interval counts are on paper.
