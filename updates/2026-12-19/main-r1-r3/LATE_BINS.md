# Summing a length-restricted part of the late bins

Take \(I=[1/20,1/12]\), \(\ell\equiv3\bmod4\) prime, and \(\beta=3/2\). Let \(m\) be the number of chosen roots at a finite stop, including the last root \(N\). Put
\[
 L_\ell=\log_\beta\log\ell,\qquad x_j=7/3+j/\log_2\ell .
\]
Thus bin \(j\ge0\) starts at \(\ell^{x_j}\). Write \(E_\ell(j;D)\) for the count of numerators in the [original bin](repo-latest/docs/THEORY_REPORT_R2.md) satisfying the additional inequality
\[
                   m\le L_\ell+\log_2 x_j +D .
\]
An input contributes to at most one bin. The following estimates apply to the **whole indicated union**, without multiplying a per-bin estimate by the number of bins.

**Unconditionally**, for real \(K\) larger than a fixed constant and \(K\le L_\ell\),
\[
          \sum_{j\ge0} E_\ell(j;-K-1)\ll \ell\exp(-\beta^K).          \tag{1}
\]
**Conditionally on the truncated Vojta input used in [the moving-stop argument](REACHABILITY.md)**, for every fixed real \(D\),
\[
 \boxed{\ \lim_{A\to\infty}\limsup_{\ell\to\infty}
       \ell^{-1}\sum_{j:\ x_j\ge A} E_\ell(j;D)=0 .\ }                \tag{2}
\]
The limits in \(\ell\) are on the stated progression. The extra \(L_\ell\) in this second estimate grows without bound compared with the single-word exclusion in [the length argument](REACHABILITY.md#length-and-height). We allow an exceptional set of numerators to gain this term.

## The common prefix estimate

Let \(t=\lfloor L_\ell-K\rfloor\) and \(s=\beta^{-t}\log\ell\ge\beta^K\). Use only the overshoot part of [the growing-window proof](GROWING_WINDOW.md#a-choice-of-thresholds-with-a-summable-error), with \(b=\ell\), \(j=t\), no forbidden roots and zero shift. No unit event is required. For \(K\) sufficiently large the hypothesis \(s\ge C_0+1\) of that argument holds. At cost \(O(\ell e^{-s})\) numerators, remove every input with an oversized root at an existing position among the first \(t\). Otherwise the product of the first \(\min(t,m)\) roots is at most \(R_t\le \ell e^{-s+C_0}\le\ell\). In particular \(m>t\) in every bin. This exceptional set depends only on \(\ell,K\).

Number the roots forward from 1, and write
\[
   M_i=\tfrac12\log\ell+\log 2+\sum_{h<i}\log n_h .
\]
The elementary ceiling bound gives \(\log n_i\le M_i\). Indeed the incoming positive rational is at least \(1/(\ell\prod_{h<i}n_h^2)\). In \(I\) the first root is at least 4. If it is 4 then the next remainder is at most \(1/48\), and all roots from the next one satisfy the ordinary skip rule. For a first root at least 5 the skip rule applies immediately. Thus the ceiling is never obstructed. We have \(M_{i+1}\le 2M_i\), and off the exceptional set \(M_{t+1}\le 2\log\ell\) for \(\ell\ge4\). Consequently
\[
       x_j\log\ell\le\log N\le M_m\le 2^{m-t}\log\ell.
\]
Since \(t>L_\ell-K-1\), this proves (1).

## A saving near the stop

Use the finite-window consequence in [REACHABILITY.md](REACHABILITY.md#a-finite-window-consequence-in-every-rank). It provides an absolute \(\eta>0\). For each fixed \(s_0\) there are \(k,A_0,N_*\) such that if \(N>N_*\) and \(N\ge\ell^{A_0}\), the last \(k\) roots contain at least \(2s_0\) transitions with \(n_{i+1}<n_i^{2-\eta/32}\). From these take \(s_0\) disjoint pairs by choosing the leftmost remaining pair and discarding any that meet it. Each implies
\[
       M_{i+2}\le(4-\eta/32)M_i.
\]
Fix \(K,D\), and choose \(s_0\) so large that \(2^{K+D+2}(1-\eta/128)^{s_0}<1\). For \(x_j\ge A\ge\max(A_0,2^k)\) and large \(\ell\), the preceding elementary estimate forces \(m-t\ge k\) off the exceptional set. All these pairs occur strictly after the controlled prefix. Hence
\[
   x_j\log\ell\le M_{m+1}
     \le 2^{m-t+1}(1-\eta/128)^{s_0}\log\ell .
\]
A word counted by \(E_\ell(j;D)\) would give \(1\le2^{K+D+2}(1-\eta/128)^{s_0}\), impossible. The entire restricted union therefore costs \(O(\ell\exp(-\beta^K))\), with the same absolute constant as before. Let \(\ell\) tend to infinity, then \(A\) to infinity, then \(K\) to infinity. This proves (2). No uniform error in a moving algebraic variety is assumed.

## What this leaves

[The inert slice count](COUNTING.md) already bounds all words up to \(N\le\ell^{2.54}\) unconditionally. Estimate (2) leaves a range of intermediate heights and, even at very large heights, all words with unbounded excess \(m-L_\ell-\log_2 x_j\). The constants for (2) can grow with \(D\). Letting \(D\) grow at a fixed \(A\) would be an unjustified exchange of limits. Thus (2) gives no strict upper bound below \(1/30\) for the unrestricted normalized sum.
