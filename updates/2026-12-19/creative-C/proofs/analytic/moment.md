# A Dirichlet moment over all lengths and all root sizes

This elementary paper argument concerns all finite reciprocal-square sums. It counts distinct numerators, so multiple representations do not cause a multiplicity loss. The bound uses the prime powers in the **input** denominator. It has no cutoff on the largest root or on the number of roots. It gives a restricted count. The unrestricted count required for a disproof remains open.

## The estimate

Let \(0<a<b\) be coprime. Write \(a/b=\sum_j n_j^{-2}\) with positive integral roots. For each prime power \(\ell^f\parallel b\), consider just the roots \(\ell^e u\) with \(e>0\) and \((u,\ell)=1\). Put \(E=\max e\), \(M=\ell^{2E-f}\). Choose one of the roots of maximal exponent as pivot, writing it as \(\ell^E v\). Its cost is
\[
   d=1+\operatorname{dist}\left(\lfloor v/M\rfloor,\ell^f\mathbb Z\right).
\]
Thus the pivot costs only its upper \(f\) digits modulo \(\ell^{2E}\), with a choice of sign for their integer representative.

For the other roots use symbols \(\alpha=(e,\{\pm u\bmod\ell^{2e}\})\). Equal symbols are grouped, with multiplicity \(k_\alpha\). Put
\[
  F(t)=\prod_{p\mid t}p\,v_p(t),\qquad
  c_\alpha=e\min_{\substack{t\ge1\\t\equiv\pm u\bmod\ell^{2e}}}F(t),
  \qquad
  H_\ell=d\prod_{\alpha\ \mathrm{present}} k_\alpha c_\alpha .
\]
Here \(F(1)=1\). We have \(F(t)\le t\) by \(j\le p^{j-1}\) for every \(j\ge1\). In particular \(F(p^j)=pj\). An upper bound for a cost can use any representative. The minimum exists by well-ordering.

For \(S\) any set of primes dividing \(b\), put \(D=\prod_{\ell\in S}\ell^f\). Let \(H_S(a/b)\) be the least product of the costs \(H_\ell\) over the indicated primes, taking all allowed finite representations and all choices of pivots. Take \(+\infty\) for unrepresented inputs. We may also restrict the representations to greedy words.

**Moment theorem.** For every fixed real \(s>1\) there is a finite constant \(K_s\) such that
\[
             \sum_{\substack{0<a<b\\ \gcd(a,b)=1}} H_S(a/b)^{-s}
                    \le \frac bD K_s^{|S|}.                         \tag{1}
\]

For example, at each prime denominator \(\ell\), the count with \(H_{\{\ell\}}\le\ell^\theta\) is at most \(\ell^{\theta+o(1)}\) for fixed \(\theta\ge0\). For every fixed \(\epsilon>0\) this gives density zero at threshold \(\ell^{1-\epsilon}\), over all depths simultaneously. With all denominator primes included the count with cost at most \(b^\theta\) is likewise \(b^{\theta+o(1)}\). Indeed \(K_s^{\omega(b)}=b^{o(1)}\) since \(b\ge\omega(b)!\). First keep \(s>1\) fixed, then let \(s\downarrow1\) in the limsup of logarithms. The count across \(b\le Q\) is at most \(Q^{1+\theta+o(1)}\).

A simple special case for prime \(\ell\) needs no minimization. If the nonpivot \(\ell\)-multiples are \(\ell^{e_j}u_j\), then
\[
 H_{\{\ell\}}\le
 \left(1+\left\lfloor v/\ell^{2E-1}\right\rfloor\right)
 \prod_j 2e_j F(u_j).
\]
This follows from \(k\le2^k\) and \(c_\alpha\ge1\). The grouped version in (1) is usually better. None of these bounds charges roots prime to \(\ell\).

## Proof

Since the denominator divides the squared lcm, \(2E\ge f\). Multiplication by \(\ell^{2E}\) gives
\[
  v^{-2}+\sum_\alpha k_\alpha\ell^{2(E-e)} u_\alpha^{-2}
       \equiv M\,a\,(b/\ell^f)^{-1}\pmod{\ell^{2E}}.                \tag{2}
\]
All inverses are of units. The nonpivot multiset determines \(E\). Indeed, if \(2E>f\), the maximum must be repeated by reduction of (2) modulo \(\ell\). If \(2E=f\) it is known directly from \(f\). In both cases the correct formula is
\[
       E=\max\left(\lceil f/2\rceil,\ \max_{\alpha\ \mathrm{present}}e\right)
\]
with the empty maximum zero.

Reducing (2) modulo \(M\) determines \(v\bmod M\) up to at most four choices. For \(M=1\) there is one choice. Otherwise any two possibilities have equal squares modulo \(M\). For odd \(\ell\), at most one of the difference and sum can be divisible by \(\ell\). For units at \(\ell=2\), at least one of the two has valuation one, so the possible units are fixed up to sign modulo \(M/2\) when \(M\ge4\), giving at most four lifts. The modulus 2 is immediate. For fixed \(d\) there are at most two choices of \(\lfloor v/M\rfloor\bmod\ell^f\). This gives at most eight possibilities for \(v\bmod\ell^{2E}\), and then (2) recovers \(a\bmod\ell^f\).

The cost moment of the symbols is uniformly bounded. Choosing a minimizing representative for each symbol gives
\[
 \sum_\alpha c_\alpha^{-s}\le
 Z_s:=\zeta(s)\sum_{t\ge1}F(t)^{-s}
     =\zeta(s)\prod_p(1+\zeta(s)p^{-s})<\infty .
\]
For a fixed exponent two different symbols cannot select the same representative. The sum over **all** finite multisets at this prime, including the pivot and the residue choices, is at most
\[
    8\zeta(s)\prod_\alpha (1+\zeta(s)c_\alpha^{-s})
    \le 8\zeta(s)\exp(\zeta(s)Z_s)=:K_s.
\]
The second zeta factor inside the product sums all positive multiplicities. This is a positive series, so exhaustion by finite products is valid. For each represented numerator choose one minimizing representation and pivot list. The chosen local records determine at most \(b/D\) numerators by the Chinese remainder theorem, once the residue choices have been specified. Summing their weights proves (1).

## What a counterexample would still need

The cost is independent of the position of a multiple in the word. It permits arbitrarily large lifts of its cofactor by multiples of \(\ell^{2e}\) at no extra charge. It also discounts repeated local data and exponents of large powers. Nevertheless (1) supplies no bound on the large-cost part of the series at \(s=0\). In particular, even if every admissible numerator terminated, (1) would be consistent with almost all of them requiring cost at least \(\ell^{1-o(1)}\).

The role of the pivot digit is real. For a prime \(\ell\equiv1\bmod4\), fix a nonpivot root \(\ell\). For each nonzero \(A\bmod\ell\) choose a unit \(v\) with
\[
                    1+v^{-2}\equiv\ell A\pmod{\ell^2}.
\]
The first digit exists since \(-1\) is a square. Varying a lift by \(\ell j\) changes the second digit by \(-2j v^{-3}\) modulo \(\ell\), hence every target occurs. Add multiples of \(\ell^2\) to \(v\) until \((\ell,\ell v)\) is strictly greedy. One can append arbitrarily many sufficiently separated larger roots prime to \(\ell\). These are actual terminating words with exactly one power of \(\ell\) in the reduced denominator, having the same nonpivot data and every possible nonzero value of \(a(b/\ell)^{-1}\bmod\ell\). The rest of the denominator varies. Thus the local congruence alone does not remove the digit cost, and this example makes no assertion about a fixed prime denominator.

## Finite verification

The [exact replay](../../experiments/analytic/check_moment.py) tested 8,471 local records from 2,517 finite reciprocal-square sums, including a four-lift case and 422 cases with repeated symbols. It separately checked 1,108 strict words realizing every nonzero target in the pivot example for the tested primes. See [the output](../../experiments/analytic/moment.log). These tests concern the arithmetic and finite examples. They do not check the asymptotic theorem or compute the minimum across all possible expansions.
