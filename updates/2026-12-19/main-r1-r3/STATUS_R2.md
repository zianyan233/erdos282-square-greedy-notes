# Erdős 282, reciprocal squares, Round 2

**OPEN_PARTIAL** · 19 December 2026

No nonterminating rational has been proved. The results leave open both the unconditional and truncated-Vojta versions of the proposed disproof. No comparator axiom or instance of OMA.disproof has been added.

Write \(N\) for the final root, including \(N=\infty\) for a nonterminating expansion. The strongest bounds are unconditional **paper** results, with selected parts checked in Lean.

| Population | What is proved |
|---|---|
| Reduced inputs with denominator at most \(Q\), both windows | Density zero of \(N\le Q^{9/4+o(1)}\). Power saving for each fixed \(x<9/4\), including a count \(Q^{1.99+o(1)}\) through \(Q^{2.22}\). |
| Every sufficiently large inert prime \(q\) | Power saving for \(N\le q^{2.564}\) in both windows. A positive proportion in \([1/20,1/12]\) have \(N>q^{3.01}\). |
| Every balanced pair \(q=\ell_1\ell_2\) in the stated band | Power saving for \(N\le q^{12/5}\). |
| Almost all denominators, including balanced and staggered inert products in fixed bands | A positive proportion in \([1/20,1/12]\) have \(N>q^x\) for each fixed \(x<27/8\). |
| Almost all inert primes and products with a sufficiently dominant inert prime | A positive proportion in the same interval have \(N>q^x\) for each fixed \(x<729/173\), including \(x=4\). |

For both almost-all statements the exception is \(O_x(Q^{1-\delta})\) denominators in \([Q,2Q]\) for some \(\delta>0\). Positive proportion does not say that the complementary fraction tends to zero. For the inert primes in the last row, even if the last \(q\)-multiple is below the cutoff, a subsequent finite stop on the selected inputs requires earlier prime factors of product \(>q^{0.97}\) to recur after that multiple.

Under bounded-degree truncated Vojta, the true denominator gives a cost per failed quartering triple. After long runs no new quartering can start at any fixed gap. This extends the late-bin sum to a slowly growing allowance on the excess length. Unbounded excess outside that allowance and arbitrarily far post-departure termination in the singular family remain possible under the estimates.

**Verification passed.** The clean rebuild checked 89 public theorems in 20 Lean modules, including 47 new declarations. The allowed standard axioms suffice. All four generated Lean certificates regenerated exactly and the Python replays passed. The asymptotic counts and external height comparisons remain paper arguments.

[Full report](REPORT_20261219_R2.md) · [Lean files](proofs/) · [Verification script](verify_r2.sh) · [Verification log](verify_r2.log)
