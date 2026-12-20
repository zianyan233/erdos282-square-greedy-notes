# A search using formal expansions with changing degrees

The cubic argument in [FROBENIUS.md](FROBENIUS.md) concerns a fixed map. Here the degrees and coefficients of the proposed roots can change at every step, with no map on the parameter. The test looks for an identity at infinity that could specialize to a rational counterexample.

## Two extraction rules

Put \(z=t^{-2}\). Start with a rational function

\[
                 R=s^2 z^m A(z)/B(z),\qquad A(0)=B(0)=1,\quad s>0
\]

over the rationals. Initially \(s=1\). To obtain a polynomial root \(N(t)\) with \(N-R^{-1/2}=o(1)\) as \(t\to+\infty\), there is exactly one candidate. Truncate the positive square root of \(B/A\) through \(z^{\lfloor m/2\rfloor}\), calling the result \(P(z)\). Then \(N(t)=t^mP(z)/s\). The remaining difference must be nonnegative for all large \(t\).

The second rule permits \(0\le N-R^{-1/2}<1\) for all large real \(t\), with the extra requirement \(N(0)\in\mathbb Z\). All the positive powers are forced as before. When \(m\) is even, round the constant up to an integer. If it is already integral but the first omitted term of \(R^{-1/2}\) is positive, add one. When \(m\) is odd and the polynomial part is too small, adding one would make the next remainder have leading order \(t^{-3m}\). Its inverse square root would have nonintegral leading exponent \(3m/2\), so no polynomial continuation is possible. The code records this as a negative residual for the unshifted candidate.

The second rule is appropriate, for example, for roots required to take integral values on all sufficiently divisible integer parameters at each fixed step. It gives no such restriction for a single isolated rational specialization.

With \(P\) adjusted according to the chosen rule, form the exact residual

\[
              R-N^{-2}=s^2 z^m\,\frac{A P^2-B}{B P^2}.
\]

A zero numerator gives a finite expansion. If the first nonzero term of \(AP^2-B\) is \(d z^\ell\), the next step requires \(d>0\) to be a rational square. Otherwise it cannot have a positive root with rational leading coefficient. When this holds, replace the data by

\[
       \big(m+\ell,\ (AP^2-B)/(d z^\ell),\ BP^2,\ s\sqrt d\big)
\]

in the order \(m,A,B,s\).

## Detecting infinite formal series that cannot specialize

Suppose at some step

\[
        R=\frac1{N^2-D^2},\qquad D\in\mathbb Q[t],\qquad
        D\mid N,\qquad 2\deg D<\deg N
\]

with \(D\) of positive leading coefficient. Direct multiplication gives

\[
 R-\frac1{N^2}=\frac1{N_1^2-D_1^2},\qquad
             N_1=\frac{N^2}{D}-\frac D2,\qquad D_1=\frac D2 .
\]

The quotient \(N_1/D_1=2(N/D)^2-1\) is again a polynomial and \(\deg N_1=2\deg N-\deg D\). The degree inequality ensures \(N-R^{-1/2}=o(1)\) with positive difference eventually. Thus this recurrence supplies the entire future of the first extraction rule. For the second rule the script uses this certificate only if \(D(0)=0\), so all later constant terms vanish and no rounding disturbs the recurrence.

At a fixed rational \(t\) with \(D(t)\ne0\) put \(u_j=N_j(t)/D_j(t)\). Then \(u_{j+1}=2u_j^2-1\). Its 2-adic valuation is zero after a step from a nonnegative valuation, and is \(1+2v_2(u_j)\le-1\) after a negative valuation. Zero values of \(u_j\) already disqualify a positive root. Consequently \(v_2(N_j(t))=v_2(D(t))-j+v_2(u_j)\) becomes negative. If \(D(t)=0\), then \(N(t)=0\). Either way there is no specialization giving all positive integers. This handles entire infinite formal expansions, including examples with nonconstant \(D\).

## Exact search

Run the [Python script](formal.py) from the workspace root with the command below. The output is in [formal.log](formal.log).

    python3 inverse/formal.py

With both constant coefficients fixed at 1, all other coefficients of \(A,B\) vary independently over the indicated integer range. Degree bounds allow zero top coefficients and common factors. Counts are for tuples with repetitions of the same rational function allowed.

| Initial \(m\) | Degree bound | Coefficients | Tuples per rule |
|---|---|---|---:|
| 1 | 2 | \([-8,8]\) | 83,521 |
| 1 | 3 | \([-3,3]\) | 117,649 |
| 2 through 7 | 2 | \([-5,5]\) | 87,846 |

Each rule was tested on 289,016 tuples. The script uses exact fractions and checks the Pell certificate by polynomial division and a polynomial square test.

| Rule | Finite | Negative residual | Nonsquare | Pell | Unresolved after seven steps |
|---|---:|---:|---:|---:|---:|
| Vanishing discrepancy | 1,532 | 175,352 | 111,381 | 751 | 0 |
| Integer constant | 1,610 | 149,954 | 136,876 | 576 | 0 |

No conclusion about arbitrary greedy orbits follows from this finite search.
