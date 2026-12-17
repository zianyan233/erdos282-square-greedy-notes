# Independent checks and Lean prototype

`proofs/GreedyTransfer.lean` imports the exact upstream module. The name `OMA.Transfer.disproof_of_orbit` states a **conditional** criterion. It takes infinite rational data and uses `¬ (type_of% @Erdos282.erdos_282.variants.sq)` as its conclusion. It does not produce such data. The open upstream declaration is never invoked as a proof.

## Boundary checks

- Index i here names the choice made from r_i. The upstream function at i returns r_{i+1}.
- The strict ordinary upper bound requires that the preceding root was available or already known to be too small as a denominator. For x=1/2 the selected roots start 2,3,4. The remainder before root 4 is 5/36, larger than 1/9. The intervals proposed in the inverse certificate are sufficient but need not describe the early choices of every trajectory.
- Once the ordinary upper bound holds at n≥4, the next remainder is less than 1/n², since (2n−1)<(n−1)². Consequently this interval rule propagates. An infinite trajectory must eventually have an ordinary choice of root ≥4. Remove an initial root 1 if present. If the first remaining root is 2, the input after removal of 1 is below ζ(2)−1, so the algorithm cannot use every root from 2 on. If it is 3, that input is below 1/4, while the sum of every root from 3 on is at least the integral 1/3. Either case forces a skip leading to a root ≥4. If the first remaining root is itself ≥4, its choice is already ordinary.
- An inequality of the form n_{i+1} ≥ c n_i^{3/2} gives only a lower bound for the logarithmic growth of arbitrary greedy words. Upper bounds need arithmetic hypotheses.

## Normalization and defect

Represent the current remainder as a/M² with M minimal, equivalently every d dividing M with d² dividing a is 1. Write n=e g and M=m g for g=gcd(n,M). For a strictly positive subtraction let b/N² be the next minimal representation. Then
\[
 a e^2=m^2+d^2b,\qquad M e=d N,\qquad d\mid g,\qquad
 \gcd(d,me)=\gcd(b,e)=1.
\]
Indeed d² is removed from a e²−m² over (M e)². A prime dividing d and e would divide m. A prime dividing d and m would have its square dividing a, contradicting minimality. Thus d divides g. The identity M n = g d N gives an exact product with fixed initial M. The defect s=n²−1/r satisfies a s=(g d)² b, and modulo rational squares each consecutive defect is the quotient of remainders. If a=p² and the choice is strict and ordinary, g≤np−M<p and pe>m, so d² b=(pe−m)(pe+m)>pe≥n. In particular n<p² b.

## Dyadic rigidity

For two consecutive defects s=(u/v)² and t and roots n,m, the equation m²=n⁴/s−n²+t gives
\[
 (2uvm)^2-(2v^2 n^2-u^2)^2=4u^2v^2 t-u^4.
\]
If the right side has absolute value less than 2v² n²−u² then both squares are equal. This gives t=s/4. For coprime u,v the midpoint equation forces v=1 and 2 dividing u. No arithmetic height assumption on t is needed. Starting at s_0=u² for u a positive integer, k consecutive strict tests
\[
 |4s_i s_{i+1}-s_i^2|<2n_i^2-s_i
\]
force 2^k dividing u and s_k=(u/2^k)². This gives a quantitative escape index for a rigid run. Falling outside the test does not imply termination or nontermination.
