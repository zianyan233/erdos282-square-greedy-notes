# Erdős #282 (square denominators): pause checkpoint

**Status: OPEN_PARTIAL.** This update records an elementary paper argument and finite exact checks. No new Lean acceptance, solution, or disproof is claimed for the [original square variant](https://lefttosolve.com/p/Erdos282.erdos_282.variants.sq) or for the initial value 1/2.

## Short positive unit returns are sparse at fixed denominator

**Claim.** Fix k ≥ 1 and a bound on the number of initially forbidden roots. Among reduced input fractions a/b in (0,1] with fixed b, at most b^(1−(2/3)^(k−1)+o(1)) distinct numerators can reach a positive unit fraction within k exact least-unused reciprocal-square choices, as b tends to infinity. This also holds after a fixed prescribed finite prefix, for initial numerators with denominator b that realize that prefix.

**One step.** For any root n whose subtraction leaves a positive remainder, put g = gcd(b,n²), b₀ = b/g, n₀ = n²/g, and D = a n₀ − b₀. The raw remainder is D/(b n₀), and gcd(D,b₀n₀)=1. Therefore the exact reduction factor is d = gcd(D,g). A positive unit successor requires D = d, so n₀ divides b₀+d. Given b, there are at most τ(b)² pairs (g,d) with d | g | b, and at most max_{1≤t≤2b} τ(t) choices of n₀ for each pair. Each tuple fixes a (and fixes n if the square condition holds), hence the count is b^o(1).

**Several steps.** It suffices to bound the count for a hit at exactly k and then sum over hit times. Set ε = (2/3)^(k−1), ηⱼ = (ε/2)(3/2)^j, and Sⱼ = ∑_{i<j}ηᵢ for the k−1 roots preceding the final subtraction. If j is the first root exceeding b^ηⱼ, the least-unused rule forces the pre-step remainder to be O(b^(−2ηⱼ)): among consecutive eligible roots, at most the initial forbidden count plus j are unavailable. For each exact word of the first j roots the remainder is the starting a/b minus a fixed rational. The admissible integer a thus lie in an interval containing O(b^(1−2ηⱼ)) integers (all these ηⱼ are at most 1/3). There are at most b^Sⱼ such words, and 1 + Sⱼ − 2ηⱼ = 1−ε.

If there is no oversized prefix root, there are at most b^S₍ₖ₋₁₎ = b^(1−ε) words. For each word the reduced pre-final denominator is a divisor of lcm(b,n₀²,…,nₖ₋₂²) ≤ b³, and its numerator is injective in a at fixed denominator. The elementary uniform bound τ(t) = t^o(1) in the preceding one-step argument gives only b^o(1) possible numerators per word, including the divisor choices. This proves the estimate. For a fixed verified prefix, every reduced denominator just after the prefix divides b times a fixed square least common multiple, so there are b^o(1) possibilities, each O(b). For each, the new numerator is injective in the original a, and the prefix adds only a bounded number of forbidden roots. Applying the estimate and summing over those denominators leaves the exponent unchanged.

**What remains open.** Density zero across numerators as the denominator b varies does not exclude any specified input. A positive unit fraction is not the same as zero or a guaranteed terminal state. This argument gives no decision for 1/2 and proves no general termination claim.

The companion [integer replay](../verification/verify_pause_checkpoint.js) checks the exact one-step cancellation and divisibility formulas. It does not verify the asymptotic proof.
