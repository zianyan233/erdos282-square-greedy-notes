# A power bound for the three-tail equation

This paper argument uses the [four-term exceptional locus theorem in the OpenAI collection](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/MinimalFourTermException.lean#L283-L385), in the precise form described below. The comparator file specifies the statement. The [formalization scope](https://github.com/openai/math/blob/main/lean/docs/383.md) points to the accompanying results. We use them as external mathematical inputs. We have not rebuilt that development in the formal-conjectures project. There is also a derivation from sharp higher abc and truncated Vojta at the end.

## Theorem H

For positive integers \(a,b,c,x,y\) with \(4ac\ne b^2\) and
\[
                  a x^4-b x^2+c-b y^2=0,                       \tag{1}
\]
put \(H=\max(a,b,c)\). There are **absolute** constants \(\eta>0\) and \(C>0\) such that
\[
                        H\ge C x^\eta.                           \tag{2}
\]
The exponent can be taken to be
\[
  \eta=\min(10/79,\ 2/\max(1,D)),
\]
where \(D\) is the total degree of the product of the exceptional equations at radical coefficient \(9/8\), in the two-variable affine chart specified below. The cited theorem gives computability of those equations. We did not compute \(D\), and no practical threshold is claimed.

**Proof.** Use the four coordinates in (1). Their common gcd divides \(c\). The projective log height \(h\) and log radical \(R\), counting once each prime at which the valuations are not all equal, satisfy
\[
 h\ge 4\log x-\log H,\qquad R\le\log(abcxy)\le 3\log x+\tfrac72\log H+\tfrac12\log2,
\]
since \(y^2\le 2Hx^4\). In the chart \([1:u:v:-1-u-v]\) with all entries nonzero, the cited result gives \(h\le(9/8)R+O(1)\) on rational points off the finite union of exceptional curves. This implies
\((5/8)\log x\le(79/16)\log H+O(1)\), giving the first exponent.

For completeness the exceptional curves are specified by the following conditions. If \(m\) is the plane degree and \(r\) counts distinct geometric points of the normalization above the four coordinate lines, the test is genus zero with \(m\ge(9/8)(r-2)\), or genus one with \(m\ge(9/8)r\). Their product equation \(P\) can be scaled to have integer coefficients. Put
\[
   z=\frac{b}{a x^2},\qquad \lambda=\frac{ac}{b^2},\qquad
   (u,v)=(-z,\lambda z^2).
\]
For every \(\lambda\ne0,1/4\), the parabola \(v=\lambda u^2\) has degree 2, genus 0, and exactly four marks. They are \(0,\infty\) and the two distinct roots of \(1-z+\lambda z^2\) on the parameter line. Thus \(2<(9/8)(4-2)\), so **no such parabola is a component** of the exceptional set. The closures are irreducible, and the chart deletes only finitely many points of the parabola.

In particular
\[
       (aT^2)^D P\left(-\frac b{aT},\frac c{aT^2}\right)
\]
is a nonzero polynomial in \(T\) with integer coefficients of modulus at most \(\|P\|_1 H^D\). Each term of bidegree \((i,j)\) contributes \((-b)^i c^j a^{D-i-j} T^{2D-i-2j}\) times its coefficient. If the point is exceptional then \(T=x^2\) is a root. Cauchy's bound gives \(x^2\le1+\|P\|_1 H^D\), which gives the second exponent. A constant nonzero \(P\) has no exceptional points. This proves (2). ∎

The singular case is essential. For \(a=1,b=4,c=4\), all sufficiently large even \(x\) give \(y=x^2/2-1\). This is exactly the degeneration present in the greedy-square problem.

## Consequences for arbitrary rational sums of reciprocal squares

Let \(r_i=\sum_{j\ge i}n_j^{-2}\) with \(\sum n_j^{-2}=p/q\) rational. The pointwise calculation also works in a finite word with three consecutive positive incoming remainders. Write
\[
 A_i=q\left(\prod_{j<i} n_j^2\right)r_i,\qquad
 s_i=n_i^2-1/r_i=A_{i+1}/A_i,\qquad P_i=\operatorname{num}(r_i).
\]
Then the triple \((a,b,c)=(A_i,A_{i+1},A_{i+2})/\gcd(A_i,A_{i+1},A_{i+2})\) satisfies (1) with \(x=n_i,y=n_{i+1}\). The gcd is \(\gcd(A_i,q\prod_{j<i} n_j^2)\), since it already equals the two-term gcd and divides \(A_{i+2}\). In particular
\[
 \boxed{ \quad s_{i+1}=s_i/4\quad\text{or}\quad
       P_i\max(1,s_i,s_i s_{i+1})\gg n_i^\eta .\quad }            \tag{3}
\]
The left side of the inequality is the intrinsic primitive coefficient height. In the exceptional step \(2 n_{i+1}\sqrt{s_i}=2n_i^2-s_i\). The reduced fraction for \(\sqrt{s_i}\) has denominator one by clearing denominators, and its numerator must be even. No infinite tail can consist of exceptional steps since positive integer squares cannot be quartered indefinitely.

**A uniform gap in the growth exponent.** Every infinite convergent rational sum of reciprocal squares satisfies
\[
             \liminf_{i\to\infty}\frac{\log n_{i+1}}{\log n_i}
                         \le 2-\eta/16.                           \tag{4}
\]
Suppose the liminf were greater. Write \(\rho=2-\eta/16>1.9\), \(w_i=\log n_i,\ B_i=\sum_{t<i} w_t\). Then eventually \(w_{i+1}\ge\rho w_i\), \(B_i\le w_i/(\rho-1)+O(1)\) and \(r_i\le2/n_i^2\) by a geometric estimate. Thus \(\log A_j\le 2(B_j-w_j)+O_q(1)\). For \(j=i,i+1,i+2\) respectively the upper bounds on \(B_j-w_j\) are
\[
     \rho^{j-i}\frac{2-\rho}{\rho-1}\,w_i +O(1).
\]
For the last inequality use \(B_i+w_i-(\rho-1)w_{i+1}\). Now \(2\rho^2(2-\rho)/(\rho-1)<\eta\), so even the unnormalized triple is too small. Equation (3) would force every late step to be exceptional. This proves (4). In particular, bounded positive defects on an infinite tail are impossible since they imply \(n_{i+1}\gg n_i^2\). This strengthens the [Round 1 tests](../../inverse/cubic.md) in precisely their near-quadratic range.

**Geometric mean.** In fact
\[
          \liminf_i\left(\prod_{j<i} n_{j+1}/n_j^2\right)^{1/i}=0.
\]
A positive lower bound would give \(w_i\ge B_i+i\log\theta\) eventually for some \(0<\theta<1\), by the exact product \(n_i/(n_0\prod_{j<i}n_j)\). Then \(B_i+(i+1)\log\theta\) eventually is positive and at least doubles, since \(w_i\to\infty\) and \(B_i/i\to\infty\). Also \(w_{i+1}-w_i\ge B_i+(i+1)\log\theta\) eventually, so \(n_i^2 r_i\to1\). It follows that \(\log A_i=O_q(i+1)\), contradicting (3) at the infinitely many nonexceptional indices.

**LCM form.** For a fixed integer \(k\ge2\) define
\[
 M_{i,k}=\frac{\operatorname{lcm}_{j<i-k}n_j\ \prod_{i-k\le j<i}n_j}{n_i}.
\]
For any infinite rational greedy word, infinitely many \(j\) satisfy
\[
                   M_{j,k}\gg_q n_j^{\eta/20}.                   \tag{5}
\]
Indeed \(n_{i+h}^2r_{i+h}\le2\) eventually. For \(0\le h\le2\) the corresponding primitive coefficient is
\[
 \operatorname{den}(r_i)\left(\prod_{j=i}^{i+h-1} n_j^2\right)r_{i+h}
 \le 2q M_{i+h,k}^2,
\]
as in [Round 1](../../inverse/cubic.md). Also \(w_{i+h}\le(9+o(1))w_i\) for \(h\le2\). One can use \(B_i\le2w_i+o(w_i)\) by reverse growth and \(w_j\le B_j+O_q(1)\) from the positive remainder denominator, giving \(w_{i+2}\le6 w_i+o(w_i)\). Now apply (3) at infinitely many indices. Large values in (5) are quite compatible with many new primes at each step.

## Alternative proof using only the two larger comparison statements

To see why this works even without classifying exceptional curves, assume a sequence violating every power in (2). Then \(x\to\infty,\ H=x^{o(1)}\). The [sharp higher abc inequality](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SharpHigherABC.lean#L50-L63) forces a fixed nonzero polynomial in \((-z,\lambda z^2)\) to vanish, since \(4>(9/8)3\). The integer root bound above forces the substitution polynomial to vanish identically along each of these parabolas. Only finitely many \(\lambda\) can do that, so pass to a fixed nonsingular \(\lambda\).

Put \(T=1/z,\ U=T y/x\). Then \(U^2=T^3-T^2+\lambda T\). On the projective line use the reduced divisor of the three distinct roots and infinity. Its log canonical degree is two. The [truncated Vojta inequality](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292) on rational \(T\), off finitely many points, gives
\[
       (2-\epsilon)h(T) \le \log\operatorname{rad}(\operatorname{den} T)
                +\log|\operatorname{num} U|+O_\lambda(1).
\]
Indeed away from the finitely many bad primes every finite root contact divides the numerator of \(U\). Here \(h(T)=(2+o(1))\log x\), \(\operatorname{den}T\le b\), and \(U=a x y/b\) has numerator \(\le a x y=x^{3+o(1)}\). This contradicts the estimate for \(\epsilon<1/2\). No varying exceptional divisor is used.

For the direct terminal question (3) loses force at ordinary \(3/2\) growth, where one may have \(s_i\asymp n_i\) and \(s_{i+1}\asymp n_i^{3/2}\). It is a restriction on possible infinite rational expansions and on positive triples within terminating words. It gives no upper bound on \(N\).
