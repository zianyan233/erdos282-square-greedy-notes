# How many starting rationals give the same final record?

Take distinct reduced inputs \(p_0/q\) in \(I=[1/20,1/12]\) with a finite greedy expansion of at least two terms. Let \(N,K\) be the penultimate and final roots. Write
\[
 C(q)=\prod_{p\mid q}p^{\lceil v_p(q)/2\rceil},\qquad
 H=\operatorname{lcm}(C(q),\text{all roots before }N),\qquad
 D=\mathcal D_2(m-2),\quad W=H/D.
\]
Thus \(D\) consists of the full prime powers at solitary inert maxima among the earlier roots, excluding primes dividing \(q\). The minimal choice of \(H\) gives \((D,W)=1\). Also \(q\mid W^2\) since \(q\mid H^2\) and \((D,q)=1\).

**Paper results.** There are two different counts.

1. For a fixed record \((H,N,K)\), even allowing the input denominator to vary, the number of inputs is at most
   \(\exp(O(\log H/\log\log H))\) as \(H\) grows. The order of the logarithm is sharp on an infinite sequence, even with \(q,D\) fixed within each fiber.
2. For \(W\le Y\) there are at most \(Y^{2+o(1)}\) distinct inputs over **all** denominators. For any one denominator \(q\) there are at most
   \[
              \left\lfloor Y/C(q)\right\rfloor Y^{1+o(1)}.
   \]
   In particular the bound is uniform in \(q\). The only possible one-term input in \(I\) is \(1/16\), excluded from the definitions.

The asymptotics are proved below. [FiberFamily.lean](proofs/FiberFamily.lean) verifies the weighted subset inequality, one-step greedy estimate and reduction of the example. [Fiber.lean](proofs/Fiber.lean) verifies the clearing, isolation, residue, grouping and exponent inequalities for the second result.

## Counting earlier roots for a fixed record

The first root is 4 or 5. The second, if present, is at least 7. Indeed after 4 the remainder is at most \(1/48\), and after 5 it is less than \(1/16-1/25\). The usual greedy reversal
\[
                n_i/4 \le (n_{i+1}/4)^{2/3}
\]
follows from \(1/n_{i+1}^2<(n_i-1)^{-2}-n_i^{-2}\le4/n_i^3\) for \(n_i\ge4\). The upper gap holds at the first root. The second root exceeds its predecessor by at least two. Inductively, at any root \(n_i\ge7\) the gap implies \(n_{i+1}>n_i^{3/2}/2>n_i+1\), so the preceding candidate at the next step remains available.

All earlier roots divide \(H\). Put \(L=\log H\). Their number is \(O(\log L)\) and, numbering them from the largest with \(j=0\), their log sizes are at most
\[
         \log 4+\delta_j L,\qquad \delta_j=(2/3)^j .
\]
For primes \(\le\sqrt L\), all exponent lists together cost \(O(\sqrt L(\log L)^2)\) in the logarithm of the count. Label the occurrences of each larger prime in \(H\), with multiplicity. There are \(M\le 2L/\log L\) labels. A divisor at position \(j\) can be encoded by a subset of at most
\[
               k_j=\lfloor 2(\log 4+\delta_j L)/\log L\rfloor
\]
labels, using the first labels of each prime. Reuse of labels between positions is allowed. For \(0<z\le1\) the number of subsets of size at most \(k\) is at most \((1+z)^M z^{-k}\), by weighting each subset by \(z^{\#\text{labels chosen}}\) (`FiberFamily.masks`). With \(z=\delta_j\), summing the logarithms gives
\[
 \sum_j \big(M\delta_j + j k_j\log(3/2)\big)
       \ll L/\log L,
\]
since \(\sum_j(1+j)\delta_j<\infty\) and \(j\ll\log L\). The choice of length is absorbed. A full word fixes the input by summation. The same count works for lists of **parts** of earlier roots dividing a fixed integer \(H_0\), provided both the largest earlier root and \(H_0\) are at most \(\exp L\). This variant lets us encode roots before knowing \(H\).

## Many numerators with identical denominator and record

Let \(R\) be the product of the first \(s\) primes greater than 3. Take \(M\ge64\) the least power of 8 exceeding \(R\) subject to that lower bound. Put
\[
            V=R^6,\qquad W=2M^{16}V,\qquad H=3W,\qquad q=W^2 .
\]
For each \(d\mid R\), take the five roots
\[
                  4,\quad Md,\quad 3M^4,\quad 3M^8,\quad 3W .
\]
The square of each successor exceeds the cube of its predecessor. By backward induction the tail beginning at \(a\) has sum at most \(2/a^2\), strictly less than \(1/(a-1)^2\) by `FiberFamily.gap`. Thus these are the actual greedy words. The sum lies between \(1/16\) and \(1/16+2/64^2\), inside \(I\).

Multiplication by \(H^2\) gives the complementary squares
\[
        (3W/4)^2+(3W/(Md))^2+(2M^{12}V)^2+(2M^8V)^2+1 .
\]
The sum is divisible by 9 because \(M^2\equiv V^2\equiv1\bmod9\). All terms except the last are divisible by \(W\). Hence division by 9 gives a numerator coprime to \(W^2\) (`FiberFamily.family`). Since \(3\nmid W\), the minimal clearing root is \(3W\) and the only solitary inert debt outside \(q\) is 3. Only \(Md\) varies and its contribution is strictly decreasing in \(d\). The \(2^s\) numerators are distinct. The elementary prime size bound \(p_s\ll s\log(2s)\) gives \(\log H=O(s\log(2s))\), proving sharpness in order. [burn.py](experiments/burn.py) checks 128 numerators for one 1168-bit denominator. These examples have composite denominators.

## Counting distinct inputs directly when \(W\) is bounded

By [FinalFive.rigid](proofs/FinalFive.lean) and the quotient identities, each ending has
\[
 W=ab,\quad c\mid W,\quad N=DaQ,\quad K=DWQ/c,\qquad
 Q^2\mid F=b^2+c^2,\qquad D\le N\le 2W^2+1.
\]
All primes of \(Q\) are \(1\bmod4\). Fix \(W\le Y\). Choosing \(a,b,c,Q\) costs \(Y^{o(1)}\) by divisor bounds. In particular \(Q\ll Y\) and \(H\ll Y^3\). Write \(D=ZU\) where \(Z\) contains all full prime powers of exponent at least two and \(U\) is the squarefree part supported on primes of exponent exactly one. Put \(z=\log_Y Z,\ y=\log_Y U\), so \(z+y\le2+o(1)\). For counting, use dyadic boxes throughout. The weight errors are \(o(1)\) and the number of boxes is subpower.

There are at most \(Y^{z/2+o(1)}\) choices of \(Z\) because any powerful integer is a square times a cube and \(\sum_{j\ge1}j^{-3/2}<\infty\). Each prime in \(U\) occurs in exactly one earlier root, to the first power. Write the earlier roots
\[
           n_i=h_i d_i,\qquad h_i\mid WZ,\qquad
           \prod_i d_i=U,\qquad (d_i,d_j)=1\ (i\ne j).
\]
The lists of \(h_i\)'s cost \(Y^{o(1)}\) by the parts version of the preceding count with \(\exp L=3Y^3\). This is uniform in the unknown \(U\). Define the known integers \(A_i=QWZ/h_i\). Each is coprime to \(U\) by the support of \(Q\) and the minimal choice of \(H\).

Clearing by \((HQ)^2\) gives
\[
       U^2\ \Big|\ \sum_i A_i^2(U/d_i)^2+F,\qquad
       d_i^2\ \Big|\ A_i^2(U/d_i)^2+F.                      \tag{1}
\]
Indeed \(q\mid W^2\) and at \(d_i^2\) all other earlier terms vanish. These are `Fiber.outside`, `prefix_scale` and `isolate`. This uses the full squares of the moduli at the simple primes. Testing only quadratic characters would discard information.

It remains to specify the \(d_i\)'s at cost \(Y^{y/2+o(1)}\). A given product can be assigned to \(O(\log\log Y)\) slots in \(Y^{o(1)}\) ways, since it is squarefree and has \(O(\log Y/\log\log Y)\) prime factors. If \(U=1\) there is nothing to do.

* If some \(d_i\ge U^{1/2}\), give the product of the others and their assignment. The remaining \(d_i\) divides the now known positive integer in (1), which is polynomial in \(Y\). Divisor choices finish.
* Otherwise select a set of indices with product \(B\) of weight \(t=\log_Y B\in[y/4,y/2]\) (`Fiber.balance`). A single index of weight at least \(y/4\) works, or accumulate smaller ones. Specify \(B\) and its assignment. For \(X=U/B\) and each selected \(i\),
  \[
               (A_i B/d_i)^2 X^2\equiv-F\bmod d_i^2 .
  \]
  The coefficients are units, so all completions have the same \(X^2\bmod B^2\) (`Fiber.regroup`, `residue`, `join`). The residue is a unit whenever a completion exists. There are at most \(2^{\omega(B)}=Y^{o(1)}\) classes for \(X\), since \(B\) is odd and squarefree. Each class costs at most \(Y^{\max(y-3t,0)+o(1)}\) choices as \(X\) has size \(Y^{y-t}\). Assign the primes of \(X\) to the remaining slots.

The total exponent for \(Z\) and all the \(d_i\)'s is at most
\[
             z/2+t+\max(y-3t,0)\le(z+y)/2\le 1+o(1)
\]
in the second case (`Fiber.cost`), and the same upper bound holds in the first. Now \(D\), the whole word and therefore the reduced input are determined. Sum over \(W\), or only multiples of \(C(q)\) for a given \(q\).

This handles multiplicity directly, improving on applying a fiber bound to the \(Y^3/(\log Y)^{3/4}\) necessary-record estimate in [STATUS_FINAL5.md](STATUS_FINAL5.md). It leaves the unrestricted height question open. For a prime denominator \(q\), already \(Y\ge q\) is necessary for any record and the bound \(Y^{2+o(1)}/q\) alone gives no power saving over \(q\) there.
