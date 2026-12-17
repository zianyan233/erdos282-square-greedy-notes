# Improving the height-counting exponent to 37/20

Use the notation and preliminary estimates (2)–(4) of [the global counting argument](../global/findings.md). This extension uses an extra matching of pair labels disjoint from the chosen CRT bin. All asymptotics below first fix the endpoint margin \(\eta>0\).

**Claim.** Among reduced rational inputs \(p/q\) in the two admissible intervals with \(q\le Q\), the number terminating with largest square root \(N\le Q^{37/20}\) is \(o(Q^2)\). In the windows with fixed endpoint margin, the bound is \(O_\eta(Q^{2-1/10000+o_\eta(1)})\).

Set
\[
 x=37/20,\quad X=Q^x,\quad \sigma=1/10000,\quad S=Q^\sigma.
\]
The denominators with \(s(q)>S\) account for \(O(Q^2/S)\) inputs, by summing \(Q/h^2\) over \(S<h\le\sqrt Q\) and allowing \(O(Q)\) numerators per denominator. Henceforth \(U\le S\). We may treat \(0,1\) separately.

Use lower-case letters \(d,w,r,c\) for base-\(Q\) logarithms of \(D,W,R,C\) from the global argument. In particular \(c\le\min(d,1)\), since \(C\mid D\) and \(C\mid q\). Put
\[
 \ell=2x-d-w-2r\ge-o_\eta(1).
\]
The inequality follows from (3). This slack will pay for primes occurring in many roots.

## Pair labels disjoint from the largest root

Split \(R=R_0 R_2 R_3\). The factor \(R_0\) comprises primes at the largest root \(n_0\). The two others comprise primes absent there and present in exactly two, respectively at least three, smaller roots. Write \(W'\) for the product of full prime powers in \(W\) whose maximal exponent is *not* attained at \(n_0\). The decomposition gives
\[
 D W R^2 W'R_3\mid\prod_{i\ge1}n_i,\qquad
 D(W/W') R_0\mid n_0.
\]
Indeed every maximal exponent in \(W'\) occurs in at least two smaller roots. Taking base-\(Q\) logarithms, \(w'+r_3\le\ell+o_\eta(1)\) and \(r_0\le x-d-w+w'\). Therefore
\[
 r_2=r-r_0-r_3\ge \frac{d+w-\ell}{2}-w'-r_3
 \ge \frac d2-\frac{3\ell}2-o_\eta(1).                        \tag{A}
\]
For each pair \(s,t\ge1\) of distinct indices, let \(T_{st}\) be the product of primes of \(R_2\) occurring at that pair. These labels are pairwise coprime, and their product is \(R_2\). Labels meeting a vertex \(i>8\) cost at most
\[
 \log_Q\prod_{i>8}n_i\le L+o_\eta(1),\qquad L=3x(2/3)^9,
\]
by the reverse growth bound (2). Treat absent vertices among \(1,\ldots,8\) as having only labels 1.

## A common encoding with three choices

If \(D=1\), or some \(d_i\ge\sqrt D\), the large-label argument for (5) encodes all \(d_i\) at cost \(Q^{d/2+o_\eta(1)}\) after specifying \(U,W,R,(u_i)\). The total exponent is at most
\[
 \sigma+w/2+r+d/2+o_\eta(1)\le x+\sigma+o_\eta(1)<2.
\]
Here and below, powerful integers of size \(Q^w\) cost exponent \(w/2\), and the vertex divisor assignments cost \(o_\eta(1)\) by (2).

Otherwise divide the indices \(i\ge1\) into the three bins from the proof of (5), so every bin product \(A_j\le\sqrt D\). Let \(C_j\) be the corresponding part of \(C\). Write \(a_j=\log_Q A_j\) and
\[
 b_j=\log_Q(A_j^2/C_j),\qquad \sum_{j=1}^3 b_j=2d-c.
\]
Partition the edges of the complete graph on vertices \(1,\ldots,8\) into seven perfect matchings. Explicitly label the vertices by \(\infty\) and \(\mathbb Z/7\), and for each \(v\in\mathbb Z/7\) pair \(\infty\) with \(v\) and \(v+j\) with \(v-j\) for \(1\le j\le3\). Every finite pair determines its midpoint uniquely.

For bin \(j\), in each matching retain only the pairs whose two endpoints both lie outside that bin. Let \(h_j\) be the largest total \(\log_Q T_{st}\) among these seven retained matchings. Each pair avoids at least one bin. Averaging over the seven matchings and then summing over bins gives
\[
 \sum_j h_j\ge \frac{r_2-L-o_\eta(1)}7
 \ge \frac{d/2-3\ell/2-L-o_\eta(1)}7.                       \tag{B}
\]

Fix any bin \(j\) and a retained matching attaining \(h_j\). Denote by \(T\) the product of its labels. The following encoding permits a total exponent of at most
\[
 E_j=\sigma+w/2+r-h_j+\max(a_j,d-b_j)
 \le x+\sigma-\ell/2-h_j+\max(0,d/2-b_j),                \tag{C}
\]
up to \(o_\eta(1)\).

1. Specify \(U,W,R/T\), at cost exponent \(\sigma+w/2+r-h_j\). For each vertex \(i\), write \(v_i=u_i/T_{st}\) if \(i\) is an endpoint of a retained edge \(st\), and \(v_i=u_i\) otherwise. **Only these stripped divisors** are specified. Each divides the already known \(UW(R/T)\), because a prime in the matching occurs at precisely its two endpoints and with exponent one. Their range bounds \(v_i\le n_i\) give the required subpower cost by (2).
2. Specify \(A_j\) and its factors \(d_i,c_i\) within bin \(j\) at cost exponent \(a_j+o_\eta(1)\). For each such \(i\), both \(u_i=v_i\) and \(u_0=v_0\) are already known. The full CRT step of (5) therefore applies unchanged to \(Z=D/A_j\), modulo \(A_j^2/C_j\), at cost exponent \(\max(0,d-a_j-b_j)+o_\eta(1)\). Specify the remaining \(d_i\mid Z\) at subpower cost. This proves the stated cost for the first two steps.
3. For each retained edge \(st\), the two numbers \(n_s/T_{st}=v_s d_s\) and \(n_t/T_{st}=v_t d_t\) are now known. The matching property ensures no other missing factor occurs at either endpoint. Each prime in \(T_{st}\) has LCM exponent one and valuation at most one in \(q\), since it lies outside \(U\). The same argument as (4) gives
\[
 T_{st}\mid (v_s d_s)^2+(v_t d_t)^2.
\]
The right side is a positive integer at most \(2X^2\). Thus specifying each omitted label costs \(X^{o(1)}\) possibilities, with at most four such labels. All roots and hence the input have been recovered.

For clarity, the counting above uses dyadic ranges for the positive integer products \(D,W,R,C,A_j,C_j\) for all three bins and the at most 28 top pair labels. All are at most \(X^{O(1)}\). Record also the length, bin memberships, chosen bin and matching. This costs \(Q^{o_\eta(1)}\) possibilities by (2). Inside each class, replacing exact logarithms by the corresponding box endpoints changes (C) by \(O(1/\log Q)\), with a fixed number of logarithms. The bin and matching can be chosen separately for each actual tuple and included in its encoding. Neither the omitted labels nor the full integer \(D\) have to be specified precisely in advance.

## Averaging and exponent

If any \(b_j\ge d/2\), (C) already gives exponent at most \(x+\sigma+o_\eta(1)\). Otherwise the maximum in the upper bound of (C) equals \(d/2-b_j\) in all three bins. Average that bound and use (B) to obtain
\[
 \min_j E_j
 \le x+\sigma-\ell/2+\frac{2c-d}{6}
       -\frac{d/2-3\ell/2-L}{21}+o_\eta(1)
 \le x+\sigma+\frac16-\frac{1/2-L}{21}+o_\eta(1).
\]
For the last step, the coefficient of \(\ell\) is negative, and \(2c-d\le 1-|d-1|\) makes the remaining bound maximal at \(d=1\). With the chosen constants the final exponent before the error term is
\[
 \frac{2755388281}{1377810000}
 =1.9998318207\ldots < 2-\sigma.
\]
Together with the large-square-part exception this proves the count for a fixed margin. Each omitted endpoint strip contributes \(O(\eta Q^2+Q)\), so taking the large-\(Q\) limit and then \(\eta\downarrow0\) gives the claim on the full intervals.

This argument gives no upper bound for a terminal root in terms of the input denominator. Arbitrarily late termination remains possible under all the estimates proved here.
