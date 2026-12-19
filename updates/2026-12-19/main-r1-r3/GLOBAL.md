# Counting across denominators by ordering shared prime factors

**Unconditional paper result.** Write \(N\) for the last selected root, with \(N=\infty\) on nontermination and \(N(0)=0\). In both full admissible windows, for fixed \(0<\xi<2\), the number of reduced inputs with \(q\le Q\) and \(N\le Q^\xi\) is
\[
              O(Q^{2-\sigma+o(1)}),\qquad \sigma=(2-\xi)/2 .
\]
The previous [global cutoff](repo-latest/docs/r2/audit/ordering.md) was \((37-\sqrt{10})/18\). The new part is the ordering theorem below. The final section gives a further constraint using the triple labels at the largest root.

## 1. Encoding a weighted graph

Use the [pair-label encoding](repo-latest/docs/r2/audit/ordering.md) on any fixed finite simple graph. Known positive integers \(v_i\) and unknown pairwise coprime squarefree labels \(T_{ij}\) give
\[
 n_i=v_i\prod_j T_{ij},\qquad
 T_{ij}\mid (n_i/T_{ij})^2+(n_j/T_{ij})^2 .
\]
The known factors are coprime to all the labels. Use weights \(w_{ij}=\log_Q T_{ij}\), zero on absent edges. All integers here are polynomially bounded in \(Q\). Starting with the cost of specifying each edge once, a saving \(s\) lowers the exponent of \(Q\) by \(s\), up to \(o(1)\). Precise ranges can always be specified in dyadic boxes.

A vertex order earns \(\min(I,J)\) at each vertex, where \(I,J\) are weights to earlier and later vertices. In fact the incoming labels give congruences for the square of the product of outgoing labels, modulo the incoming product. The coefficients and right sides are units. There are only \(Q^{o(1)}\) classes, and splitting the product costs \(Q^{o(1)}\) by divisor bounds. We may also process two adjacent vertices as a single block, earning just their edge weight. Specify all still unknown incident edges except their common edge. That last label divides a known positive integer by the displayed test. Subsequent vertices can use both vertices of that block as earlier neighbors.

Write \(O(G)\) for the maximum total saving from single vertices and \(H(G)\) for the maximum allowing these two-vertex blocks, using only the first-power moduli. Extra edges never reduce a fixed order's guaranteed savings.

### Ordering theorem

For every weighted graph of total edge weight \(T\),
\[
                            H(G)\ge T/3.                             \tag{1}
\]
The factor \(1/3\) is best possible for these first-power order scores, as seen on an equal triangle. Arithmetic encodings other than block orders can sometimes do better.

**Proof.** Discard isolated vertices. A vertex is called unbalanced if one incident edge has more than half its incident weight. It points to the other endpoint of that edge. If two vertices point to each other, process that pair first. Its edge weight \(w\) exceeds one third of the total weight removed, since the other edges at each endpoint together weigh less than \(w\). Induct on the remaining vertices. The empty graph is immediate.

It remains to prove \(O(G)\ge T/3\) when no such pair exists. Write \(U\) for the unbalanced vertices and \(B\) for the others. Following arrows from a member of \(U\) must end at a vertex in \(B\), since weights increase strictly along successive arrows. Place every vertex of \(U\) in the group of its eventual destination, called its center. Take a uniform random order of the groups, each forming a consecutive interval. Some groups may consist of the center alone.

Within each group put each member of \(U\) to one side of its center. On each side put vertices pointing along heavier edges closer to the center, breaking ties in a fixed way. The vertex that an arrow points to is either closer to the center or on the opposite side. At each member of \(U\), the score \(\min(I,J)\) therefore counts in full every edge going outward, meaning away from the center in the linear order. The inward edge it points along outweighs all those edges together.

Here is how we choose sides. At center \(b\), of total incident weight \(a\), consider **all** edges to its own group, including edges to vertices whose arrows go to intermediate vertices. Pack them in three bins of capacity \(a/2\) by taking them in nonincreasing order of weight and choosing a feasible bin. Each item fits an empty bin by balance. If two bins are infeasible for weight \(x\), the third must be empty, since otherwise the total including \(x\) would exceed \(2(a/2-x)+x+x=a\). Thus the packing always exists. Put vertices not adjacent to their own center into arbitrary bins as zero-weight items. Choose one bin uniformly for one side, put the other two on the other side and flip both sides with a fair coin. Use independent choices across groups and independently of the group order.

For two members of \(U\) in one group, the probability of the same side is at least \(1/3\). On that event their edge, if present, is counted in full at the closer endpoint. For an edge from a vertex of \(U\) to any different group the probability that the edge goes outward is \(1/2\). This pays at least one third on edges between members of \(U\) in different groups as well.

It remains to count what is earned at the centers themselves. At each center pair up the incident weight fractionally between distinct neighbors. Place the intervals of edge weights around a circle of circumference \(a\), keeping each bin of own-group edges consecutive. Pair antipodal positions. No single edge and no bin has length greater than \(a/2\), so it is never paired with itself except on a set of measure zero. A pair contributes its mass to \(\min(I,J)\) if the center lies between its two neighbors. The total paired mass is \(a/2\).

Use \(B\) for a neighboring center, \(P\) for a member of \(U\) in the center's own group, and \(F\) for one from another group. Assign credits \(1/6,1/3,-1/6\) per unit of incident weight respectively. The expected gain covers these credits pair by pair.

| Pair | BB | BP | BF | PP | PF | FF |
|---|---:|---:|---:|---:|---:|---:|
| Probability of straddling, lower bound | 1/3 | 1/2 | 0 | 2/3 | 1/2 | 0 |
| Sum of credits | 1/3 | 1/2 | 0 | 2/3 | 1/6 | −1/3 |

For BB use the random order of three distinct groups. For BP and PF the own-group side is fair and independent of the order of groups. For PP the two come from different bins. The zero bounds require no independence.

Each center-to-center edge now receives \(1/6\) at each end. A center-to-own-group edge receives \(1/3\) at its center. A center-to-other-group edge receives \(1/2-1/6=1/3\) in total. Together with the edges within \(U\), this gives the required expectation. Some single-vertex order achieves it. This proves (1). ∎

## 2. Applying the order to a terminating word

Use the [full endpoint reduction](repo-latest/docs/ENDPOINTS.md) and the [lcm and divisor estimates](repo-latest/verification/global/findings.md) of the original work. To fix notation, the windows are \([0,\pi^2/6-1)\cup[1,\pi^2/6)\). The initial 1 and consecutive prefix ending at \(K=O_\xi(\log Q)\), and the parts of all remaining roots supported on primes \(\le\max(2,K)\), cost \(Q^{o(1)}\) choices. Enumerate remaining roots in reverse order \(n_0=N,n_1,\ldots\), padding by 1. Empty suffixes contribute \(Q^{o(1)}\). We have
\[
  n_i\le4 Q^{\xi(2/3)^i},\qquad
  \log_Q\prod_{i>k}n_i\le L_k+o(1),\qquad L_k=3\xi(2/3)^{k+1}.
\]
There are \(O_\xi(1+\log\log Q)\) actual suffix roots. In particular their total log is at most \(3\xi+o(1)\).

For \(s(q)=\prod_p p^{\lfloor v_p(q)/2\rfloor}\), discard inputs with \(s(q)>Q^\sigma\), at a cost of \(O(Q^{2-\sigma})\) by summing over multiples of squares. For each remaining prime power \(p^e\) in the suffix lcm, with \(p>\max(2,K)\), classify it as follows. Here \(e\) is its exact maximum exponent.

* If \(v_p(q)=2e\), put it in \(U\mid s(q)\). The cost for all such primes is at most \(\sigma\).
* Otherwise at least two roots attain the maximum, by the unique-unit valuation test. For \(e\ge2\) put the whole power in a powerful integer \(W\) of weight \(w=\log_Q W\), of cost \(w/2+o(1)\).
* For \(e=1\), group the primes according to their exact set of incident roots. Write \(T,V,D\) for the total weights of groups of size two, three and at least four respectively. These are weights of products counted once, regardless of multiplicity. This notation is local.

Each simple prime on two roots gives the congruence in §1 since \(v_p(q)\le1\). We may specify \(U,W\) and all labels except pairs at full cost (using \(w/2\) for \(W\)). Their parts at each vertex are divisors and cost \(Q^{o(1)}\) possibilities altogether by the cited divisor estimate. The two bounds are now
\[
 \begin{split}
         2w+2T+3V+4D &\le 3\xi+o(1),\\
    \text{cost}&\le \sigma+w/2+2T/3+V+D+o(1)
                  \le\sigma+\xi-w/6-D/3+o(1).                  \tag{2}
 \end{split}
\]
For precision, first use (1) just on indices \(0,\ldots,k\) with \(k\) fixed. Specify all labels touching later indices in one product per type, with their assignments as divisors. The lost pair saving is at most \(L_k/3+o(1)\). Dyadic size records, a choice of order and all splittings on this fixed graph cost \(Q^{o(1)}\). Each word determines a unique rational input, so there is no additional factor for specifying \(q\). Take the limsup in the log count and then let \(k\to\infty\). This gives (2) and, with the stated choice of \(\sigma\), the claim. The same argument, before the square-part exception, gives the bound \(S X^{1+o(1)}\) for \(N\le X,\ s(q)\le S,\ q\le X^{O(1)}\).

## 3. Additional savings from triples and a distinguished root

Here is another simultaneous encoding, used in [the exact finite improvement](SUPERQUADRATIC.md). Fix a single vertex \(v\) as pivot. Partition the other vertices into \(I,J\), to be processed before and after \(v\). For \(A=I,J\), let \(P_A\) be the total weight of pairs from \(v\) to \(A\) **plus** triples from \(v\) to two vertices of \(A\). Let \(C_I\) be the part of \(P_I\) from primes dividing \(q\), and \(T_{AA}\) the pair weight internal to \(A\). Relative to the cost \(\sigma+w/2+T+V+D\), one can save at least
\[
              (T_{II}+T_{JJ})/3+\min(2P_I-C_I,P_J).             \tag{3}
\]
Take the best of (3) and \(T/3\), with all allowed pivots and partitions. We can compare all these choices before specifying the labels, by recording dyadic ranges and a choice of encoding.

Indeed disclose the labels other than pairs internal to either side and the labels making up \(P_J\). This includes all mixed triples and every incoming label of the pivot. Record which parts of the incoming labels divide \(q\) as divisors, at subpower cost. Apply (1) inside \(I\), so those roots are now completely known. The only unknown at the pivot is the product \(Z\) of labels making up \(P_J\). For \(p\) in an incoming label let \(d=2-v_p(q)\in\{1,2\}\). Multiplying the original sum by \(p^2\) gives
\[
   ((n_v/(pZ))Z)^{-2}
              \equiv-\sum_{i\in I,\ p\mid n_i}(n_i/p)^{-2}
                                          \pmod {p^d}.
\]
The coefficient of \(Z\) inside the inverse square is known and a unit. The right side is a unit for every feasible record, even with two summands. The product of the moduli has log \(2P_I-C_I\). Thus the choice of \(Z\) costs \(\max(0,P_J-2P_I+C_I)+o(1)\) by CRT, and splitting \(Z\) is a divisor assignment. Finally apply (1) inside \(J\). No earlier recovery required any still hidden factor.

For any **fixed finite** list of such tests on a fixed initial segment and an aggregate tail, assign all vertices of each aggregate group to its indicated side, with no aggregate serving as pivot. Truncate the actual graph farther out at \(k\) as in §2. Removing labels touching that latter tail from the savings changes every score by \(O(L_k)+o(1)\), including terms with two endpoints in the same aggregate group. This tends to zero independently of the earlier choice of test. Inequalities for the grouped capacities count repeated endpoints with multiplicity. The sum of weights of all parts tagged as dividing \(q\) is at most \(1\), because those parts are distinct prime factors of \(q\le Q\). No assumption of equidistribution of the tags, or of compatibility between different single-pivot orders, is needed.
