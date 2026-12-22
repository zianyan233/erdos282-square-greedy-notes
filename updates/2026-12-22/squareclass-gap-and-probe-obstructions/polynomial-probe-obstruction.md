# Simultaneous polynomial-probe obstruction

**Status: OPEN_PARTIAL.** Paper-level result; no Lean verification claimed; does not solve Erdős #282 (squares variant).

**I did not obtain an unconditional proof or disproof of the original problem.** In particular, I cannot certify that any fixed admissible rational has an infinite greedy expansion.

The strongest new obstruction I obtained concerns the proposed averaged-LCM and determinant strategy. It goes beyond the free-\(B\) projection obstruction in the dossier: it retains the reciprocal-square sum, all intermediate denominator heights, and polynomial divisibility probes of arbitrarily high degree.

## A simultaneous polynomial-probe obstruction

Consider a putative terminating suffix with roots \(k_1,\ldots,k_m\), and write
\[
r_i=\sum_{j=i}^m\frac1{k_j^2},
\qquad b_i=\operatorname{den}(r_i).
\]

On a logarithmic scale \(H\to\infty\), write
\[
k_i=H^{t_i+o(1)},\qquad b_i=H^{2s_i+o(1)}.
\]

The elementary height constraints for a strict greedy suffix are
\[
\begin{split}
&t_1\le \cdots\le t_m,\qquad s_i\ge t_i,\qquad s_m=t_m,\\
&|s_i-s_{i+1}|\le t_i\qquad(1\le i<m).
\end{split}\tag{1}
\]
Indeed, the greedy cut gives \(b_i>(k_i-1)^2\), and the remainder update gives both denominator divisibilities
\[
b_i\mid k_i^2b_{i+1},\qquad b_{i+1}\mid k_i^2b_i.
\]

Here is the obstruction.

**Theorem.** For every positive logarithmic height profile satisfying (1), there exists a weighted prime-overlap graph realizing all those heights at the level of logarithmic accounting, for which **every polynomial product-formula inequality described below holds simultaneously**. This includes polynomials in the individual overlap factors, not just in the roots.

No existence of actual integer solutions to the underlying congruences is asserted.

### 1. The overlap model retains the sum

Use vertices \(0,1,\ldots,m\), with \(0\) representing the incoming denominator. Introduce pairwise coprime positive integer labels \(g_{ij}\) on the edges, and put
\[
k_i=\prod_{e\ni i}g_e\qquad(i\ne0).
\]

At each internal edge \(e=\{i,j\}\), impose the actual cancellation condition
\[
g_e^2\mid
\left(\frac{k_i}{g_e}\right)^2+
\left(\frac{k_j}{g_e}\right)^2. \tag{2}
\]

In this model the reduced denominator of the exact sum \(r_i\) is
\[
b_i=\left(\prod_{u<i\le v}g_{uv}\right)^2. \tag{3}
\]
This follows prime by prime: a prime occurring at two selected endpoints cancels by (2), whereas a prime occurring at exactly one selected endpoint cannot cancel.

Writing \(g_e=H^{w_e+o(1)}\), the desired graph therefore has to satisfy
\[
\sum_{e\ni i}w_e=t_i,\qquad
\sum_{u<i\le v}w_{uv}=s_i. \tag{4}
\]

Now take any nonzero polynomial \(P\in\mathbb Q[X_1,\ldots,X_m]\), evaluated at \(X_i=k_i^{-2}\). Define
\[
\nu_t(P)=\min_{X^\alpha\in\operatorname{supp}P}
                   \sum_i\alpha_i t_i,
\]
and the directional degrees
\[
d_{0i}(P)=\deg_{X_i}P,\qquad
d_{ij}(P)=\deg_Z P(X+Z(e_i-e_j)).
\]

At primes belonging to edge \(\{i,j\}\), the quantity \(X_i+X_j\) is integral by (2). Consequently the denominator contribution of that edge is bounded by \(g_{ij}^{2d_{ij}(P)}\). The analogous bound for a single endpoint is \(g_{0i}^{2d_{0i}(P)}\).

The usual product-formula argument would force exact vanishing of \(P\) if
\[
\nu_t(P)>\sum_e w_e d_e(P). \tag{5}
\]

**The same graph satisfying (4) can always be chosen so that (5) fails for every nonzero polynomial \(P\).**

### 2. Proof by splitting the terminal vertex

Start with one vertex of weight \(s_1\), connected to vertex \(0\) by an edge of weight \(s_1\). The reverse inequality to (5) is immediate in one variable.

We repeatedly split the last vertex. At step \(i\), denote its old weight by \(y=s_i\), and the two new weights by
\[
x=t_i,\qquad z=s_{i+1}.
\]
Set
\[
h=\frac{x+z-y}{2},\qquad
a=\frac{x-h}{y},\qquad
b=\frac{z-h}{y}.
\]
By (1), \(0\le h\le x\le z\), \(a,b\ge0\), and \(a+b=1\).

Split each old incident edge of weight \(w\) into edges of weights \(aw,bw\) to the respective new vertices. Join the two new vertices by an edge of weight \(h\).

This preserves every earlier cut weight and gives the new vertex weights \(x,z\). Thus iteration gives exactly (4).

It remains to prove simultaneous preservation of the polynomial inequalities. Write the new polynomial as \(P(U,X,Z)\), where \(U\) comprises all unchanged variables.

One may remove common powers of \(X,Z\): multiplying by a monomial increases both sides of the desired inequality by precisely the same amount. Hence assume
\[
P_X=P(U,X,0)\ne0,\qquad P_Z=P(U,0,Z)\ne0.
\]
Put
\[
d=\deg_L P(U,X+L,Z-L),
\qquad \nu=\nu_{\rm new}(P).
\]

The key estimates are
\[
\nu_{\rm old}(P_X)\ge\nu,\qquad
\nu_{\rm old}(P_Z)\ge\nu-(z-y)_+d. \tag{6}
\]

The first follows from \(y\ge x\). For the second, consider a monomial \(U^\alpha Z^j\) in \(P_Z\), and let \(\mu\) be its \(U\)-weight.

The corresponding degree-\(j\) homogeneous part in \(X,Z\) is divisible by
\[
(X+Z)^{\max(0,j-d)}.
\]
Indeed, after changing coordinates to \(X,X+Z\), its degree in \(X\) is at most \(d\). It therefore contains a monomial \(X^\ell Z^{j-\ell}\) with \(\ell\ge j-d\). Consequently
\[
\nu\le \mu+xj+(z-x)\min(d,j)
     \le \mu+yj+(z-y)_+d.
\]
Taking the minimum proves (6).

Write \(C(P)=\sum_e w_e d_e(P)\) for the directional-degree cost. Specialization cannot increase the relevant directional degrees, so
\[
C_{\rm new}(P)
\ge a C_{\rm old}(P_X)+b C_{\rm old}(P_Z)+hd.
\]
By induction and (6),
\[
C_{\rm new}(P)
\ge \nu+\bigl(h-b(z-y)_+\bigr)d
\ge \nu,
\]
since \(z-y=2h-x\le h\).

This proves the claim for every polynomial simultaneously. \(\square\)

In fact, when every split satisfies \(y>x\) and \(0<h<x\), the resulting inequality is strict for every nonmonomial polynomial. For \(d>0\) this follows from the displayed positive surplus. For \(d=0\), the polynomial depends on \(X,Z\) only through \(X+Z\), and one applies the induction hypothesis and \(y>x\).

### 3. Allowing the individual prime-overlap factors does not remove the obstruction

This is the part particularly relevant to the LCM approach.

Put \(Y_e=1/g_e\), so
\[
X_i=\prod_{e\ni i}Y_e^2.
\]
For an internal edge \(e=\{i,j\}\), define
\[
A_e=\frac{X_i+X_j}{Y_e^2}.
\]
Condition (2) says that at \(p^v\parallel g_e\), the valuation of \(A_e\) is at least \(2v\).

For any nonzero Laurent polynomial \(F=\sum_r Y_e^r F_{e,r}\) in the individual edge variables, define
\[
D_e(F)=
\max_{r:F_{e,r}\ne0}
\bigl(r-2\operatorname{ord}_{A_e}F_{e,r}\bigr),
\]
where the order denotes Laurent-polynomial divisibility. At an external edge simply take \(D_e(F)=\max r\).

After clearing fixed rational coefficients, the local conditions imply that
\[
F(Y)\prod_e g_e^{D_e(F)}
\]
is an integer. Thus the strengthened product-formula test compares the weighted monomial order \(\nu_w(F)\) with \(\sum_e w_eD_e(F)\).

The graph constructed above satisfies
\[
\boxed{\displaystyle
\nu_w(F)\le\sum_e w_eD_e(F)
\quad\text{for every nonzero Laurent polynomial }F.}\tag{7}
\]

To verify this, decompose \(F\) by cosets of the exponent lattice generated by the monomials \(X_i\). Each component has the form
\[
F_\gamma=Y^\beta Q(X_1,\ldots,X_m)
\]
for a polynomial \(Q\), after absorbing any negative powers into \(Y^\beta\).

The two monomials of \(A_e\) belong to the same lattice coset. Hence projecting onto a coset preserves divisibility by every power of \(A_e\), giving
\[
D_e(F_\gamma)\le D_e(F).
\]

Moreover,
\[
\nu_w(F_\gamma)=\beta\cdot w+2\nu_t(Q),
\qquad
D_e(F_\gamma)=\beta_e+2d_e(Q).
\]
For the second identity at an internal edge, decompose \(Q\) into homogeneous parts of degree \(j\) in \(X_i,X_j\). The directional degree of such a part is exactly \(j\) minus its divisibility order by \(X_i+X_j\). Substitution of the edge monomials preserves that divisibility order: the remaining monomials are independent, as witnessed by their distinct external-edge coordinates, and the Laurent ring is free over the corresponding exponent-sublattice ring.

Applying the polynomial inequality to each component and taking the minimum proves (7).

### Consequence for the proposed strategy

For example, take arbitrarily large \(m\) and the profile
\[
t_i=(3/2)^{i-1},\qquad
s_i=\tfrac32t_i\quad(i<m),\qquad s_m=t_m.
\]
All splits are strict, and
\[
\frac{\log k_m}{\log b_1}
\sim \frac{(3/2)^{m-1}}3.
\]
Thus an arbitrarily large terminal-height amplification is compatible with all these simultaneous polynomial height tests, even at the ordinary greedy growth exponent \(3/2\).

**The missing distinction is between a feasible weighted graph and actual integers satisfying its coupled congruences.** The theorem does not realize those congruences globally. It shows why a proof based solely on improving polynomial denominator-clearing inequalities, even with every intermediate denominator height and the individual overlap factors available, cannot by itself provide the required universal height exclusion.

A counting argument that exploits the actual distribution of simultaneous congruence solutions, or arithmetic correlations between distinct starting fractions, could still escape this obstruction. I have not established such an argument, and the exact Erdős–Graham squares problem remains unresolved here.
