# A five-root height obstruction

A short polynomial certificate rules out a particular local pattern **late** on any one rational greedy trajectory. It also applies to terminating trajectories of varying inputs. The proof uses only integer arithmetic. The point is that the bound concerns the height needed to enter the block, even when nothing is prescribed about how it ends.

**Theorem P.** Suppose the next five roots at a positive rational remainder \(r\) are
\[
 x,\quad y,\quad z=xy+1,\quad t=yz+1,\quad h=zt+1,
\]
where \(x\ge10^7\), \(y\ge x^{3/2}/2\), and the remaining tail after \(h\) is in \([0,4/h^3]\). Then
\[
 \operatorname{den}(r)\ge \frac1{200}\min(xy^3,x^4y^2)
 \ge \frac{x^{11/2}}{1600}.
 \tag{P}
\]
The size and tail hypotheses follow for an ordinary greedy block at this scale, including a block ending at termination. The five roots need only be the next five terms of the expansion. No recurrence is required outside this block.

**Consequences.** Suppose the input is \(p/q\) in either window, at distance at least \(\eta>0\) from its upper endpoint. If \(L\) is the lcm of all preceding roots, then \(\operatorname{den}(r)\mid q L^2\). The growth argument in [the counting note](global/findings.md) gives \(L\le x^{2+o_\eta(1)}\), uniformly as \(x\to\infty\). Hence this block requires \(q\ge x^{3/2-o_\eta(1)}\). A single fixed rational can have only finitely many such blocks, even in an infinite expansion. Every fixed admissible input admits a positive margin. The unqualified inequality (P) always uses the denominator on entry to the block.

**Certificate.** Set \(u=1/x,v=1/y\) and
\[
 E=1+uv,\qquad F=E+uv^2,\qquad G=EF+u^2v^3,\qquad D=(EFG)^2.
\]
Thus the first five terms sum to
\[
 f_5=u^2+v^2+\frac{u^2v^2}{E^2}+\frac{u^2v^4}{F^2}+\frac{u^4v^6}{G^2}.
\]
Define \(A,B\) by the following integer coefficient arrays. Position \((i,j)\), starting at \((0,0)\), multiplies \(u^i v^j\).
\[
 A=\begin{pmatrix}
0&0&-38&-2&0&0\\
0&0&-16&-120&-60&-3\\
-38&-2&-18&-34&-154&-126\\
-16&-120&-76&-22&-88&-66\\
20&-32&-96&-124&30&-10\\
0&25&-16&-34&-20&-11
\end{pmatrix},\qquad
 B=\begin{pmatrix}
38&2&0&0&0&0\\
16&120&60&3&0&0\\
-20&32&116&124&0&0\\
0&-25&16&19&20&1\\
0&0&0&0&10&0\\
0&0&0&0&0&-5
\end{pmatrix}.
\]
The [exact search and checker](experiments/pade.py) forms the 89-by-72 integer matrix that kills all coefficients of \(D(A+Bf_5)\) at weights \(i+\varphi j<6+8\varphi\), where \(\varphi=(1+\sqrt5)/2\). Its kernel is one-dimensional. The proof only needs the following polynomial computation, independently verifiable by direct multiplication. The coordinatewise minimal terms of \(P=D(A+B f_5)\) are
\[
 -92u^6v^8,\qquad -5u^9v^7,\qquad u^5v^9,
\]
and the sum of absolute values of all other coefficients is 30069. Also \(\|B\|_1=627\).

Write \(J=u^6v^8+u^9v^7\). Since \(0<v\le u\le10^{-7}\), the positive minimal term is at most \(u^6v^8\) and all nonminimal terms together have absolute value at most \(30069uJ\). Indeed each has both exponents at least those of one minimal term and at least one exponent strictly greater. Further, \(1\le D\le(2\cdot3\cdot7)^2=1764\), \(h^{-1}=u^2v^3/G\), and
\[
 |D B(r-f_5)|\le 1764\cdot627\cdot4 u^6v^9\le u^6v^8.
\]
Thus \(-100J\le A+B r<0\). Multiplication by \(x^5 y^5\operatorname{den}(r)\) now gives a nonzero integer. As \(x^5 y^5J=1/(xy^3)+1/(x^4y^2)\), this proves (P). ∎

A direct product-of-denominators estimate would pay for the roots \(z,t,h\) separately. Here only \(x^5y^5\) and the incoming denominator are paid for, while the error remains controlled even after adding an arbitrary allowed tail.

[Lean](proofs/PadeHeight.lean) uses a slightly more detailed version. It groups the nonminimal terms into multiples of \(u^7v^8,u^6v^9,u^5v^{10}\) with absolute coefficient sums 29812, 234, 23. It bounds each group by \(u^6v^8\). The final declaration `OMA.PadeHeight.five_root_height` takes the five-root pattern, rational tail bounds and size hypotheses (including the redundant \(x\le y\)) and proves both denominator inequalities, the second in squared form. The [generator](experiments/build_pade_lean.py) writes explicit polynomial data and short triangle-inequality proofs. Lean checks the identity and all estimates independently of SymPy. The asymptotic consequence using the preceding lcm is a paper argument.
