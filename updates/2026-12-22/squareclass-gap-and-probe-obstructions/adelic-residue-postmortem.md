# Profinite residue-distance post-mortem (2026-12-22)

**Status: OPEN_PARTIAL.** Brief honest post-mortem of a direct reduction attempt; does not solve Erdős #282 (squares variant).

I did not obtain an unconditional proof or disproof.

**(a) Direct attack.** I tried an adelic invariant built from a random compatible system of residues \(T\in\widehat{\mathbb Z}\), defining
\[
D(a/b)=\mathbb E\left\|\frac{a(T\bmod b)}b\right\|_{\mathbb R/\mathbb Z}.
\]
The aim was to make \(D\) discontinuous at zero on the rationals while making its cost along every sufficiently small greedy expansion uniformly negligible.

**(b) Exact failure.** I could not construct a compatible residue distribution simultaneously controlling the reciprocal-square costs at mixed moduli \(n^2\). Controlling individual prime-power residues did not control their CRT recombinations.

**(c) Missing object.** A probability law with
\[
\limsup_{\substack{q\to0^+\\q\in\mathbb Q}}D(q)>0,
\qquad
\sum_{j\ge0}\sup_{n\ge4\exp((3/2)^j)}D(1/n^2)<\infty
\]
would suffice: subadditivity and the actual greedy growth bound \(k_{i+1}/4>(k_i/4)^{3/2}\) for large roots would contradict universal termination. I have not established the existence of such a law.
