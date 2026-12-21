# Erratum to §17 of The dynamics of shared area

**21 December 2026 · Sixth edition · [Corrected page 67](../papers/theory/manuscript.pdf#page=67) · [Original text](https://github.com/g3173028019-beep/SAQG-Shared-Area-Quantum-Gravity/blob/45f0de419440aa86d08b2ddceabcf7a812ec4e9f/papers/theory/main.tex#L4997-L5011)**

The intermediate inverse immediately before equation (17.3) omitted the factor $v_0$ in its imaginary part. In the convention of the displayed squared resolvent, the free compressed resolvent is $R_0=u_0\Gamma_0+i\sqrt{\lambda}\,v_0\mathbf{1}$. Since $\Gamma_0^2=\mathbf{1}$, the correct inverse is

$$
R_0^{-1}=\frac{u_0\Gamma_0-i\sqrt{\lambda}\,v_0\mathbf{1}}{T},
\qquad T=u_0^2+\lambda v_0^2.
$$

For $H=1$, $\lambda=1$ and a unit port, the positive Clifford component is $(1+i)/2$. Its inverse is $1-i$. The old text gave $1-2i$.

Adding $\sqrt{c}\,\Gamma_1$ to the corrected inverse and using $\Gamma_1^2=\mathbf{1}$ and anticommutation gives

$$
(R_0^{-1}+\sqrt{c}\,\Gamma_1)^{-1}
=\frac{u_0\Gamma_0+T\sqrt{c}\,\Gamma_1+i\sqrt{\lambda}\,v_0\mathbf{1}}{1+cT}.
$$

Thus the normalized imaginary part is $v_0/(1+cT)$, as printed in (17.3). Equation (17.3) and the response ordering remain unchanged. Only [source line 5003](../papers/theory/main.tex#L5003) changed in the technical paper.

## Lean evidence

- [Counterexample](../formal/v6/Dynamics/OrderedBarePortErratum.lean) and [Clifford inverse](../formal/v6/Dynamics/OrderedCliffordPort.lean)
- [Compression of the actual port](../formal/v6/Dynamics/OrderedBarePhysicalCompression.lean) and [loaded block](../formal/v6/Dynamics/OrderedBareCliffordBridge.lean)
- [Response comparison](../formal/v6/Dynamics/OrderedBareBudget.lean) and [§17 audit](../formal/v6/SAQGSection17Audit.lean)

[Formal project](../formal/v6/) · [Edition history](PROVENANCE.md)
