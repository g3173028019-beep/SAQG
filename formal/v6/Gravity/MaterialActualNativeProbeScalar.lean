import Gravity.MaterialActualRegisteredExteriorDifferential

/-! Source §9 ll.2848–2856, scalar probes (possibly taking values in a
real normed field multiplet). For non-scalar probes the component
action must be supplied in its own physical representation, rather
than treating it as scalar. The readout retains the probe field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def nativeScalarProbeLie (Ψ : H→E) (d : Fin 4→H) (ξ : H→Fin 4→ℝ) (q : H) : E :=
  fderiv ℝ Ψ q (materialAxialVelocity d ξ q)

def nativeScalarProbeIncrement (Ψ σ : H→E) (d : Fin 4→H) (ξ : H→Fin 4→ℝ) (q : H) : E :=
  σ q+nativeScalarProbeLie Ψ d ξ q

def nativeScalarProbeCurve (Ψ σ : H→E) (d : Fin 4→H) (ξ : H→Fin 4→ℝ) (t : ℝ) (q : H) : E :=
  Ψ q+t • nativeScalarProbeIncrement Ψ σ d ξ q

theorem original_native_retained_probe_derivative (Ψ σ : H→E) (d : Fin 4→H)
    (ξ : H→Fin 4→ℝ) (q : H) :
    HasDerivAt (fun t=>nativeScalarProbeCurve Ψ σ d ξ t q)
      (nativeScalarProbeIncrement Ψ σ d ξ q) 0 := by
  simpa only [nativeScalarProbeCurve,id_eq,one_smul] using
    ((hasDerivAt_id (0:ℝ)).smul_const (nativeScalarProbeIncrement Ψ σ d ξ q)).const_add (Ψ q)

/-- Compare the retained affine probe curve with the actual positive
coordinate pullback of a varying scalar probe: their true derivatives
agree. In particular the Lie derivative is not an extra probe input. -/
theorem original_native_scalar_probe_pullback_derivative
    (Ψ σ : H→E) (d : Fin 4→H) (ξ : H→Fin 4→ℝ) (q : H)
    (hΨ : DifferentiableAt ℝ Ψ q) (hσ : DifferentiableAt ℝ σ q) :
    let φ := fun t : ℝ=>q+t • materialAxialVelocity d ξ q
    HasDerivAt (fun t=>Ψ (φ t)+t • σ (φ t))
      (nativeScalarProbeIncrement Ψ σ d ξ q) 0 := by
  intro φ
  have P : HasDerivAt φ (materialAxialVelocity d ξ q) 0 := by
    change HasDerivAt (fun t : ℝ=>q+t • materialAxialVelocity d ξ q) (materialAxialVelocity d ξ q) 0
    simpa only [id_eq,one_smul] using
      ((hasDerivAt_id (0:ℝ)).smul_const (materialAxialVelocity d ξ q)).const_add q
  have z : q=φ 0 := by simp [φ]
  have A := hΨ.hasFDerivAt.comp_hasDerivAt_of_eq 0 P z
  have B := hσ.hasFDerivAt.comp_hasDerivAt_of_eq 0 P z
  have C := A.fun_add ((hasDerivAt_id (0:ℝ)).smul B)
  have C' : HasDerivAt (fun t=>Ψ (φ t)+t • σ (φ t))
      (nativeScalarProbeLie Ψ d ξ q+σ q) 0 := by
    have C₁ := C.congr_of_eventuallyEq
      (show (fun t=>Ψ (φ t)+t • σ (φ t))=ᶠ[𝓝 (0:ℝ)]
          (fun t=>Ψ (φ t)+(id • (σ ∘ φ)) t) from Filter.Eventually.of_forall (fun _=>rfl))
    simpa only [id_eq,Function.comp_apply,zero_smul,one_smul,zero_add,add_zero,←z,
      nativeScalarProbeLie] using C₁
  rw [nativeScalarProbeIncrement,add_comm]
  exact C'

theorem original_native_scalar_probe_increment_support
    (Ψ σ : H→E) (d : Fin 4→H) (ξ : H→Fin 4→ℝ) :
    tsupport (nativeScalarProbeIncrement Ψ σ d ξ)⊆tsupport σ∪tsupport ξ := by
  apply closure_minimal _ ((isClosed_tsupport σ).union (isClosed_tsupport ξ))
  intro q qS
  by_contra Hq
  have hξ : ξ q=0 := image_eq_zero_of_notMem_tsupport (fun z=>Hq (Or.inr z))
  have hσ : σ q=0 := image_eq_zero_of_notMem_tsupport (fun z=>Hq (Or.inl z))
  exact qS (by simp [nativeScalarProbeIncrement,nativeScalarProbeLie,materialAxialVelocity,hξ,hσ])

#print axioms original_native_retained_probe_derivative
#print axioms original_native_scalar_probe_pullback_derivative
#print axioms original_native_scalar_probe_increment_support
end SAQG.Sections.Gravity.MaterialGramConnection
