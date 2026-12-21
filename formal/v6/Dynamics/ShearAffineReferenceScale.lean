import Dynamics.ShearAffineTraceRectangle

/-! Original §15.5 logarithm reference scale cancels in the four *actual*
matrix guide readings, not only in divided differences of unequal scalars. -/
namespace SAQG.Full.Dynamics
open Matrix Set
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_positive_affine_matrix_log_scale (H : @AffinePairMat ι) (D : H.PosDef)
    (r : ℝ) (R : 0<r) :
    cfc (fun s : ℝ=>Real.log (s/r)) H=cfc Real.log H-(Real.log r)•(1 : @AffinePairMat ι) := by
  have P : ∀ s ∈ spectrum ℝ H, 0<s := by
    intro s S
    rw [D.isHermitian.spectrum_real_eq_range_eigenvalues] at S
    obtain ⟨i,rfl⟩ := S
    exact D.eigenvalues_pos i
  have C : ContinuousOn Real.log (spectrum ℝ H) :=
    Real.continuousOn_log.mono (fun s S=>(P s S).ne')
  calc
    _ = cfc (fun s : ℝ=>Real.log s + -Real.log r) H := by
      apply cfc_congr
      intro s S
      change Real.log (s/r)=Real.log s + -Real.log r
      rw [Real.log_div (P s S).ne' R.ne',sub_eq_add_neg]
    _ = _ := by
      rw [cfc_add_const (-Real.log r) Real.log H C D.isHermitian.isSelfAdjoint,
        map_neg,←sub_eq_add_neg,Algebra.algebraMap_eq_smul_one]

/-- A positive fixed choice inside the logarithm adds a linear trace;
this cancels exactly between the original four affine guide corners. -/
theorem actual_affine_static_trace_reference_scale_cancels
    (H₀ A B : @AffinePairMat ι) (x a b r : ℝ) (R : 0<r)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef)
    (A0 : 0≤a) (B0 : 0≤b) :
    let S := fun q : ℝ×ℝ=>
      let X := affineLoadedMass H₀ A B x q
      (Matrix.trace (X*cfc (fun s : ℝ=>Real.log (s/r)) X)).re
    let G := affineStaticTraceGuide H₀ A B x
    S (a,b)+S (0,0)-S (a,0)-S (0,b)=G (a,b)+G (0,0)-G (a,0)-G (0,b) := by
  intro S G
  let T := fun q : ℝ×ℝ=>(Matrix.trace (affineLoadedMass H₀ A B x q)).re
  have E (q : ℝ×ℝ) (U : 0≤q.1) (V : 0≤q.2) :
      S q=G q-Real.log r*T q := by
    have D := affine_loaded_mass_posDef _ _ _ _ _ H PA PB U V
    let X := affineLoadedMass H₀ A B x q
    change (Matrix.trace (X*cfc (fun s : ℝ=>Real.log (s/r)) X)).re=
      (Matrix.trace (X*cfc Real.log X)).re-Real.log r*(Matrix.trace X).re
    have L : (Real.log r•Matrix.trace X).re=Real.log r*(Matrix.trace X).re :=
      RCLike.smul_re (K:=ℂ) (Real.log r) (Matrix.trace X)
    rw [actual_positive_affine_matrix_log_scale X D r R,mul_sub,mul_smul_comm,mul_one,
      Matrix.trace_sub,Matrix.trace_smul,Complex.sub_re,L]
  have K : T (a,b)+T (0,0)-T (a,0)-T (0,b)=0 := by
    have Y : affineLoadedMass H₀ A B x (a,b)+affineLoadedMass H₀ A B x (0,0)-
        affineLoadedMass H₀ A B x (a,0)-affineLoadedMass H₀ A B x (0,b)=0 := by
      unfold affineLoadedMass
      simp only [zero_smul,add_zero]
      abel
    simpa only [T,Matrix.trace_add,Matrix.trace_sub,Complex.add_re,Complex.sub_re,
      Matrix.trace_zero,Complex.zero_re] using congrArg (fun Z=>(Matrix.trace Z).re) Y
  rw [E (a,b) A0 B0,E (0,0) le_rfl le_rfl,E (a,0) A0 le_rfl,E (0,b) le_rfl B0]
  linear_combination (-Real.log r)*K

/-- Exact original physical normalization F=MJ/(4π), for either actual
moving law at zero and with any positive fixed guide reference scale. -/
theorem affine_physical_common_static_normalization [Nonempty ι]
    (H₀ A B : @AffinePairMat ι) (x a b M r : ℝ) (R : 0<r)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef)
    (A0 : 0≤a) (B0 : 0≤b) (τ : ℝ×ℝ→ℝ) :
    let S := fun q : ℝ×ℝ=>
      let X := affineLoadedMass H₀ A B x q
      (Matrix.trace (X*cfc (fun s : ℝ=>Real.log (s/r)) X)).re
    let J := (S (a,b)+S (0,0)-S (a,0)-S (0,b))/(8*Real.pi)
    affineMovingTransfer H₀ A B x a b (M/(32*Real.pi^2)) τ 0 = (M/(4*Real.pi))*J := by
  intro S J
  unfold J
  rw [actual_affine_static_trace_reference_scale_cancels H₀ A B x a b r R H PA PB A0 B0,
    affine_static_response_is_guide_rectangle H₀ A B x a b _ A0 B0 H PA PB]
  field_simp [Real.pi_ne_zero]
  ring

#print axioms actual_positive_affine_matrix_log_scale
#print axioms actual_affine_static_trace_reference_scale_cancels
#print axioms affine_physical_common_static_normalization
end
end SAQG.Full.Dynamics
