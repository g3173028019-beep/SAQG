import Gravity.MaterialMarkAcceleration
import Mathlib.Topology.Instances.Matrix

/-! Finite moving projection for the measured registration pair. A valid
ten-row Gram minor and the actual two-row seed minor are retained as
visible conditions; no quiet rank is silently substituted. -/
open Matrix Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false

abbrev GramBlock := Matrix (Fin 10) (Fin 13) ℝ
abbrev GramControls := Matrix (Fin 13) (Fin 10) ℝ
abbrev RegisterBlock := Matrix (Fin 2) (Fin 13) ℝ
abbrev SeedColumns := Matrix (Fin 13) (Fin 2) ℝ

section Generic
variable {d e b : Type*} [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e] [Fintype b] [DecidableEq b]

/-- Projection to the true ten-row metric kernel along chosen independent
ambient controls. It need not be an orthogonal projection. -/
def metricKernel (A : (Matrix d e ℝ)) (K : (Matrix e d ℝ)) : Matrix e e ℝ :=
  1-(K*(A*K)⁻¹)*A

def seedReadings (A : (Matrix d e ℝ)) (K : (Matrix e d ℝ)) (B : (Matrix b e ℝ))
    (S : (Matrix e b ℝ)) : Matrix b b ℝ :=
  B*(metricKernel A K*S)

/-- First project the two corrected seed columns, then normalize their
literal measurements by the exact two-by-two cofactor. -/
def correctedKernelPair (A : (Matrix d e ℝ)) (K : (Matrix e d ℝ)) (B : (Matrix b e ℝ))
    (S : (Matrix e b ℝ)) : (Matrix e b ℝ) :=
  (metricKernel A K*S)*(seedReadings A K B S)⁻¹

theorem metricKernel_annihilated (A : (Matrix d e ℝ)) (K : (Matrix e d ℝ))
    (h : (A*K).det≠0) : A*metricKernel A K=0 := by
  unfold metricKernel
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc A (K*(A*K)⁻¹) A,
    ← Matrix.mul_assoc A K (A*K)⁻¹,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mul,sub_self]

theorem metricKernel_fixes (A : (Matrix d e ℝ)) (K : (Matrix e d ℝ)) (S : (Matrix e b ℝ))
    (h : A*S=0) : metricKernel A K*S=S := by
  unfold metricKernel
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc (K*(A*K)⁻¹) A S,h,Matrix.mul_zero,sub_zero]

theorem corrected_pair_solves_actual_rows (A : (Matrix d e ℝ)) (K : (Matrix e d ℝ))
    (B : (Matrix b e ℝ)) (S : (Matrix e b ℝ))
    (hA : (A*K).det≠0) (hB : (seedReadings A K B S).det≠0) :
    A*correctedKernelPair A K B S=0 ∧ B*correctedKernelPair A K B S=1 := by
  constructor
  · unfold correctedKernelPair
    rw [← Matrix.mul_assoc A (metricKernel A K*S),← Matrix.mul_assoc A (metricKernel A K) S,
      metricKernel_annihilated A K hA,Matrix.zero_mul,Matrix.zero_mul]
  · unfold correctedKernelPair
    rw [← Matrix.mul_assoc]
    change seedReadings A K B S*(seedReadings A K B S)⁻¹=1
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB)

theorem corrected_pair_preserves_quiet_seeds (A : (Matrix d e ℝ)) (K : (Matrix e d ℝ))
    (B : (Matrix b e ℝ)) (S : (Matrix e b ℝ)) (h0 : A*S=0) (h1 : B*S=1) :
    correctedKernelPair A K B S=S := by
  simp [correctedKernelPair,seedReadings,metricKernel_fixes A K S h0,h1]

section Continuity
variable {X : Type*} [TopologicalSpace X] {x : X}

private theorem det_at {n : Type*} [Fintype n] [DecidableEq n]
    {A : X→Matrix n n ℝ} (h : ContinuousAt A x) :
    ContinuousAt (fun q => (A q).det) x :=
  continuous_id.matrix_det.continuousAt.comp h

private theorem inv_at {n : Type*} [Fintype n] [DecidableEq n]
    {A : X→Matrix n n ℝ} (h : ContinuousAt A x) (hd : (A x).det≠0) :
    ContinuousAt (fun q => (A q)⁻¹) x := by
  have hreal : ContinuousAt Ring.inverse (A x).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_id.inv₀ hd
  exact (continuousAt_matrix_inv (A x) hreal).comp h

private theorem mul_at {m n p : Type*} [Fintype n]
    {A : X→Matrix m n ℝ} {B : X→Matrix n p ℝ}
    (hA : ContinuousAt A x) (hB : ContinuousAt B x) :
    ContinuousAt (fun q => A q*B q) x := by
  have h : Continuous (fun z : Matrix m n ℝ × Matrix n p ℝ => z.1*z.2) :=
    continuous_fst.matrix_mul continuous_snd
  have h0 : ContinuousAt (fun z : Matrix m n ℝ × Matrix n p ℝ => z.1*z.2)
      (A x,B x) := h.continuousAt
  exact h0.comp₂ hA hB

theorem metricKernel_continuous {A : X→(Matrix d e ℝ)} {K : X→(Matrix e d ℝ)}
    (hA : ContinuousAt A x) (hK : ContinuousAt K x)
    (hd : (A x*K x).det≠0) :
    ContinuousAt (fun q => metricKernel (A q) (K q)) x :=
  continuousAt_const.sub (mul_at (mul_at hK (inv_at (mul_at hA hK) hd)) hA)

/-- The two determinants have an open nonvanishing neighborhood of the
actual compatible reference whenever the two reference minors are nonzero.
The resulting pair continuously follows that exact moving metric kernel. -/
theorem corrected_pair_near_actual_reference {A : X→(Matrix d e ℝ)}
    {K : X→(Matrix e d ℝ)} {B : X→(Matrix b e ℝ)} {S : X→(Matrix e b ℝ)}
    (hA : ContinuousAt A x) (hK : ContinuousAt K x)
    (hB : ContinuousAt B x) (hS : ContinuousAt S x)
    (h0 : (A x*K x).det≠0) (h1 : (seedReadings (A x) (K x) (B x) (S x)).det≠0) :
    ContinuousAt (fun q=>correctedKernelPair (A q) (K q) (B q) (S q)) x ∧
    ∀ᶠ q in 𝓝 x, A q*correctedKernelPair (A q) (K q) (B q) (S q)=0 ∧
      B q*correctedKernelPair (A q) (K q) (B q) (S q)=1 := by
  have hP := metricKernel_continuous hA hK h0
  have hPS := mul_at hP hS
  have hR : ContinuousAt (fun q => seedReadings (A q) (K q) (B q) (S q)) x := mul_at hB hPS
  refine ⟨mul_at hPS (inv_at hR h1),?_⟩
  filter_upwards [(det_at (mul_at hA hK)).eventually_ne h0, (det_at hR).eventually_ne h1] with q hqA hqB
  exact corrected_pair_solves_actual_rows (A q) (K q) (B q) (S q) hqA hqB


theorem corrected_pair_near_compatible_reference {A : X→(Matrix d e ℝ)}
    {K : X→(Matrix e d ℝ)} {B : X→(Matrix b e ℝ)} {S : X→(Matrix e b ℝ)}
    (hA : ContinuousAt A x) (hK : ContinuousAt K x)
    (hB : ContinuousAt B x) (hS : ContinuousAt S x)
    (h0 : (A x*K x).det≠0)
    (hquiet : A x*S x=0) (hregistered : B x*S x=1) :
    ContinuousAt (fun q=>correctedKernelPair (A q) (K q) (B q) (S q)) x ∧
    ∀ᶠ q in 𝓝 x, A q*correctedKernelPair (A q) (K q) (B q) (S q)=0 ∧
      B q*correctedKernelPair (A q) (K q) (B q) (S q)=1 := by
  apply corrected_pair_near_actual_reference hA hK hB hS h0
  rw [seedReadings,metricKernel_fixes (A x) (K x) (S x) hquiet,hregistered,Matrix.det_one]
  exact one_ne_zero

end Continuity
end Generic

#print axioms metricKernel_annihilated
#print axioms corrected_pair_solves_actual_rows
#print axioms corrected_pair_preserves_quiet_seeds
#print axioms corrected_pair_near_actual_reference
#print axioms corrected_pair_near_compatible_reference

end
end SAQG.Sections.Gravity.MaterialGramProjection

