import Gravity.MaterialActualTameMarkEstimate

/-! Same native registration covectors and same two-axis physical
cofactor, expressed as spatial fields on the represented tube. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder

def actualTameNativeAngularQ (p : ChartParameters)
    (z : MovingInput→MovingInput×MovingInput) (dy q : MovingInput) : MovingInput→L[ℝ]ℝ :=
  covectorS (movingActualMark p) (z q) -
    fderiv ℝ (fun x=>covectorP (movingActualMark p) (z x)) q dy

def actualTameNativeAxialDet (p : ChartParameters) (z : MovingInput→MovingInput×MovingInput)
    (dy : MovingInput) (Xt Xz : MovingInput→MovingInput) (q : MovingInput) : ℝ :=
  covectorP (movingActualMark p) (z q) (Xt q) * actualTameNativeAngularQ p z dy q (Xz q) -
  covectorP (movingActualMark p) (z q) (Xz q) * actualTameNativeAngularQ p z dy q (Xt q)

def actualTameNativeAxialT (p : ChartParameters) (z : MovingInput→MovingInput×MovingInput)
    (dy : MovingInput) (Xt Xz : MovingInput→MovingInput) (q : MovingInput) : ℝ :=
  -covectorP (movingActualMark p) (z q) (Xz q)/actualTameNativeAxialDet p z dy Xt Xz q

def actualTameNativeAxialZ (p : ChartParameters) (z : MovingInput→MovingInput×MovingInput)
    (dy : MovingInput) (Xt Xz : MovingInput→MovingInput) (q : MovingInput) : ℝ :=
  covectorP (movingActualMark p) (z q) (Xt q)/actualTameNativeAxialDet p z dy Xt Xz q

def actualTameNativeAxialCorrection (p : ChartParameters) (z : MovingInput→MovingInput×MovingInput)
    (dy : MovingInput) (Xt Xz : MovingInput→MovingInput)
    (w : MovingInput→ℝ) (q : MovingInput) : MovingInput :=
  (actualTameNativeAxialT p z dy Xt Xz q*w q) • Xt q+
    (actualTameNativeAxialZ p z dy Xt Xz q*w q) • Xz q

theorem original_actual_tame_native_axial_smooth
    (p : ChartParameters) (z : MovingInput→MovingInput×MovingInput)
    (dy : MovingInput) (Xt Xz : MovingInput→MovingInput) (q : MovingInput)
    (hm : ContDiffAt ℝ ∞ (movingActualMark p) (z q)) (hz : ContDiffAt ℝ ∞ z q)
    (ht : ContDiffAt ℝ ∞ Xt q) (hx : ContDiffAt ℝ ∞ Xz q)
    (rank : actualTameNativeAxialDet p z dy Xt Xz q≠0) :
    ContDiffAt ℝ ∞ (actualTameNativeAxialT p z dy Xt Xz) q ∧
    ContDiffAt ℝ ∞ (actualTameNativeAxialZ p z dy Xt Xz) q := by
  let P := fun x=>covectorP (movingActualMark p) (z x)
  let S := fun x=>covectorS (movingActualMark p) (z x)
  let Q := actualTameNativeAngularQ p z dy
  have jet := (hm.fderiv_right (by simp : (∞:ℕ∞ω)+1≤∞)).comp q hz
  have hP : ContDiffAt ℝ ∞ P q := jet.clm_comp contDiffAt_const
  have hS : ContDiffAt ℝ ∞ S q := jet.clm_comp contDiffAt_const
  have hQ : ContDiffAt ℝ ∞ Q q :=
    hS.sub ((hP.fderiv_right (by simp)).clm_apply contDiffAt_const)
  have Pt := hP.clm_apply ht
  have Pz := hP.clm_apply hx
  have Qt := hQ.clm_apply ht
  have Qz := hQ.clm_apply hx
  have Δ : ContDiffAt ℝ ∞ (actualTameNativeAxialDet p z dy Xt Xz) q :=
    (Pt.mul Qz).sub (Pz.mul Qt)
  exact ⟨Pz.neg.div Δ rank,Pt.div Δ rank⟩

theorem original_actual_tame_native_axial_matches_source
    (p : ChartParameters) (z : MovingInput→MovingInput×MovingInput)
    (dy : MovingInput) (Xt Xz : MovingInput→MovingInput)
    (w : MovingInput→ℝ) (q : MovingInput)
    (hP : DifferentiableAt ℝ (fun x=>covectorP (movingActualMark p) (z x)) q) :
    let line := fun s : ℝ=>q+s • dy
    actualTameNativeAxialCorrection p z dy Xt Xz w q =
      actualMarkAxialDisplacement (movingActualMark p) (z ∘ line)
        (Xt ∘ line) (Xz ∘ line) (w ∘ line) 0 := by
  intro line
  have L : HasDerivAt line dy (0:ℝ) := by
    have H := ((hasDerivAt_id (0:ℝ)).smul_const dy).const_add q
    change HasDerivAt line (1 • dy) 0 at H
    simpa only [one_smul] using H
  have e : line 0=q := by simp [line]
  have D := (hP.hasFDerivAt.comp_hasDerivAt_of_eq 0 L e.symm).deriv
  have Q : covectorQ (movingActualMark p) (z ∘ line) 0 = actualTameNativeAngularQ p z dy q := by
    unfold covectorQ actualTameNativeAngularQ
    simp only [Function.comp_apply,e]
    exact congrArg (fun A : MovingInput→L[ℝ]ℝ=>covectorS (movingActualMark p) (z q)-A) D
  have Δ : actualMarkAxialDeterminant (movingActualMark p) (z ∘ line) (Xt ∘ line) (Xz ∘ line) 0 =
      actualTameNativeAxialDet p z dy Xt Xz q := by
    unfold actualMarkAxialDeterminant actualTameNativeAxialDet
    rw [Q]
    simp only [Function.comp_apply,e]
  unfold actualMarkAxialDisplacement actualTameNativeAxialCorrection actualTameNativeAxialT actualTameNativeAxialZ
  rw [Δ]
  simp only [Function.comp_apply,e]
  congr 1 <;> congr 1 <;> rw [div_eq_mul_inv,div_eq_mul_inv] <;> ring

#print axioms original_actual_tame_native_axial_smooth
#print axioms original_actual_tame_native_axial_matches_source
end SAQG.Sections.Gravity.MaterialGramConnection
