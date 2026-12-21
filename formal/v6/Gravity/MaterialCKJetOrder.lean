import Gravity.MaterialMovingMarkGram

/-! §9 formal CK jet order for the literal mark, separate from PDE
existence, initial residual recovery, and angular patching. -/
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.QuietAnalyticChart
noncomputable section
set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only partials of total order ≤2, with strictly less than
two derivatives in the extension coordinate s. -/
structure LowerAngularJet (E : Type*) where
  q : E
  qy : E
  qyy : E
  qs : E
  qsy : E

def localJetQ (M : E×E→ℝ) (j : LowerAngularJet E) : E→L[ℝ]ℝ :=
  covectorS M (j.q,j.qy)-fderiv ℝ (covectorP M) (j.q,j.qy) (j.qy,j.qyy)

/-- The actual coordinate correction is a function Γ(q,q_s) of zeroth and
first s-jet. Its angular derivative introduces q_y and q_sy, not q_ss. -/
def localJetRemainder (M : E×E→ℝ) (Γ : E×E→E) (j : LowerAngularJet E) : ℝ :=
  lowerRemainder M (j.q,j.qy) (j.qs,j.qsy) (Γ (j.q,j.qs))
    (fderiv ℝ Γ (j.q,j.qs) (j.qy,j.qsy))

theorem local_jet_Q_eq (M : E×E→ℝ) (z : ℝ→E×E) (y : ℝ) (j : LowerAngularJet E)
    (hj : z y=(j.q,j.qy)) (hz : HasDerivAt z (j.qy,j.qyy) y)
    (hP : DifferentiableAt ℝ (covectorP M) (j.q,j.qy)) :
    covectorQ M z y = localJetQ M j := by
  unfold covectorQ localJetQ
  have hP' := hP.hasFDerivAt.comp_hasDerivAt_of_eq y hz hj.symm
  have hd : deriv (fun w => covectorP M (z w)) y=
      fderiv ℝ (covectorP M) (j.q,j.qy) (j.qy,j.qyy) := hP'.deriv
  rw [hd,hj]

theorem connection_angular_correction_order (Γ : E×E→E) (w : ℝ→E×E) (y : ℝ)
    (j : LowerAngularJet E) (hw0 : w y=(j.q,j.qs))
    (hw : HasDerivAt w (j.qy,j.qsy) y) (hΓ : DifferentiableAt ℝ Γ (j.q,j.qs)) :
    HasDerivAt (fun a => Γ (w a)) (fderiv ℝ Γ (j.q,j.qs) (j.qy,j.qsy)) y :=
  hΓ.hasFDerivAt.comp_hasDerivAt_of_eq y hw hw0.symm

/-- Substitute the equation PA_s=b1 before treating its angular
derivative as a term of the principal system. -/
theorem prescribed_P_flux (M : E×E→ℝ) (z : ℝ→E×E) (A : ℝ→E) (b₁ : ℝ→ℝ) (y : ℝ)
    (hP : (fun w => covectorP M (z w) (A w)) =ᶠ[𝓝 y] b₁) :
    deriv (fun w => covectorP M (z w) (A w)) y=deriv b₁ y :=
  hP.deriv_eq

theorem mark_order_two_normal_form (M : E×E→ℝ) (Γ : E×E→E)
    (z w : ℝ→E×E) (A : ℝ→E) (b₁ : ℝ→ℝ) (s y : ℝ)
    (j : LowerAngularJet E) {X V : ℝ→E×E}
    (hM : ∀ᶠ t in 𝓝 s, AnalyticAt ℝ M (X t))
    (hX : ∀ᶠ t in 𝓝 s, HasDerivAt X (V t) t)
    (hX0 : X s=z y) (hV0 : V s=(j.qs,j.qsy))
    (hZ0 : z y=(j.q,j.qy)) (hZ : HasDerivAt z (j.qy,j.qyy) y)
    (hW0 : w y=(j.q,j.qs)) (hW : HasDerivAt w (j.qy,j.qsy) y)
    (hΓ : DifferentiableAt ℝ Γ (j.q,j.qs))
    (hP : DifferentiableAt ℝ (covectorP M) (j.q,j.qy))
    (hV : HasDerivAt V (A y-Γ (w y),deriv A y-deriv (fun a => Γ (w a)) y) s)
    (hA : DifferentiableAt ℝ A y)
    (hforcing : (fun a => covectorP M (z a) (A a)) =ᶠ[𝓝 y] b₁) :
    HasDerivAt (deriv (M ∘ X))
      (localJetQ M j (A y)+deriv b₁ y+localJetRemainder M Γ j) s := by
  have hP' := hP.hasFDerivAt.comp_hasDerivAt_of_eq y hZ hZ0.symm
  have h := second_jet_with_covariant_correction M hM hX hV hX0 hP'.differentiableAt hA
  rw [local_jet_Q_eq M z y j hZ0 hZ hP,prescribed_P_flux M z A b₁ y hforcing,
    hZ0,hW0,hV0,(connection_angular_correction_order Γ w y j hW0 hW hΓ).deriv] at h
  exact h

end

#print axioms local_jet_Q_eq
#print axioms connection_angular_correction_order
#print axioms prescribed_P_flux
#print axioms mark_order_two_normal_form

end
end SAQG.Sections.Gravity.MaterialMarkRemainder

