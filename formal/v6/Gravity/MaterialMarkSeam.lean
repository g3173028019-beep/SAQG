import Gravity.MaterialMovingSeamSplit
import Gravity.MaterialNativeLabTangents
import Gravity.MaterialQuietMarkRows

/-! Literal first-jet mark is equivariant under the actual moving deck map.
Analytic common-tube existence and patching are separate obligations. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1250000

/-- The offset sign flip is linear; the translation by 2π is only
in the base point, not in its tangent. -/
def registeredDeckRate (v : MovingInput) : MovingInput :=
  (v.1,registeredDeckOffsets v.2)

theorem registered_deck_on_line (q v : MovingInput) (s : ℝ) :
    registeredDeck (straight q v s)=
      straight (registeredDeck q) (registeredDeckRate v) s := by
  apply Prod.ext
  · change (ct q+s*ct v,cx q+s*cx v,cz q+s*cz v,cy q+s*cy v+2*Real.pi)=
      (ct q+s*ct v,cx q+s*cx v,cz q+s*cz v,cy q+2*Real.pi+s*cy v)
    rw [add_right_comm (cy q) (s*cy v) (2*Real.pi)]
  · funext i
    fin_cases i <;> simp [registeredDeck,registeredDeckRate,registeredDeckOffsets,straight] <;> ring

theorem source_return_involutive : Ws*Ws=(1:M3) := by
  rw [Ws,Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

theorem literal_deck_inverse (p : ChartParameters) (q : MovingInput) :
    movingInv p (registeredDeck q)=Ws*movingInv p q := by
  have hl := moving_actual_inverse p (registeredDeck q)
  have hr : movingU p (registeredDeck q)*(Ws*movingInv p q)=1 := by
    rw [(literal_registered_field_right_return p q).2,Matrix.mul_assoc,
      ← Matrix.mul_assoc Ws Ws,source_return_involutive,Matrix.one_mul]
    exact mul_eq_one_comm.mp (moving_actual_inverse p q)
  calc
    movingInv p (registeredDeck q)=movingInv p (registeredDeck q)*1 := (Matrix.mul_one _).symm
    _=movingInv p (registeredDeck q)*(movingU p (registeredDeck q)*(Ws*movingInv p q)) := by rw [hr]
    _=Ws*movingInv p q := by rw [←Matrix.mul_assoc,hl,Matrix.one_mul]

theorem literal_deck_compact_velocity (p : ChartParameters) (q v : MovingInput)
    (h : DifferentiableAt ℝ (movingU p) q)
    (h' : DifferentiableAt ℝ (movingU p) (registeredDeck q)) :
    fderiv ℝ (movingU p) (registeredDeck q) (registeredDeckRate v)=
      fderiv ℝ (movingU p) q v * Ws := by
  have h₁ := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (quiet_native_straight_deriv q v)
    (by simp [straight])
  have h₂ := h'.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv (registeredDeck q) (registeredDeckRate v))
    (by simp [straight])
  have hr := h₁.mul_const Ws
  have he : (fun s : ℝ => movingU p (straight (registeredDeck q) (registeredDeckRate v) s))=
      fun s => movingU p (straight q v s)*Ws := by
    funext s
    rw [← registered_deck_on_line,(literal_registered_field_right_return p (straight q v s)).2]
  change HasDerivAt (fun s : ℝ => movingU p (straight (registeredDeck q) (registeredDeckRate v) s))
    (fderiv ℝ (movingU p) (registeredDeck q) (registeredDeckRate v)) 0 at h₂
  rw [he] at h₂
  exact h₂.unique hr

theorem literal_deck_compact_norm (p : ChartParameters) (q v : MovingInput)
    (h : DifferentiableAt ℝ (movingU p) q)
    (h' : DifferentiableAt ℝ (movingU p) (registeredDeck q)) :
    normSq p.κ (lieRate (movingU p) (movingInv p) (registeredDeckRate v) (registeredDeck q))=
      normSq p.κ (lieRate (movingU p) (movingInv p) v q) := by
  unfold lieRate directionalRate
  rw [literal_deck_compact_velocity p q v h h',literal_deck_inverse]
  unfold normSq
  have he := pair_conjugation p.κ Ws Ws
    (movingInv p q*fderiv ℝ (movingU p) q v)
    (movingInv p q*fderiv ℝ (movingU p) q v) source_return_involutive
  simpa only [Matrix.mul_assoc] using he

theorem literal_mark_deck_invariant (p : ChartParameters) (q v : MovingInput)
    (h : DifferentiableAt ℝ (movingU p) q)
    (h' : DifferentiableAt ℝ (movingU p) (registeredDeck q)) :
    movingActualMark p (registeredDeck q,registeredDeckRate v)=movingActualMark p (q,v) := by
  have hH : literalMovingHeight p (registeredDeck q)=literalMovingHeight p q := by
    simp [literalMovingHeight,registeredDeck,registeredDeckOffsets,ct,cx,cz,arcSource,tSource,
      centralSource,axialSource]
  have hR : movingRadius p (registeredDeck q)=movingRadius p q := by
    simp [movingRadius,registeredDeck,registeredDeckOffsets,cx]
  unfold movingActualMark actualJetMark
  dsimp only
  rw [literal_deck_compact_norm p q v h h',hH,hR,actual_azimuth_derivative,actual_azimuth_derivative]
  simp [registeredDeckRate,registeredDeckOffsets,cy]

#print axioms registered_deck_on_line
#print axioms source_return_involutive
#print axioms literal_deck_compact_velocity
#print axioms literal_mark_deck_invariant
end
end SAQG.Sections.Gravity.MaterialGramConnection

