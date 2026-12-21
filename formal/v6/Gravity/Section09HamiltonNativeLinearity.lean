import Gravity.Section09HamiltonSplitTame

/-! True linearity in the increment for the exact finite native
differential expressions, not formal distributivity of an unqualified
derivative on arbitrary functions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Quantum.CompactReference
open MaterialLinearExpression
variable {H I : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem MaterialLinearExpression.original_native_expression_linear_in_increment
    (A : MaterialLinearExpression H I) (U : Set H) (openU : IsOpen U)
    (smoothA : A.SmoothCoefficients U) (v w : I→H→ℝ)
    (hv : ∀ i,ContDiffOn ℝ ∞ (v i) U) (hw : ∀ i,ContDiffOn ℝ ∞ (w i) U)
    (c : ℝ) :
    EqOn (eval (fun i x=>c*v i x+w i x) A) (fun x=>c*eval v A x+eval w A x) U := by
  induction A with
  | zero =>
    intro q hq
    simp [eval]
  | slot i => exact fun q hq=>rfl
  | add A B a b =>
    intro q hq
    simp only [eval,a smoothA.1 hq,b smoothA.2 hq]
    ring
  | scale f A a =>
    intro q hq
    simp only [eval,a smoothA.2 hq]
    ring
  | diff d A a =>
    intro q hq
    have E : eval (fun i x=>c*v i x+w i x) A =ᶠ[𝓝 q]
        (fun x=>c*eval v A x+eval w A x) := by
      filter_upwards [openU.mem_nhds hq] with x hx using a smoothA hx
    have V : DifferentiableAt ℝ (eval v A) q :=
      ((A.eval_smooth v openU smoothA hv).contDiffAt (openU.mem_nhds hq)).differentiableAt (by simp)
    have W : DifferentiableAt ℝ (eval w A) q :=
      ((A.eval_smooth w openU smoothA hw).contDiffAt (openU.mem_nhds hq)).differentiableAt (by simp)
    change fderiv ℝ (eval (fun i x=>c*v i x+w i x) A) q d =
      c*fderiv ℝ (eval v A) q d+fderiv ℝ (eval w A) q d
    rw [E.fderiv_eq]
    have D :
        HasFDerivAt (fun x=>c*eval v A x+eval w A x)
          (c • fderiv ℝ (eval v A) q+fderiv ℝ (eval w A) q) q :=
      (V.hasFDerivAt.const_smul c).add W.hasFDerivAt
    rw [D.fderiv]
    rfl

namespace Moving9.Site
variable {L : Site H} {O : Set H}

private theorem smoothRows_linear_combo (c : ℝ) {h k : H→MaterialSmallMatrix} (q : H)
    (a : MaterialSmoothRows h q) (b : MaterialSmoothRows k q) :
    MaterialSmoothRows (fun x=>c • h x+k x) q := by
  intro i j
  exact ((a i j).const_smul c).add (b i j)

private theorem actual_slots_smooth_on (h k : H→MaterialSmallMatrix) (m n : H→ℝ)
    (hh : ∀ q∈O,MaterialSmoothRows h q) (hk : ∀ q∈O,MaterialSmoothRows k q)
    (hm : ContDiffOn ℝ ∞ m O) (hn : ContDiffOn ℝ ∞ n O) :
    (∀ i,ContDiffOn ℝ ∞ (actualMovingCorrectionSlots h m i) O) ∧
      (∀ i,ContDiffOn ℝ ∞ (actualMovingCorrectionSlots k n i) O) := by
  constructor
  · intro i
    cases i with
    | none => exact hm
    | some ij => exact fun q hq=>(hh q hq ij.1 ij.2).contDiffWithinAt
  · intro i
    cases i with
    | none => exact hn
    | some ij => exact fun q hq=>(hk q hq ij.1 ij.2).contDiffWithinAt

/-- The literal readouts of the donor's W and shift are linear for
smooth requests at a fixed actual current immersion. Coefficient
regularity belongs to the actual current coefficient bundle on O.
Support extension and moved site evaluation are separate. -/
theorem Valid.original_native_material_and_axial_increment_linear
    (valid : L.Valid O) (h k : H→MaterialSmallMatrix) (m n : H→ℝ)
    (hh : ∀ q∈O,MaterialSmoothRows h q) (hk : ∀ q∈O,MaterialSmoothRows k q)
    (hm : ContDiffOn ℝ ∞ m O) (hn : ContDiffOn ℝ ∞ n O)
    (ζ η : H→ℝ) (ell : MovingInput→L[ℝ]ℝ) (i : Fin 4)
    (sx : (actualMovingRegisteredCorrectionXExpression L.p L.X L.d L.N η ell).SmoothCoefficients O)
    (sa : (actualMovingRegisteredCorrectionAxialExpression L.p L.X L.d L.N ζ i).SmoothCoefficients O)
    (c : ℝ) (q : H) (hq : q∈O) :
    let h' := fun x=>c • h x+k x
    let m' := fun x=>c*m x+n x
    ell (η q • L.correction h' m' q)=
      c*ell (η q • L.correction h m q)+ell (η q • L.correction k n q) ∧
    ζ q*L.shift h' m' q i=
      c*(ζ q*L.shift h m q i)+ζ q*L.shift k n q i := by
  intro h' m'
  have h'rows : ∀ x∈O,MaterialSmoothRows h' x :=
    fun x hx=>smoothRows_linear_combo c x (hh x hx) (hk x hx)
  have gram : ∀ x∈O,(L.gram x).det≠0 :=
    fun x hx=>(valid.gram hx).self_of_nhds
  have D (u : H→MaterialSmallMatrix) (s : ∀ x∈O,MaterialSmoothRows u x) :
      ∀ x∈O,DifferentiableAt ℝ (actualMovingRegisteredOffsetCoordinates L.p L.X L.d L.N u) x :=
    fun x hx=>(valid.smDecoded s hx).differentiableAt (by simp)
  have R (u : H→MaterialSmallMatrix) (w : H→ℝ) (s : ∀ x∈O,MaterialSmoothRows u x) :
      eval (actualMovingCorrectionSlots u w)
        (actualMovingRegisteredCorrectionXExpression L.p L.X L.d L.N η ell) q=
          ell (η q • L.correction u w q) ∧
      eval (actualMovingCorrectionSlots u w)
        (actualMovingRegisteredCorrectionAxialExpression L.p L.X L.d L.N ζ i) q=
          ζ q*L.shift u w q i := by
    have a := original_actual_moving_registered_correction_x_expression_exact
      L.p L.X L.d L.N u w η ell valid.1 gram (D u s) hq
    have b := original_actual_moving_registered_correction_axial_expression_exact
      L.p L.X L.d L.N u w ζ valid.1 gram (D u s) i hq
    refine ⟨?_,?_⟩
    · simpa only [correction,actualMovingRegisteredW,actualMovingRegisteredOffset_is_offsetCoordinates]
        using a
    · simpa only [shift,deficit,offset,actualMovingRegisteredOffset_is_offsetCoordinates,mul_assoc]
        using b
  have hw := actual_slots_smooth_on h k m n hh hk hm hn
  have S : actualMovingCorrectionSlots h' m' =
      fun j x=>c*actualMovingCorrectionSlots h m j x+actualMovingCorrectionSlots k n j x := by
    funext j x
    cases j <;> rfl
  have xlin := original_native_expression_linear_in_increment _ O valid.1 sx
    (actualMovingCorrectionSlots h m) (actualMovingCorrectionSlots k n) hw.1 hw.2 c hq
  have alin := original_native_expression_linear_in_increment _ O valid.1 sa
    (actualMovingCorrectionSlots h m) (actualMovingCorrectionSlots k n) hw.1 hw.2 c hq
  rw [←S] at xlin alin
  exact ⟨by simpa only [(R h' m' h'rows).1,(R h m hh).1,(R k n hk).1] using xlin,
    by simpa only [(R h' m' h'rows).2,(R h m hh).2,(R k n hk).2] using alin⟩

#print axioms MaterialLinearExpression.original_native_expression_linear_in_increment
#print axioms Valid.original_native_material_and_axial_increment_linear
end Moving9.Site
end SAQG.Sections.Gravity.MaterialGramConnection

