import Gravity.Section09HighestNativeCompositionJet
import Gravity.Section09PhysicalTemporalSecondFormJet
import Gravity.Section09NativeFourthControlReadback

/-! The highest-jet perturbation of the actual native fields in the
Lorentz laboratory × left-log compact target. No linearization of the
coordinate embedding or replacement of the physical B_tt is assumed. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialCurl SAQG.Sections.Gravity.MaterialMarkRemainder
open scoped ContDiff Topology Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

def actualNativeTemporalBtt (p : ChartParameters) (X : ℝ→MovingInput) (t : ℝ) : Tangent :=
  secondForm (movingLaboratory p ∘ X) (movingU p ∘ X) (movingInv p ∘ X) 1 1 t

theorem original_native_lower_temporal_composition_jets
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (φ : X→Y) (f g : ℝ→X) (q : ℝ)
    (hφ : ContDiffAt ℝ 4 φ (f q)) (hf : ContDiffAt ℝ 4 f q) (hg : ContDiffAt ℝ 4 g q)
    (lower : ∀ n≤3,iteratedDeriv n g q=iteratedDeriv n f q) :
    ∀ n≤3,iteratedDeriv n (φ ∘ g) q=iteratedDeriv n (φ ∘ f) q := by
  intro n hn
  cases n with
  | zero => exact congrArg φ (lower 0 (by decide))
  | succ n =>
    have h4 : ((n+1:ℕ):ℕ∞ω)≤4 := by
      exact_mod_cast (show n+1≤4 from hn.trans (by decide))
    have V := original_native_composition_highest_temporal_jet φ f g q (n+1) (by omega)
      (hφ.of_le h4) (hf.of_le h4) (hg.of_le h4) (fun k hk=>lower k (Nat.le_of_lt_succ (hk.trans_le (by omega))))
    rw [lower (n+1) hn,sub_self,map_zero] at V
    exact sub_eq_zero.mp V

theorem original_actual_native_Btt_fourth_temporal_response
    (p : ChartParameters) (X Y : ℝ→MovingInput) (q : ℝ)
    (AX : ContDiffAt ℝ 4 X q) (AY : ContDiffAt ℝ 4 Y q)
    (phys : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X q))
    (lower : ∀ n≤3,iteratedDeriv n Y q=iteratedDeriv n X q)
    (Z : MovingInput) (top : iteratedDeriv 4 Y q=iteratedDeriv 4 X q+Z) :
    (∀ i,iteratedDeriv 2 (fun t=>(actualNativeTemporalBtt p Y t).1 i) q-
        iteratedDeriv 2 (fun t=>(actualNativeTemporalBtt p X t).1 i) q =
          (actualChartVelocity p (X q) Z).1 i) ∧
    (iteratedDeriv 2 (fun t=>(actualNativeTemporalBtt p Y t).2) q-
        iteratedDeriv 2 (fun t=>(actualNativeTemporalBtt p X t).2) q =
          (actualChartVelocity p (X q) Z).2) := by
  have x0 : Y q=X q := lower 0 (by decide)
  have V : iteratedDeriv 4 Y q-iteratedDeriv 4 X q=Z := by rw [top]; abel
  have C (φ : MovingInput→M3) (hφ : ContDiffAt ℝ 4 φ (X q)) :
      iteratedDeriv 4 (φ ∘ Y) q-iteratedDeriv 4 (φ ∘ X) q=fderiv ℝ φ (X q) Z := by
    have J := original_native_composition_highest_temporal_jet φ X Y q 4 (by decide) hφ AX AY
      (fun k hk=>lower k (Nat.le_of_lt_succ hk))
    rwa [V] at J
  refine ⟨?_,?_⟩
  · intro i
    let φ := fun x=>movingLaboratory p x i
    have P : ContDiffAt ℝ 4 φ (X q) := (phys.lab i).contDiffAt.of_le le_top
    have J := original_native_composition_highest_temporal_jet φ X Y q 4 (by decide) P AX AY
      (fun k hk=>lower k (Nat.le_of_lt_succ hk))
    rw [V] at J
    unfold actualNativeTemporalBtt
    rw [actual_pure_temporal_lab_second_form_read,actual_pure_temporal_lab_second_form_read]
    have R (f : ℝ→ℝ) : iteratedDeriv 2 (iteratedDeriv 2 f)=iteratedDeriv 4 f := by
      rw [iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate,
        ←Function.iterate_add_apply]
    rw [R,R]
    exact J
  · let U := movingU p
    let Ui := movingInv p
    have hU : ContDiffAt ℝ 4 U (X q) := phys.compact.contDiffAt.of_le le_top
    have hUi : ContDiffAt ℝ 4 Ui (X q) := phys.inverse.contDiffAt.of_le le_top
    have yU : ContDiffAt ℝ 4 U (Y q) := x0.symm ▸ hU
    have yUi : ContDiffAt ℝ 4 Ui (Y q) := x0.symm ▸ hUi
    have Eq := original_actual_temporal_compact_second_form_fourth_response
      (movingLaboratory p ∘ X) (movingLaboratory p ∘ Y)
      (U ∘ X) (Ui ∘ X) (U ∘ Y) (Ui ∘ Y) q (hU.comp q AX) (yU.comp q AY)
      ((hUi.comp q AX).of_le (by decide)) ((yUi.comp q AY).of_le (by decide))
      (original_native_lower_temporal_composition_jets U X Y q hU AX AY lower)
      (original_native_lower_temporal_composition_jets Ui X Y q hUi AX AY lower)
    exact Eq.trans (congrArg (fun z=>Ui (X q)*z) (C U hU))

#print axioms original_native_lower_temporal_composition_jets
#print axioms original_actual_native_Btt_fourth_temporal_response
end
end SAQG.Sections.Gravity.MaterialGramConnection
