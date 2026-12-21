import Quiet9Lab

/-! §9, equations for the quiet spatial solve. The full vector identity
makes no independence assumption on the normals used to test it. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.Quiet9
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2200
attribute [local irreducible] movingLaboratory movingU movingInv


theorem width_identity (p : ChartParameters)
    (ha : 0 < p.a) (hb : 0 < p.b) (hη : 0 < p.η) (hab : p.a^2+p.b^2=1) :
    -(Real.sinh p.η*Real.sinh p.η) + 2*r p * (-(bWidth p.b p.η*arcRate p)) = 0 := by
  have hs := (Real.sinh_pos_iff.mpr hη).ne'
  have hv : bWidth p.b p.η = v p * Real.sinh p.η := by
    unfold bWidth v
    field_simp
  have hw : arcRate p = -(v p*l p-m p)*Real.sinh p.η := by
    unfold arcRate longRate v m
    field_simp
    ring
  have e : -(bWidth p.b p.η*arcRate p) =
      (v p*(v p*l p-m p))*(Real.sinh p.η*Real.sinh p.η) := by
    rw [hv,hw]
    ring
  rw [e,r,mul_assoc (2:ℝ) (v p)]
  have hp := minor_pos p ha hb hη hab
  generalize v p*(v p*l p-m p) = k at hp ⊢
  field_simp
  ring

theorem quiet_identity (p : ChartParameters) (y : ℝ)
    (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2)
    (ha : 0 < p.a) (hb : 0 < p.b) (hη : 0 < p.η) (hab : p.a^2+p.b^2=1) :
    form p y d0 d0 + (2*r p) • form p y d1 d2 - (2*l p*r p) • form p y d2 d2 = 0 ∧
    form p y d0 d3 = 0 := by
  obtain ⟨ht,hy⟩ := time_entries p y hd hh ha.ne' hab
  refine ⟨?_,hy⟩
  calc
    _ = form p y d0 d0 + (2*r p) • form p y (w p) d2 := by
      rw [form_w]
      module
    _ = 0 := by
      rw [ht,wz p y hd hh,smul_smul,← add_smul,width_identity p ha hb hη hab,zero_smul]

/-- Pair with all six spatial tests at once. The mixed time-angular
coefficient can be arbitrary in this quiet contraction. -/
theorem quiet_six_pairings (p : ChartParameters) (y : ℝ)
    (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2)
    (ha : 0 < p.a) (hb : 0 < p.b) (hη : 0 < p.η) (hab : p.a^2+p.b^2=1)
    (N : Fin 6 → Tangent) (c : ℝ) (i : Fin 6) :
    targetPair p.κ (form p y d0 d0) (N i) +
      (2*r p) * targetPair p.κ (form p y d1 d2) (N i) -
      (2*l p*r p) * targetPair p.κ (form p y d2 d2) (N i) +
      (2*c) * targetPair p.κ (form p y d0 d3) (N i) = 0 := by
  obtain ⟨h,hy⟩ := quiet_identity p y hd hh ha hb hη hab
  have H := congrArg (targetLowering p.κ (N i)) (show
    form p y d0 d0 + (2*r p) • form p y d1 d2 - (2*l p*r p) • form p y d2 d2 +
    (2*c) • form p y d0 d3 = 0 by rw [h,hy,smul_zero,add_zero])
  simp only [map_add,map_sub,map_smul,smul_eq_mul,map_zero] at H
  exact H

#print axioms r_pos
#print axioms quiet_identity
#print axioms quiet_six_pairings
end
end SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

