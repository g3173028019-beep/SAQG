import Gravity.Section09MovingMetric
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1200
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
open MaterialLinearExpression
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
namespace Site
variable {L : Site H} {q : H}

variable {O : Set H} {h : H → MaterialSmallMatrix} {m : H → ℝ}
attribute [local irreducible] Matrix.det actualMaterialMissingArray actualMaterialLocalMetricTest

def decoded (L : Site H) (h : H → MaterialSmallMatrix) :=
  actualMovingRegisteredOffsetCoordinates L.p L.X L.d L.N h
def deficit (L : Site H) (h : H → MaterialSmallMatrix) (m : H → ℝ) (x : H) :=
  m x - actualMovingMarkResponse L.p L.X (L.offset h) (L.d 3) x
def shift (L : Site H) (h : H → MaterialSmallMatrix) (m : H → ℝ) (x : H) (j : Fin 4) :=
  actualMovingMarkAxialFactor L.p L.X L.d x j * L.deficit h m x
def correction (L : Site H) (h : H → MaterialSmallMatrix) (m : H → ℝ) :=
  actualMovingRegisteredW L.p L.X L.d L.N h m
def axialPart (L : Site H) (h : H → MaterialSmallMatrix) (m : H → ℝ) :=
  actualMovingMarkAxialDisplacement L.p L.X L.d (L.deficit h m)

theorem Valid.smDecoded (a : L.Valid O) (hh : ∀ x∈O, MaterialSmoothRows h x)
    (hq : q∈O) : ContDiffAt ℝ ∞ (L.decoded h) q := by
  obtain ⟨d,r⟩ := a.2 q hq
  have t (i : Fin 13) : ContDiffAt ℝ ∞ (fun x=>tangentReadings (L.V h x) i) q := by
    simp_rw [←actualTameNativeReading_eval]
    exact (actualTameNativeReading i).contDiff.contDiffAt.comp q (a.smV hh hq)
  exact contDiffAt_pi.mpr ((d.smD.inv r.decoder).mulVec t)

private theorem smooth_inr {Y : H → FieldOffsets} {x : H}
    (d : ContDiffAt ℝ ∞ Y x) : ContDiffAt ℝ ∞ (fun x => offsetDirection (Y x)) x :=
  (ContinuousLinearMap.inr ℝ Spacetime FieldOffsets).contDiff.contDiffAt.comp x d

theorem Valid.smOffset (a : L.Valid O) (hh : ∀ x∈O, MaterialSmoothRows h x)
    (hq : q∈O) : ContDiffAt ℝ ∞ (L.offset h) q :=
  by
    rw [offset,actualMovingRegisteredOffset_is_offsetCoordinates]
    exact smooth_inr (a.smDecoded hh hq)

theorem Valid.smDeficit (a : L.Valid O) (hh : ∀ x∈O, MaterialSmoothRows h x)
    (hm : ContDiffAt ℝ ∞ m q) (hq : q∈O) : ContDiffAt ℝ ∞ (L.deficit h m) q := by
  have d := (a.2 q hq).1
  have v := a.smOffset hh hq
  exact hm.sub ((d.smS.clm_apply v).add
    (d.smP.clm_apply ((v.fderiv_right (by simp)).clm_apply contDiffAt_const)))

theorem Valid.smShift (a : L.Valid O) (hh : ∀ x∈O, MaterialSmoothRows h x)
    (hm : ContDiffAt ℝ ∞ m q) (hq : q∈O) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun x=>L.shift h m x i) q := by
  obtain ⟨d,r⟩ := a.2 q hq
  apply ContDiffAt.mul _ (a.smDeficit hh hm hq)
  change ContDiffAt ℝ ∞ (fun x=>actualMovingMarkAxialFactor L.p L.X L.d x i) q
  by_cases u : i=0
  · simp only [actualMovingMarkAxialFactor,u,ite_true]
    exact (d.smP.clm_apply (d.smX 2)).neg.div d.smAxial r.axial
  by_cases v : i=2
  · simp only [actualMovingMarkAxialFactor,v,ite_true,show (2:Fin 4)≠0 by decide,ite_false]
    exact (d.smP.clm_apply (d.smX 0)).div d.smAxial r.axial
  simp only [actualMovingMarkAxialFactor,u,v,ite_false]
  exact contDiffAt_const

theorem Valid.smAxialPart (a : L.Valid O) (hh : ∀ x∈O, MaterialSmoothRows h x)
    (hm : ContDiffAt ℝ ∞ m q) (hq : q∈O) : ContDiffAt ℝ ∞ (L.axialPart h m) q := by
  have d := (a.2 q hq).1
  exact ((a.smShift hh hm hq 0).smul (d.smX 0)).add ((a.smShift hh hm hq 2).smul (d.smX 2))

theorem Valid.smCorrection (a : L.Valid O) (hh : ∀ x∈O, MaterialSmoothRows h x)
    (hm : ContDiffAt ℝ ∞ m q) (hq : q∈O) : ContDiffAt ℝ ∞ (L.correction h m) q :=
  (a.smOffset hh hq).add (a.smAxialPart hh hm hq)

theorem Valid.mark (a : L.Valid O) (hh : ∀ x∈O, MaterialSmoothRows h x)
    (hm : ContDiffAt ℝ ∞ m q) (hq : q∈O) :
    actualMovingMarkResponse L.p L.X (L.correction h m) (L.d 3) q = m q := by
  have d := (a.2 q hq).1
  have A := (a.smOffset hh hq).differentiableAt (by simp)
  have B := (a.smAxialPart hh hm hq).differentiableAt (by simp)
  have hs : ∀ᶠ x in 𝓝 q,L.axial x ≠ 0 := by
    filter_upwards [a.1.mem_nhds hq] with x hx using (a.2 x hx).2.axial
  have t : actualMovingMarkResponse L.p L.X (L.axialPart h m) (L.d 3) q = L.deficit h m q :=
    original_moving_native_axial_mark_response L.p L.X L.d _ q hs (d.smP.differentiableAt (by simp)) B
  change actualMovingMarkResponse L.p L.X (fun x => L.offset h x + L.axialPart h m x) (L.d 3) q = _
  have e : actualMovingMarkResponse L.p L.X (fun x => L.offset h x + L.axialPart h m x) (L.d 3) q =
      actualMovingMarkResponse L.p L.X (L.offset h) (L.d 3) q +
        actualMovingMarkResponse L.p L.X (L.axialPart h m) (L.d 3) q := by
    simp only [actualMovingMarkResponse,(A.hasFDerivAt.fun_add B.hasFDerivAt).fderiv,
      add_apply,map_add]
    ring
  rw [e,t,deficit]
  exact add_sub_cancel _ _

theorem Valid.mark_derivative (a : L.Valid O) (hh : ∀ x∈O, MaterialSmoothRows h x)
    (hm : ContDiffAt ℝ ∞ m q) (hq : q∈O) :
    HasDerivAt (fun t : ℝ => movingActualMark L.p
      (actualMovingMarkJet (fun x => L.X x + t • L.correction h m x) (L.d 3) q)) (m q) 0 := by
  have d := (a.2 q hq).1
  have t := original_moving_native_mark_has_literal_derivative L.p L.X (L.correction h m)
    (L.d 3) q (d.sx.differentiableAt (by simp))
    ((a.smCorrection hh hm hq).differentiableAt (by simp)) (d.mark.differentiableAt (by simp))
  rw [a.mark hh hm hq] at t
  exact t

#print axioms Valid.smCorrection
#print axioms Valid.mark_derivative

end Site
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9
end
