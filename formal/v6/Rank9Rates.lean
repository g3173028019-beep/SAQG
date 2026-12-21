import Rank9Body
/-! The actual logarithmic derivative of both quiet transverse coordinate curves. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.Quiet9
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (nativeNormalBasis SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 2500
attribute [local irreducible] movingLaboratory movingU movingInv


theorem rankEuler (k θ : ℝ) (z : ℝ → ℝ) (s dz : ℝ) (hz : HasDerivAt z dz s) :
    HasDerivAt (fun t => G (k*z t) θ (k*z t))
      (G (k*z s) θ (k*z s) * (dz • axialBody k θ (z s))) s := by
  have e := (E_derivative t3 (k*z s)).scomp s (hz.const_mul k)
  have d := (e.mul_const (E t2 θ)).fun_mul e
  have cancel : G (k*z s) θ (k*z s) * Ad t3 (Ad t2 t3 (-θ)) (-(k*z s)) =
      E t3 (k*z s)*t3*E t2 θ*E t3 (k*z s) := by
    simp only [G,Ad,neg_neg,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (E t3 (k*z s)) (E t3 (-(k*z s))),E_cancel,Matrix.one_mul,
      ← Matrix.mul_assoc (E t2 θ) (E t2 (-θ)),E_cancel,Matrix.one_mul]
  rw [axialBody,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_add,cancel]
  simpa only [G,Function.comp_def,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul,
    mul_comm k dz,Matrix.mul_assoc] using! d

theorem rankBlock (p : ChartParameters) (y : ℝ) (c z : ℝ → ℝ) (s dc dz : ℝ)
    (hc : HasDerivAt c dc s) (hz : HasDerivAt z dz s) :
    HasDerivAt (fun t => P0 y * E (T0 p.κ) (c t) * G (p.k*z t) p.θ (p.k*z t))
      ((P0 y * E (T0 p.κ) (c s) * G (p.k*z s) p.θ (p.k*z s)) *
        (dc • T0 p.κ + dz • axialBody p.k p.θ (z s))) s := by
  have e := (E_derivative (T0 p.κ) (c s)).scomp s hc
  have d := (e.const_mul (P0 y)).fun_mul (rankEuler p.k p.θ z s dz hz)
  simpa only [Function.comp_def,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,
    (centre p.κ p.θ (p.k*z s)).eq] using! d

def cur (p : ChartParameters) : MovingInput → MovingInput → M3 :=
  lieRate (movingU p) (movingInv p)

theorem transverse_rate (p : ChartParameters) (y : ℝ) (q : ℝ → MovingInput)
    (u : MovingInput) (c z : ℝ → ℝ)
    (he : ∀ t, movingU p (q t) = P0 y * E (T0 p.κ) (c t) * G (p.k*z t) p.θ (p.k*z t))
    (s dc dz : ℝ) (hq : HasDerivAt q u s) (hc : HasDerivAt c dc s) (hz : HasDerivAt z dz s)
    (h : AnalyticAt ℝ (movingU p) (q s)) :
    cur p u (q s) = dc • T0 p.κ + dz • axialBody p.k p.θ (z s) := by
  have hh := h.differentiableAt.hasFDerivAt.comp_hasDerivAt s hq
  simp only [Function.comp_def,he] at hh
  have d := hh.unique (rankBlock p y c z s dc dz hc hz)
  unfold cur lieRate directionalRate
  rw [← he] at d
  exact (congrArg (fun X : M3 => movingInv p (q s)*X) d).trans (by
    rw [← Matrix.mul_assoc,moving_actual_inverse,Matrix.one_mul])

theorem cur_z (p : ChartParameters) (y s : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    cur p d2 (atZ y s) = axialBody p.k p.θ s := by
  have ds : HasDerivAt (atZ y) d2 s :=
    (((hasDerivAt_const s (0:ℝ)).prodMk ((hasDerivAt_const s (0:ℝ)).prodMk
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y)))).prodMk
        (hasDerivAt_const s (0:FieldOffsets)))
  have d := transverse_rate p y (atZ y) d2 (fun _ => 0) (fun s => s)
    (by intro s; rw [z_U,E_zero,Matrix.mul_one]) s 0 1 ds (hasDerivAt_const _ _) (hasDerivAt_id' _)
    (analytic_z p y s hd hh).compact
  simpa only [zero_smul,one_smul,zero_add] using d

def atX (y x : ℝ) : MovingInput := ((0,x,0,y),0)
def barX (p : ChartParameters) (x : ℝ) : ℝ := p.b*F p x/p.a

theorem atX_deriv (y s : ℝ) : HasDerivAt (atX y) d1 s :=
  (((hasDerivAt_const s (0:ℝ)).prodMk ((hasDerivAt_id' s).prodMk
    (hasDerivAt_const s ((0,y):ℝ×ℝ)))).prodMk (hasDerivAt_const s (0:FieldOffsets)))

theorem cur_x (p : ChartParameters) (y s dc dz : ℝ)
    (hc : HasDerivAt (C p) dc s) (hz : HasDerivAt (barX p) dz s)
    (h : AnalyticAt ℝ (movingU p) (atX y s)) :
    cur p d1 (atX y s) = dc • T0 p.κ + dz • axialBody p.k p.θ (barX p s) := by
  apply transverse_rate p y (atX y) d1 (C p) (barX p) _ s dc dz (atX_deriv y s) hc hz h
  intro x
  have he : atX y x = path p y (barX p x) x := by simp [atX,path,barX]
  rw [he,path_U]

theorem cur_x0 (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    cur p d1 (atZ y 0) = rot p.θ (Kx p.κ p.k p.θ (l p)) := by
  obtain ⟨dF,dC,_⟩ := source_rates p hd hh
  have e := cur_x p y 0 _ _ dC ((dF.const_mul p.b).div_const p.a) (analytic_z p y 0 hd hh).compact
  rw [show barX p 0 = 0 by simp [barX],axialBody_zero] at e
  rw [Kx,rot_add,rot_smul,rot_smul,rot_T0]
  exact e

end
end SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

