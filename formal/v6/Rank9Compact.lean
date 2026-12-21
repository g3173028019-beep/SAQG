import Rank9Rates
import Quiet9Angular
/-! The true spatial compact accelerations.  The longitudinal curvature
term follows from differentiating the two-sided Euler orbit. -/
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
set_option maxHeartbeats 325000
set_option maxRecDepth 2500
attribute [local irreducible] movingLaboratory movingU movingInv


private theorem read_pure (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2)
    (u : MovingInput) (q : ℝ → MovingInput) (hq : q 0 = atZ y 0) (dq : HasDerivAt q u 0)
    (V : M3) (d : HasDerivAt (fun s => cur p u (q s)) V 0) :
    (form p y u u).2 = V := by
  have h := analytic_z p y 0 hd hh
  have D := (lieRate_analytic h.compact h.inverse u).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 dq hq.symm
  change compactCovRate (cur p u (atZ y 0)) (cur p u (atZ y 0))
    (fderiv ℝ (cur p u) (atZ y 0) u) = V
  simp only [compactCovRate,bracket,sub_self,smul_zero,add_zero]
  exact D.unique d

def latB (p : ChartParameters) : M3 := (p.k^2*Real.sin p.θ) • t2

theorem compact_zz (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    (form p y d2 d2).2 = rot p.θ (latB p) := by
  apply read_pure p y hd hh d2 (atZ y) rfl (atZ_deriv y)
  exact (axialBody_deriv p.k p.θ).congr_of_eventuallyEq
    (Eventually.of_forall fun s => cur_z p y s hd hh)

theorem compact_xz (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    (form p y d1 d2).2 = rot p.θ (l p • latB p) := by
  have e := congrArg Prod.snd (form_w p y)
  rw [symm p y hd hh (w p) d2,compact_wz p y hd hh,Prod.snd_sub,Prod.smul_snd,
    compact_zz p y hd hh] at e
  rw [rot_smul]
  exact sub_eq_zero.mp e.symm

theorem compact_xy (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    (form p y d1 d3).2 = rot p.θ ((-1/2:ℝ) • bracket (Kx p.κ p.k p.θ (l p)) (J y)) := by
  rw [symm p y hd hh]
  exact compact_y_mixed p y hd hh d1 _ (fun t => cur_x0 p t hd hh)

theorem compact_zy (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    (form p y d2 d3).2 = rot p.θ ((-1/2:ℝ) • bracket (Kz p.k p.θ) (J y)) := by
  rw [symm p y hd hh]
  exact compact_y_mixed p y hd hh d2 _ (fun t => (cur_z p t 0 hd hh).trans (axialBody_zero _ _))

def C1 (p : ChartParameters) (x : ℝ) : ℝ := (Z₁ p.S0 p.d x-f₁ p.S0 p.d x)/Real.sqrt 2
def bar1 (p : ChartParameters) (x : ℝ) : ℝ := p.b*F1 p x / p.a
def accX (p : ChartParameters) : M3 :=
  (-F2 p) • T0 p.κ + ((p.b*F2 p/p.a) • Kz p.k p.θ + (l p)^2 • latB p)

theorem compact_xx (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    (form p y d1 d1).2 = rot p.θ (accX p) := by
  apply read_pure p y hd hh d1 (atX y) rfl (atX_deriv y 0)
  have hS : p.S0 ≠ 0 := by
    intro he
    rw [he] at hh
    nlinarith [sq_nonneg p.d]
  have df := actual_f₁_slope p.S0 p.d hS hd hh
  have dz := actual_Z₁_slope p.S0 p.d hS hd hh
  have dF : HasDerivAt (F1 p) (F2 p) 0 := by
    unfold F1 F2
    simpa only [add_zero] using (df.fun_add dz).div_const (Real.sqrt 2)
  have dC : HasDerivAt (C1 p) (-F2 p) 0 := by
    unfold C1 F2
    simpa only [zero_sub,neg_div] using (dz.fun_sub df).div_const (Real.sqrt 2)
  have db : HasDerivAt (bar1 p) (p.b*F2 p/p.a) 0 := (dF.const_mul _).div_const _
  have db0 : HasDerivAt (barX p) (l p) 0 := ((source_rates p hd hh).1.const_mul _).div_const _
  have b0 : barX p 0 = 0 := by simp [barX]
  have b1 : bar1 p 0 = l p := by
    unfold bar1 F1 l shearRate
    rw [(actual_meridian_mix_rates p.S0 p.d).1]
  have dA := (axialBody_deriv p.k p.θ).scomp_of_eq 0 db0 b0.symm
  have D := (dC.smul_const (T0 p.κ)).fun_add (db.fun_smul dA)
  have e : ∀ᶠ x in 𝓝 (0:ℝ), cur p d1 (atX y x) =
      C1 p x • T0 p.κ + bar1 p x • axialBody p.k p.θ (barX p x) := by
    have hA : ∀ᶠ x in 𝓝 (0:ℝ), AnalyticAt ℝ (movingU p) (atX y x) :=
      (atX_deriv y 0).continuousAt.tendsto.eventually (analytic_z p y 0 hd hh).compact.eventually_analyticAt
    obtain ⟨R,hR,h⟩ := meridian_tube_exists p.S0 p.d hh
    have hN : Set.Ioo (-R) R ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hR) hR
    filter_upwards [hN,hA] with x hx ha
    have hz := Z_hasDeriv p.S0 p.d R x hx hR (fun u hu => (h u hu).1)
    have hf := f_hasDeriv p.S0 p.d x (h x hx).1 hd
    exact cur_x p y x _ _ ((hz.fun_sub hf).div_const _) ((((hf.fun_add hz).div_const _).const_mul _).div_const _) ha
  simp only [Function.comp_def,b1,b0,axialBody_zero] at D
  rw [accX,rot_add,rot_add,rot_smul,rot_smul,rot_smul,rot_T0,pow_two,← smul_smul,add_comm
      ((p.b*F2 p/p.a) • rot p.θ (Kz p.k p.θ))]
  exact D.congr_of_eventuallyEq e
#print axioms compact_xx
#print axioms compact_zz

end
end SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

