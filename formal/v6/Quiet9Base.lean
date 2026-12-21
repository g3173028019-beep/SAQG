import Gravity.MaterialCKQuietTimeSecondForm
import Gravity.MaterialGramFieldChart

/-! §9, quiet reference. The curve varying x at fixed axialSource
is used to take an actual mixed derivative, including the compact connection. -/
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

def d0 : MovingInput := literalQuietTimeAxis
def d1 : MovingInput := ((0,1,0,0),0)
def d2 : MovingInput := ((0,0,1,0),0)
def d3 : MovingInput := ((0,0,0,1),0)

def l (p : ChartParameters) : ℝ := shearRate p.a p.b
def v (p : ChartParameters) : ℝ := p.b*(Real.cosh p.η/Real.sinh p.η)
def m (p : ChartParameters) : ℝ := -p.a*meridianFsRate*(Real.cosh p.η/Real.sinh p.η)
def r (p : ChartParameters) : ℝ := 1/(2*v p*(v p*l p-m p))

def form (p : ChartParameters) (y : ℝ) (u w : MovingInput) : Tangent :=
  secondForm (movingLaboratory p) (movingU p) (movingInv p) u w (temporalQuietRing 0 y)

theorem minor_pos (p : ChartParameters)
    (ha : 0 < p.a) (hb : 0 < p.b) (hη : 0 < p.η) (hab : p.a^2+p.b^2=1) :
    0 < v p*(v p*l p-m p) :=
  (manuscript_width_minor _ _ _ ha hb hη hab).2

theorem r_pos (p : ChartParameters)
    (ha : 0 < p.a) (hb : 0 < p.b) (hη : 0 < p.η) (hab : p.a^2+p.b^2=1) : 0 < r p := by
  unfold r
  rw [mul_assoc]
  exact one_div_pos.mpr (mul_pos (by norm_num) (minor_pos p ha hb hη hab))

def atZ (y z : ℝ) : MovingInput := ((0,0,z,y),0)
def w (p : ChartParameters) : MovingInput := d1 - l p • d2
def F (p : ChartParameters) (x : ℝ) := (f p.S0 p.d x+Z p.S0 p.d x)/Real.sqrt 2
def C (p : ChartParameters) (x : ℝ) := (Z p.S0 p.d x-f p.S0 p.d x)/Real.sqrt 2
def path (p : ChartParameters) (y z x : ℝ) : MovingInput :=
  ((0,x,z-p.b*F p x/p.a,y),0)

@[simp] theorem F_zero (p : ChartParameters) : F p 0 = 0 := by simp [F,f,Z]
@[simp] theorem C_zero (p : ChartParameters) : C p 0 = 0 := by simp [C,f,Z]
@[simp] theorem path_zero (p : ChartParameters) (y z : ℝ) : path p y z 0 = atZ y z := by
  simp [path,atZ]

theorem atZ_deriv (y : ℝ) : HasDerivAt (atZ y) d2 0 := by
  exact (((hasDerivAt_const 0 (0:ℝ)).prodMk ((hasDerivAt_const 0 (0:ℝ)).prodMk
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 y)))).prodMk
      (hasDerivAt_const 0 (0:FieldOffsets)))

theorem analytic_z (p : ChartParameters) (y z : ℝ)
    (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (atZ y z) := by
  obtain ⟨R,hR,h⟩ := moving_actual_field_analytic_tube p hd hh
  exact actual_moving_full_target_analytic p (h _ (show (0:ℝ) ∈ Set.Ioo (-R) R from
    ⟨neg_lt_zero.mpr hR,hR⟩))

theorem source_rates (p : ChartParameters) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    HasDerivAt (F p) meridianFsRate 0 ∧ HasDerivAt (C p) meridianFsRate 0 ∧
    HasDerivAt (B p.S0 p.d) 0 0 := by
  obtain ⟨R,hR,h⟩ := meridian_tube_exists p.S0 p.d hh
  have hZ := Z_hasDeriv p.S0 p.d R 0 ⟨neg_lt_zero.mpr hR,hR⟩ hR (fun u hu => (h u hu).1)
  have hf := f_hasDeriv p.S0 p.d 0 (by simpa [S] using hh) hd
  have hB := B_hasDeriv p.S0 p.d 0 (by simpa [S] using hh)
  rw [(equator_values p.S0 p.d).2.2.1] at hf
  rw [(equator_values p.S0 p.d).2.2.2] at hZ
  refine ⟨?_,?_,by simpa [B₁,S₁] using hB⟩
  · unfold F
    simpa only [meridianFsRate,zero_add] using (hf.fun_add hZ).div_const (Real.sqrt 2)
  · unfold C
    simpa only [meridianFsRate,sub_zero] using (hZ.fun_sub hf).div_const (Real.sqrt 2)

theorem path_deriv (p : ChartParameters) (y z : ℝ)
    (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    HasDerivAt (path p y z) (w p) 0 := by
  have dz := (hasDerivAt_const (0:ℝ) z).fun_sub
    (((source_rates p hd hh).1.const_mul p.b).div_const p.a)
  have dh := (((hasDerivAt_const 0 (0:ℝ)).prodMk ((hasDerivAt_id' (0:ℝ)).prodMk
    (dz.prodMk (hasDerivAt_const 0 y)))).prodMk (hasDerivAt_const 0 (0:FieldOffsets)))
  have hw : w p = (((0,1,0-p.b*meridianFsRate/p.a,0),0) : MovingInput) := by
    simp [w,d1,d2,l,shearRate,Prod.smul_mk,Prod.mk_sub_mk]
  rw [hw]
  exact dh

theorem symm (p : ChartParameters) (y : ℝ)
    (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) (u a : MovingInput) :
    form p y u a = form p y a u := by
  have h := analytic_z p y 0 hd hh
  exact raised_connection_torsion_free h.lab h.compact h.inverse h.inverseOn u a

theorem form_w (p : ChartParameters) (y : ℝ) :
    form p y (w p) d2 = form p y d1 d2 - l p • form p y d2 d2 := by
  apply Prod.ext
  · funext i
    simp only [form,w,secondForm,covariant,map_sub,map_smul,Prod.fst_sub,
      Prod.smul_fst,Pi.sub_apply,Pi.smul_apply]
  · simp only [form,w,secondForm,covariant,compactCovRate,bracket,lieRate,directionalRate,
      Prod.snd_sub,Prod.smul_snd,map_sub,map_smul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul]
    module

end
end SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

