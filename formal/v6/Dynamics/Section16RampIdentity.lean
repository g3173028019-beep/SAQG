import Dynamics.Section16RampHeat

/-! The real spectral ramp of the actual finite four-corner trace
has the same Laplace probes as the genuine positive exposure measure.
The affine trace pieces cancel before the improper transform. -/
namespace SAQG.Full.Dynamics.Section16RampIdentity
open MeasureTheory Set Filter SAQG.Quantum
open SAQG.Full.Dynamics.Section16RampHeat SAQG.Full.Dynamics.Section16StaticTrace
open scoped Topology Interval
noncomputable section
set_option maxHeartbeats 1050000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def traceRamp (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) (y : ℝ) :=
  ∑ i, ramp ((loadedPort S c hc).mass i) y

def traceRampRectangle (S : SpectralPort ι) (x a b : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (y : ℝ) :=
  traceRamp S (x+a+b) (by positivity) y+traceRamp S x hx y-
    traceRamp S (x+a) (by positivity) y-traceRamp S (x+b) (by positivity) y

theorem traceRamp_continuous (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) :
    Continuous (traceRamp S c hc) := by
  unfold traceRamp ramp
  fun_prop

theorem traceRampRectangle_continuous (S : SpectralPort ι) (x a b : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) :
    Continuous (traceRampRectangle S x a b hx ha hb) :=
  (((traceRamp_continuous S _ _).add (traceRamp_continuous S _ _)).sub
    (traceRamp_continuous S _ _)).sub (traceRamp_continuous S _ _)

theorem traceRamp_probe_formula (S : SpectralPort ι) (c d U t : ℝ) (hc : 0≤c)
    (ht : 0<t) (hd : ∀ i, d≤(loadedPort S c hc).mass i)
    (hU : ∀ i, (loadedPort S c hc).mass i≤U) :
    (∫ y in Icc d U, traceRamp S c hc y*Real.exp (-t*y)) =
      (loadedHeatTrace S t c-(Fintype.card ι : ℝ)*Real.exp (-t*d)+
      t*((∑ i, S.mass i^2)+c-(Fintype.card ι : ℝ)*d)*Real.exp (-t*d))/t^2 := by
  let m := (loadedPort S c hc).mass
  have hI (i : ι) : IntegrableOn (fun y=>ramp (m i) y*Real.exp (-t*y)) (Icc d U) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    unfold ramp
    fun_prop
  unfold traceRamp
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _=>hI i)]
  have hE : (∑ i, (∫ y in Icc d U, ramp ((loadedPort S c hc).mass i) y*Real.exp (-t*y))) =
      ∑ i, ((Real.exp (-t*(loadedPort S c hc).mass i)-Real.exp (-t*d)+
        t*((loadedPort S c hc).mass i-d)*Real.exp (-t*d))/t^2) :=
    Finset.sum_congr rfl (fun i _=>scalar_ramp_laplace d U _ t (hd i) (hU i) ht)
  rw [hE]
  simp_rw [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [loaded_heat_trace_eq_spectral_sum S c t hc]
  -- Distribute the load-independent and affine trace parts before the corner subtraction.
  simp_rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,loaded_trace_affine S c hc]

theorem actual_exposure_ceiling (S : SpectralPort ι) {c B : ℝ} (hc : 0≤c) (hB : c≤B) (i : ι) :
    (loadedPort S c hc).mass i≤(∑ j, S.mass j^2)+B := by
  have H := Finset.single_le_sum (f:=(loadedPort S c hc).mass)
    (fun j _=>((loadedPort S c hc).positive j).le) (Finset.mem_univ i)
  rw [loaded_trace_affine S c hc] at H
  exact H.trans (add_le_add_right hB _)

theorem axial_ramp_matches_positive_heat (S : SpectralPort ι) (x a b δ t : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (ht : 0<t) (hg : ∀ i, δ≤S.mass i^2) :
    let U := (∑ i, S.mass i^2)+(x+a+b)
    (∫ y in Icc δ U, traceRampRectangle S x a b hx ha hb y*Real.exp (-t*y)) =
      ∫ y, Real.exp (-t*y) ∂axialGapMeasure S x a b := by
  intro U
  let F (c : ℝ) (hc : 0≤c) (y : ℝ) := traceRamp S c hc y*Real.exp (-t*y)
  have hFi (c : ℝ) (hc : 0≤c) : IntegrableOn (F c hc) (Icc δ U) := by
    have hE : Continuous (fun y : ℝ=>Real.exp (-t*y)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact ((traceRamp_continuous S c hc).mul hE).continuousOn.integrableOn_compact isCompact_Icc
  have hCorner (c : ℝ) (hc : 0≤c) (hcap : c≤x+a+b) :
      (∫ y in Icc δ U, F c hc y) =
        (loadedHeatTrace S t c-(Fintype.card ι : ℝ)*Real.exp (-t*δ)+
          t*((∑ i, S.mass i^2)+c-(Fintype.card ι : ℝ)*δ)*Real.exp (-t*δ))/t^2 :=
    traceRamp_probe_formula S c δ U t hc ht (loaded_gap S c δ hc hg)
      (actual_exposure_ceiling S hc hcap)
  have hxa : 0≤x+a := by positivity
  have hxb : 0≤x+b := by positivity
  have hxab : 0≤x+a+b := by positivity
  have he (y : ℝ) :
      traceRampRectangle S x a b hx ha hb y*Real.exp (-t*y)=
        F (x+a+b) hxab y+F x hx y-F (x+a) hxa y-F (x+b) hxb y := by
    unfold traceRampRectangle F
    ring
  simp_rw [he]
  change (∫ y in Icc δ U, F (x+a+b) hxab y+F x hx y-F (x+a) hxa y-F (x+b) hxb y)=_
  have h₁ := integral_sub (((hFi _ hxab).add (hFi _ hx)).sub (hFi _ hxa)) (hFi _ hxb)
  have h₂ := integral_sub ((hFi _ hxab).add (hFi _ hx)) (hFi _ hxa)
  have h₃ := integral_add (hFi _ hxab) (hFi _ hx)
  simp only [Pi.sub_apply,Pi.add_apply] at h₁ h₂
  rw [h₁,h₂,h₃,hCorner _ hxab le_rfl,hCorner _ hx (by linarith),
    hCorner _ hxa (by linarith),hCorner _ hxb (by linarith)]
  have HH := loadedHeatTrace4_eq_mixed_heat S x a b δ t hx ha hb ht.le hg
  change loadedHeatTrace S t x+loadedHeatTrace S t (x+a+b)-loadedHeatTrace S t (x+a)-
    loadedHeatTrace S t (x+b)=t^2*(∫ y, Real.exp (-t*y) ∂axialGapMeasure S x a b) at HH
  have hT : (∫ y, Real.exp (-t*y) ∂axialGapMeasure S x a b) =
      (loadedHeatTrace S t x+loadedHeatTrace S t (x+a+b)-loadedHeatTrace S t (x+a)-
        loadedHeatTrace S t (x+b))/t^2 :=
    (eq_div_iff (pow_ne_zero 2 ht.ne')).2 (by simpa only [mul_comm] using HH.symm)
  rw [hT]
  ring

#print axioms axial_ramp_matches_positive_heat
end
end SAQG.Full.Dynamics.Section16RampIdentity
