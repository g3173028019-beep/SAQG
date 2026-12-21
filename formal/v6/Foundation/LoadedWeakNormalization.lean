import Foundation.LoadedCompactAreaVariation
import Foundation.PolyakovMetricElimination
import Foundation.WessZuminoReal
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! main.tex 404–428: actual matrix-current Gram area, its precise
weak-gradient WZW normalization, and distinct finite continuations
with the same quadratic coefficient. The finite-gradient area itself
remains the explicit modeling choice it is in the long manuscript. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
open Filter Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

noncomputable def loadedCurrentGram (L R : Mat3) : Sym2 ℝ :=
  ⟨cutTracePair L L,cutTracePair L R,cutTracePair R R⟩

noncomputable def loadedAreaBySquaredScale (T κ : ℝ) (q : Sym2 ℝ) (L R : Mat3) (z : ℝ) : ℝ :=
  (-T)*Real.sqrt (-(auxPerturb q (auxScale κ (loadedCurrentGram L R)) z).det)

theorem loadedAreaBySquaredScale_is_actual (T κ s : ℝ) (q : Sym2 ℝ) (L R : Mat3) :
    loadedAreaBySquaredScale T κ q L R (s^2) =
      loadedCompactAreaDensity T κ q (s • L) (s • R) := by
  unfold loadedAreaBySquaredScale loadedCompactAreaDensity loadedCompactGamma
  simp only [cutTracePair_smul_left,cutTracePair_smul_right,auxPerturb,auxScale,loadedCurrentGram,Sym2.det]
  congr 2 <;> ring

theorem auxPerturb_neg_det_hasDerivAt_zero (q H : Sym2 ℝ) :
    HasDerivAt (fun z => -(auxPerturb q H z).det) (-auxiliaryCofactor q H) 0 := by
  have hL : HasDerivAt (fun z : ℝ => z*auxiliaryCofactor q H) (auxiliaryCofactor q H) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (auxiliaryCofactor q H)
  have h1 := HasDerivAt.fun_sub (hasDerivAt_const (0:ℝ) (-q.det)) hL
  have h2 : HasDerivAt (fun z : ℝ => z^2*H.det) 0 0 := by
    have hp : HasDerivAt (fun z : ℝ => z^2) 0 0 := by
      simpa [pow_two] using HasDerivAt.fun_mul (hasDerivAt_id (0:ℝ)) (hasDerivAt_id (0:ℝ))
    simpa using hp.mul_const H.det
  simpa only [auxPerturb_det_neg,zero_sub,sub_zero] using HasDerivAt.fun_sub h1 h2

theorem loadedArea_weak_WZW_coefficient (T κ k ℏ : ℝ) (q : Sym2 ℝ) (L R : Mat3)
    (hq : q.det < 0) (hNorm : T*κ = k*ℏ/(4*Real.pi)) :
    HasDerivAt (loadedAreaBySquaredScale T κ q L R)
      ((-k*ℏ/(8*Real.pi))*Real.sqrt (-q.det)*auxTrace q (loadedCurrentGram L R)) 0 := by
  let K := loadedCurrentGram L R
  let H := auxScale κ K
  let ρ := Real.sqrt (-q.det)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (neg_pos.mpr hq)
  have hsq : ρ^2 = -q.det := Real.sq_sqrt (neg_nonneg.mpr hq.le)
  have hD := auxPerturb_neg_det_hasDerivAt_zero q H
  have hDne : -(auxPerturb q H 0).det ≠ 0 := by rw [auxPerturb_zero]; exact neg_ne_zero.mpr hq.ne
  have hS : HasDerivAt (fun z : ℝ => Real.sqrt (-(auxPerturb q H z).det))
      ((1/(2*ρ))*(-auxiliaryCofactor q H)) 0 := by
    simpa only [Function.comp_def,auxPerturb_zero,ρ] using
      (Real.hasDerivAt_sqrt hDne).comp (0:ℝ) hD
  have hL : HasDerivAt (loadedAreaBySquaredScale T κ q L R)
      ((-T)*(1/(2*ρ)*(-auxiliaryCofactor q H))) 0 := HasDerivAt.const_mul (-T) hS
  have hCH : auxiliaryCofactor q H = κ*auxiliaryCofactor q K := by
    unfold H auxScale auxiliaryCofactor
    ring
  have hN : -k*ℏ/(8*Real.pi) = -(T*κ)/2 := by
    rw [hNorm]
    field_simp [Real.pi_ne_zero] <;> ring
  have hdet : q.det = -ρ^2 := by linarith
  have hEq : (-k*ℏ/(8*Real.pi))*ρ*auxTrace q K =
      (-T)*(1/(2*ρ)*(-auxiliaryCofactor q H)) := by
    rw [hN,hCH,auxTrace,hdet]
    field_simp [hρ.ne'] <;> ring
  change HasDerivAt (loadedAreaBySquaredScale T κ q L R) ((-k*ℏ/(8*Real.pi))*ρ*auxTrace q K) 0
  rw [hEq]
  exact hL

theorem loadedArea_weak_actual_current_limit (T κ k ℏ : ℝ)
    (q : Sym2 ℝ) (L R : Mat3) (hq : q.det < 0) (hNorm : T*κ = k*ℏ/(4*Real.pi)) :
    Tendsto (fun s : ℝ =>
      (loadedCompactAreaDensity T κ q (s • L) (s • R) - loadedCompactAreaDensity T κ q 0 0)/s^2)
      (𝓝[≠] (0:ℝ))
      (𝓝 ((-k*ℏ/(8*Real.pi))*Real.sqrt (-q.det)*auxTrace q (loadedCurrentGram L R))) := by
  have hc : ContinuousAt (fun s : ℝ => s^2) 0 := (continuous_id.pow 2).continuousAt
  have hp : Tendsto (fun s : ℝ => s^2) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,?_⟩
    · simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact pow_ne_zero 2 hs
  have hs := (loadedArea_weak_WZW_coefficient T κ k ℏ q L R hq hNorm).tendsto_slope.comp hp
  have h0 := loadedAreaBySquaredScale_is_actual T κ 0 q L R
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_smul] at h0
  simpa only [Function.comp_def,slope,sub_zero,vsub_eq_sub,smul_eq_mul,div_eq_mul_inv,mul_comm,
    loadedAreaBySquaredScale_is_actual,h0] using hs

noncomputable def loadedFourthOrderAlternative (T κ δ : ℝ) (q : Sym2 ℝ) (L R : Mat3) (z : ℝ) : ℝ :=
  loadedAreaBySquaredScale T κ q L R z+δ*(z*cutTracePair L L)^2

theorem loadedFourthOrder_same_weak_coefficient (T κ k ℏ δ : ℝ) (q : Sym2 ℝ) (L R : Mat3)
    (hq : q.det < 0) (hNorm : T*κ = k*ℏ/(4*Real.pi)) :
    HasDerivAt (loadedFourthOrderAlternative T κ δ q L R)
      ((-k*ℏ/(8*Real.pi))*Real.sqrt (-q.det)*auxTrace q (loadedCurrentGram L R)) 0 := by
  have hz : HasDerivAt (fun z : ℝ => z*cutTracePair L L) (cutTracePair L L) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (cutTracePair L L)
  have h2 : HasDerivAt (fun z : ℝ => δ*(z*cutTracePair L L)^2) 0 0 := by
    simpa [pow_two] using HasDerivAt.const_mul δ (HasDerivAt.fun_mul hz hz)
  have hp := HasDerivAt.fun_add (loadedArea_weak_WZW_coefficient T κ k ℏ q L R hq hNorm) h2
  rw [add_zero] at hp
  exact hp

theorem loadedFourthOrder_finite_distinct (T κ δ : ℝ) (q : Sym2 ℝ) (L R : Mat3)
    (hδ : δ ≠ 0) (hL : cutTracePair L L ≠ 0) :
    loadedFourthOrderAlternative T κ δ q L R 1 ≠ loadedAreaBySquaredScale T κ q L R 1 := by
  intro h
  unfold loadedFourthOrderAlternative at h
  have he : δ*(cutTracePair L L)^2 = 0 := by simp only [one_mul] at h; linarith
  exact (mul_ne_zero hδ (pow_ne_zero 2 hL)) he

theorem loadedArea_flipSpatial (T κ : ℝ) (q : Sym2 ℝ) (L R : Mat3) :
    loadedCompactAreaDensity T κ ⟨q.tt,-q.ts,q.ss⟩ L (-R) =
      loadedCompactAreaDensity T κ q L R := by
  simp only [loadedCompactAreaDensity,loadedCompactGamma,Sym2.det,cutTracePair,
    Matrix.mul_neg,Matrix.neg_mul,neg_neg,Matrix.trace_neg,Complex.neg_re]
  congr 2 <;> ring

theorem actualWZ_flip_orientation (k σ : ℝ) (U : SmoothSU3 VariationChart) (a b : Space3) (t : ℝ) :
    orientedRealBoxWZ k (-σ) U a b t = -orientedRealBoxWZ k σ U a b t := by
  unfold orientedRealBoxWZ
  ring

#print axioms loadedArea_weak_actual_current_limit
#print axioms loadedFourthOrder_same_weak_coefficient

end SAQG.Foundation.WessZumino
