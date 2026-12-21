import Dynamics.MovingGapReserve
import Dynamics.Moments

/-! §21, closing passive-midpoint test. A static midpoint from two anchored
springs is not the differential incidence. The dynamic device uses the
same loaded pair kernel and changes the coefficient at quadratic order. -/

noncomputable section
open Set Filter Topology MeasureTheory SAQG.Quantum
namespace SAQG.Full.Dynamics

theorem equal_springs_static_pin (κ r h : ℝ) :
    κ*((r-2*h)^2+r^2)/2 = κ*(r-h)^2+κ*h^2 := by ring

def differentialObserved (k B : ℝ) := k*B/(k+B)

theorem differential_inverse_from_minimum (k B h : ℝ) (hk : 0 < k) (hB : 0 ≤ B) :
    let rStar := k*h/(k+B)
    (∀ r : ℝ, k*(r-h)^2+B*r^2 =
      (k+B)*(r-rStar)^2+differentialObserved k B*h^2) ∧
      k*(rStar-h)^2+B*rStar^2 = differentialObserved k B*h^2 := by
  let rStar := k*h/(k+B)
  have H : k+B ≠ 0 := (by positivity : 0 < k+B).ne'
  have E (r : ℝ) : k*(r-h)^2+B*r^2 =
      (k+B)*(r-rStar)^2+differentialObserved k B*h^2 := by
    unfold differentialObserved rStar
    field_simp
    <;> ring
  exact ⟨E,by simpa using E rStar⟩

theorem differential_low_frequency (k : ℝ) (hk : k ≠ 0)
    (f : ℝ → ℝ) (a b : ℝ) (h₀ : f 0 = a) (hD : HasDerivAt f b 0) :
    let O := fun z => differentialObserved k (z*f z)
    Tendsto (fun z => O z/z) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun z => (O z-a*z)/z^2) (𝓝[>] 0) (𝓝 (b-a^2/k)) := by
  let O := fun z => differentialObserved k (z*f z)
  have Hf : Tendsto f (𝓝[>] 0) (𝓝 a) := by
    rw [← h₀]
    exact hD.continuousAt.continuousWithinAt
  have Hz : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have Hden : Tendsto (fun z => k+z*f z) (𝓝[>] 0) (𝓝 k) := by
    simpa using (tendsto_const_nhds (x:=k)).add (Hz.mul Hf)
  have hn : ∀ᶠ z in 𝓝[>] (0:ℝ), k+z*f z ≠ 0 := Hden.eventually (compl_singleton_mem_nhds_iff.mpr hk)
  have hi : Tendsto (fun z => k*f z/(k+z*f z)) (𝓝[>] 0) (𝓝 a) := by
    have H : Tendsto (fun z => k*f z/(k+z*f z)) (𝓝[>] 0) (𝓝 (k*a/k)) :=
      (Hf.const_mul k).div Hden hk
    simpa only [mul_div_cancel_left₀ _ hk] using H
  have hd : Tendsto (fun z => (f z-a)/z) (𝓝[>] 0) (𝓝 b) := by
    have H := hD.hasDerivWithinAt (s:=Ioi 0)
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)] at H
    have e : slope f 0 = fun z => (f z-a)/z := by
      funext z
      rw [slope_def_field,h₀,sub_zero]
    rwa [e] at H
  refine ⟨hi.congr' ?_,(hd.sub ((Hf.pow 2).div Hden hk)).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),hn] with z hz hnz
    have hzn : z ≠ 0 := (show 0<z from hz).ne'
    unfold differentialObserved
    field_simp
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),hn] with z hz hnz
    have hzn : z ≠ 0 := (show 0<z from hz).ne'
    change (f z-a)/z - (f z)^2/(k+z*f z) =
      (differentialObserved k (z*f z)-a*z)/z^2
    unfold differentialObserved
    generalize heq : k+z*f z = d at hnz ⊢
    field_simp [hnz,hzn]
    rw [← heq]
    <;> ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_differential_pair_midpoint
    (S : SpectralPort ι) (M x a b δ k I : ℝ) (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hk : k ≠ 0) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let A := I+M*guideWorkJ S.dynamics x a b/(4*Real.pi)
    let B := fun z => I*z+pairKernelZ S.dynamics M x a b z
    let O := fun z => differentialObserved k (B z)
    Tendsto (fun z => O z/z) (𝓝[>] 0) (𝓝 A) ∧
      Tendsto (fun z => (O z-A*z)/z^2)
        (𝓝[>] 0) (𝓝 (-pairCM M*P.inverseMoment 1-A^2/k)) := by
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  let A := I+M*guideWorkJ S.dynamics x a b/(4*Real.pi)
  let B := fun z => I*z+pairKernelZ S.dynamics M x a b z
  let f := fun z => I+pairRealFactor P M z
  have h₀ : f 0 = A := by
    unfold f A pairRealFactor
    rw [Complex.ofReal_zero, mixed_pair_complex_factor_calibrated S M x a b δ hx ha hb hd hg,
      Complex.ofReal_re]
  have hD : HasDerivAt f (-pairCM M*P.inverseMoment 1) 0 := by
    have hi : (↑(0:ℝ):ℂ) ∈ pairComplexDomain P := pairComplexDomain_of_gap P _ (by simpa using (neg_lt_zero.mpr P.gap_pos))
    have H := (pairRealFactor_hasDeriv P M 0 hi).const_add I
    convert H using 1
    unfold PositiveShearMeasure.inverseMoment
    simp only [pow_one,add_zero]
    congr 1
    apply integral_congr_ae
    filter_upwards [P.gap] with s hs
    exact (eq_div_iff (pow_ne_zero 2 (P.gap_pos.trans_le hs).ne')).2 (by
      field_simp
      <;> ring)
  have hE : ∀ᶠ z in 𝓝[>] (0:ℝ), z*f z = B z := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
    unfold f B
    rw [pairRealFactor_eq_measured P M z (show 0<z from hz).le,
      pairKernel_single_shear_measure S M x a b δ z hx hd hg (show 0<z from hz).le]
    unfold pairCM P
    ring
  obtain ⟨F,Q⟩ := differential_low_frequency k hk f A _ h₀ hD
  refine ⟨F.congr' (hE.mono fun z h => ?_), Q.congr' (hE.mono fun z h => ?_)⟩
  · change differentialObserved k (z*f z)/z = differentialObserved k (B z)/z
    rw [h]
  · change (differentialObserved k (z*f z)-A*z)/z^2 =
      (differentialObserved k (B z)-A*z)/z^2
    rw [h]

#print axioms actual_differential_pair_midpoint

end SAQG.Full.Dynamics
