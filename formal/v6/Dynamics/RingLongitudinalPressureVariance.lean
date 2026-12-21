import Dynamics.RingLoadedTensionWinding
import Dynamics.RingUniformHolonomyFluctuations

/-! Original §23 lines 6928–6929. Separate physical longitudinal
pressure is `−𝒯`, not `J−𝒯`. Its positive variance uses the actual
loaded winding and the same normalized angle law. -/
namespace SAQG.Full.Dynamics
open Set MeasureTheory Filter SAQG.Quantum
noncomputable section
set_option maxHeartbeats 1200000

private theorem uniformAverage_sub_continuous (f g : ℝ→ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    uniformHolonomyAverage (fun t => f t-g t)=uniformHolonomyAverage f-uniformHolonomyAverage g := by
  simp only [uniformHolonomyAverage_interval]
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),sub_div]

private theorem uniformAverage_add_continuous (f g : ℝ→ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    uniformHolonomyAverage (fun t => f t+g t)=uniformHolonomyAverage f+uniformHolonomyAverage g := by
  simp only [uniformHolonomyAverage_interval]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),add_div]

private theorem uniform_cosine_modes (w n : ℤ) :
    uniformHolonomyAverage
      (fun θ => Real.cos ((w:ℝ)*θ)*Real.cos ((n:ℝ)*θ))=
      ((if w=n then (1:ℝ) else 0)+(if w=(-n) then 1 else 0))/2 := by
  let f := fun θ => Real.cos (((w-n:ℤ):ℝ)*θ)
  let g := fun θ => Real.cos (((w+n:ℤ):ℝ)*θ)
  have h : (fun θ => Real.cos ((w:ℝ)*θ)*Real.cos ((n:ℝ)*θ))=
      (fun θ => (1/2:ℝ)*(f θ+g θ)) := by
    funext θ
    have h0 := Real.two_mul_cos_mul_cos ((w:ℝ)*θ) ((n:ℝ)*θ)
    rw [show (w:ℝ)*θ-(n:ℝ)*θ=(((w-n:ℤ):ℝ)*θ) by push_cast; ring,
        show (w:ℝ)*θ+(n:ℝ)*θ=(((w+n:ℤ):ℝ)*θ) by push_cast; ring] at h0
    dsimp only [f,g]
    linarith only [h0]
  rw [h,uniformHolonomyAverage_scale,uniformAverage_add_continuous _ _
    (by unfold f; fun_prop) (by unfold g; fun_prop)]
  unfold f g
  rw [uniformHolonomyAverage_cos,uniformHolonomyAverage_cos]
  have e₁ : w-n=0 ↔ w=n := sub_eq_zero
  have e₂ : w+n=0 ↔ w=(-n) := by omega
  simp only [e₁,e₂]
  ring

private theorem uniform_winding_cosine_mode (A : ℤ→ℝ) (n : ℤ)
    (hA : Summable (fun w => ‖A w‖)) :
    uniformHolonomyAverage
      (fun θ => (∑' w : ℤ,Real.cos ((w:ℝ)*θ)*A w)*Real.cos ((n:ℝ)*θ))=
      (A n+A (-n))/2 := by
  have h : (fun θ => (∑' w : ℤ,Real.cos ((w:ℝ)*θ)*A w)*Real.cos ((n:ℝ)*θ))=
      (fun θ => ∑' w : ℤ,A w*(Real.cos ((w:ℝ)*θ)*Real.cos ((n:ℝ)*θ))) := by
    funext θ
    rw [←tsum_mul_right]
    exact tsum_congr (fun w => by ring)
  rw [h,uniformHolonomyAverage_tsum _ _ (fun w => by fun_prop) hA]
  · simp_rw [uniformHolonomyAverage_scale,uniform_cosine_modes]
    have hterm (w : ℤ) :
        A w * (((if w=n then (1:ℝ) else 0)+(if w=(-n) then 1 else 0))/2)=
        ((if w=n then A w else 0)+(if w=(-n) then A w else 0))/2 := by
      calc
        _ = (A w*(if w=n then (1:ℝ) else 0)+A w*(if w=(-n) then 1 else 0))/2 := by ring
        _ = _ := by simp only [mul_ite,mul_one,mul_zero]
    have hs (k : ℤ) : Summable (fun w : ℤ => if w=k then A w else 0) :=
      summable_of_ne_finset_zero (s:={k}) (fun w hw => by
        have hn : w≠k := by simpa using hw
        simp [hn])
    simp_rw [hterm,div_eq_mul_inv,tsum_mul_right]
    rw [(hs n).tsum_add (hs (-n)),tsum_ite_eq,tsum_ite_eq]
  · intro w θ
    rw [norm_mul,norm_mul,Real.norm_eq_abs (Real.cos ((w:ℝ)*θ)),Real.norm_eq_abs (Real.cos ((n:ℝ)*θ))]
    have hc : abs (Real.cos ((w:ℝ)*θ)) * abs (Real.cos ((n:ℝ)*θ)) ≤ 1 :=
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _)
    exact mul_le_of_le_one_right (norm_nonneg _) hc

private theorem tension_winding_abs_summable (P : PositiveRingHeat) (l : ℝ) (hl : 0<l) :
    Summable (fun w : ℤ => ‖actualTensionWinding P w l‖) := by
  have hJ : Summable (fun w => ringImage P w l) := by
    simpa only [mul_zero,Real.cos_zero,one_mul] using windingEnergy_summable P 0 l hl
  have hP : Summable (fun w => ringPressureImage P w l) := by
    simpa only [mul_zero,Real.cos_zero,one_mul] using windingPressure_summable P 0 l hl
  refine (hJ.add hP).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro w
  unfold actualTensionWinding
  exact (norm_sub_le _ _).trans_eq (by
    rw [Real.norm_of_nonneg (ringImage_pos P w l hl).le,
      Real.norm_of_nonneg (ringPressureImage_nonneg P w l hl)])

theorem actual_longitudinal_tension_image_sum (P : PositiveRingHeat) (θ l : ℝ) (hl : 0<l) :
    ringAxialTension P θ l=(8*Real.pi)⁻¹*∑' w : ℤ,
      Real.cos ((w:ℝ)*θ)*actualTensionWinding P w l := by
  have h : ringAxialTension P θ l=ringImageEnergy P θ l-ringAxialNullStress P θ l := by
    unfold ringAxialNullStress
    ring
  rw [h,ringImageEnergy,ringAxialNullStress_image_sum P θ l hl,←mul_sub]
  rw [←(windingEnergy_summable P θ l hl).tsum_sub (windingPressure_summable P θ l hl)]
  congr 1
  exact tsum_congr (fun w => by unfold actualTensionWinding; ring)

private theorem actual_tension_continuous (P : PositiveRingHeat) (l : ℝ) (hl : 0<l) :
    Continuous (fun θ => ringAxialTension P θ l) := by
  simp_rw [actual_longitudinal_tension_image_sum P _ l hl]
  apply Continuous.const_mul
  apply continuous_tsum (fun w => by fun_prop) (tension_winding_abs_summable P l hl)
  intro w θ
  rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

theorem actual_tension_winding_projection (P : PositiveRingHeat) (l : ℝ) (hl : 0<l) (n : ℤ) :
    uniformHolonomyAverage (fun θ => ringAxialTension P θ l*Real.cos ((n:ℝ)*θ))=
      (8*Real.pi)⁻¹*actualTensionWinding P n l := by
  simp_rw [actual_longitudinal_tension_image_sum P _ l hl,mul_assoc]
  rw [uniformHolonomyAverage_scale,uniform_winding_cosine_mode _ n (tension_winding_abs_summable P l hl)]
  have he : actualTensionWinding P (-n) l=actualTensionWinding P n l := by
    unfold actualTensionWinding ringImage ringPressureImage ringImageBody ringRadius
    simp only [Int.cast_neg,neg_mul,neg_sq]
  rw [he]
  ring

theorem actual_uniform_longitudinal_pressure_mean (P : PositiveRingHeat) (l : ℝ) (hl : 0<l) :
    uniformHolonomyAverage (fun θ => -ringAxialTension P θ l)= -infiniteRingDensity P := by
  have he : (fun θ => -ringAxialTension P θ l)=
      (fun θ => -1*ringAxialTension P θ l) := by funext θ; ring
  simp_rw [he,uniformHolonomyAverage_scale,actual_longitudinal_tension_image_sum P _ l hl]
  rw [uniformHolonomyAverage_scale,uniformHolonomy_winding_series _ (tension_winding_abs_summable P l hl)]
  unfold actualTensionWinding infiniteRingDensity ringImage ringPressureImage ringImageBody ringRadius
  simp

theorem actual_loaded_uniform_longitudinal_pressure_variance_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SpectralPort ι)
    (x a b δ l : ℝ) (ha : 0<a) (hb : 0<b) (hδ : 0<δ) (hg : ∀ i,δ≤S.mass i^2)
    (hl : 0<l) :
    let P := loadedAxialHeat S x a b δ ha hb hδ hg
    0<uniformHolonomyAverage (fun θ => (-ringAxialTension P θ l+infiniteRingDensity P)^2) := by
  intro P
  obtain ⟨n,hn,hmode⟩ := actual_loaded_has_strict_tension_winding S x a b δ l ha hb hδ hg hl
  let f := fun θ => ringAxialTension P θ l-infiniteRingDensity P
  let g := fun θ => Real.cos (((n:ℤ):ℝ)*θ)
  have hC : Continuous f := (actual_tension_continuous P l hl).sub continuous_const
  have hG : Continuous g := by unfold g; fun_prop
  have hI : Integrable (fun θ => (f θ)^2) holonomyVolume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le holonomyPeriod_pos.le).mp
      ((hC.pow 2).intervalIntegrable _ _)
  have hAvg : uniformHolonomyAverage (fun θ => f θ*g θ)=
      (8*Real.pi)⁻¹*actualTensionWinding P (n:ℤ) l := by
    have he : (fun θ => f θ*g θ)=
        (fun θ => ringAxialTension P θ l*g θ-infiniteRingDensity P*g θ) := by
      funext θ; unfold f; ring
    rw [he,uniformAverage_sub_continuous (fun θ => ringAxialTension P θ l*g θ)
      (fun θ => infiniteRingDensity P*g θ) ((actual_tension_continuous P l hl).mul hG)
      (continuous_const.mul hG)]
    dsimp only [g]
    have hnZ : (n:ℤ)≠0 := by exact_mod_cast hn.ne'
    rw [actual_tension_winding_projection P l hl,
      uniformHolonomyAverage_scale,uniformHolonomyAverage_cos,ite_eq_right hnZ,mul_zero,sub_zero]
  have hp : uniformHolonomyAverage (fun θ => f θ*g θ)<0 := by
    rw [hAvg]
    exact mul_neg_of_pos_of_neg (by positivity) hmode
  have he : (fun θ => (-ringAxialTension P θ l+infiniteRingDensity P)^2)=
      (fun θ => (f θ)^2) := by funext θ; unfold f; ring
  rw [he]
  change 0<(∫ θ,(f θ)^2 ∂holonomyVolume)/holonomyPeriod
  apply div_pos _ holonomyPeriod_pos
  by_contra hN
  have hZ : (∫ θ,(f θ)^2 ∂holonomyVolume)=0 :=
    le_antisymm (le_of_not_gt hN) (integral_nonneg (fun θ => sq_nonneg (f θ)))
  have hAE := (integral_eq_zero_iff_of_nonneg (fun θ => sq_nonneg (f θ)) hI).mp hZ
  have hProd : (fun θ => f θ*g θ)=ᵐ[holonomyVolume] 0 := by
    filter_upwards [hAE] with θ hθ
    have hh : (f θ)^2=0 := hθ
    have he0 : f θ=0 := by by_contra hn; exact (sq_pos_of_ne_zero hn).ne' hh
    simp [he0]
  change (∫ θ,f θ*g θ ∂holonomyVolume)/holonomyPeriod<0 at hp
  rw [integral_eq_zero_of_ae hProd,zero_div] at hp
  exact (lt_irrefl _ hp)

#print axioms actual_longitudinal_tension_image_sum
#print axioms actual_tension_winding_projection
#print axioms actual_uniform_longitudinal_pressure_mean
#print axioms actual_loaded_uniform_longitudinal_pressure_variance_pos
end
end SAQG.Full.Dynamics
