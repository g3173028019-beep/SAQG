import Dynamics.RingUniformHolonomyFourier
import Dynamics.RingSeamImages

/-! Original §23, lines 6921–6932. The actual proper-time ground work
and actual fixed-holonomy length stress are averaged over the
specified normalized preparation. The independent mobile angle
does not automatically have this law. -/
namespace SAQG.Full.Dynamics
open Set MeasureTheory Filter SAQG.Quantum
noncomputable section
set_option maxHeartbeats 1550000

theorem uniformHolonomy_winding_series (A : ℤ→ℝ)
    (hA : Summable (fun w => ‖A w‖)) :
    uniformHolonomyAverage (fun θ => ∑' w : ℤ,Real.cos ((w:ℝ)*θ)*A w)=A 0 := by
  have he : (fun θ => ∑' w : ℤ,Real.cos ((w:ℝ)*θ)*A w)=
      (fun θ => ∑' w : ℤ,A w*Real.cos ((w:ℝ)*θ)) := by
    funext θ; apply tsum_congr; intro w; ring
  rw [he,uniformHolonomyAverage_tsum _ _ (fun w => by fun_prop) hA]
  · simp_rw [uniformHolonomyAverage_scale,uniformHolonomyAverage_cos,mul_ite,mul_one,mul_zero]
    exact tsum_ite_eq _ _
  · intro w θ
    rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

theorem uniformHolonomy_winding_first_cosine (A : ℤ→ℝ)
    (hA : Summable (fun w => ‖A w‖)) :
    uniformHolonomyAverage
      (fun θ => (∑' w : ℤ,Real.cos ((w:ℝ)*θ)*A w)*Real.cos θ)= (A 1+A (-1))/2 := by
  classical
  have he : (fun θ => (∑' w : ℤ,Real.cos ((w:ℝ)*θ)*A w)*Real.cos θ)=
      (fun θ => ∑' w : ℤ,A w*(Real.cos ((w:ℝ)*θ)*Real.cos θ)) := by
    funext θ
    rw [←tsum_mul_right]
    apply tsum_congr
    intro w
    ring
  rw [he,uniformHolonomyAverage_tsum _ _ (fun w => by fun_prop) hA]
  · simp_rw [uniformHolonomyAverage_scale,uniformHolonomyAverage_cos_first_product]
    have hterm (w : ℤ) :
        A w * (((if w=1 then (1:ℝ) else 0)+(if w=(-1:ℤ) then 1 else 0))/2)=
        ((if w=1 then A w else 0)+(if w=(-1:ℤ) then A w else 0))/2 := by
      by_cases h₁ : w=1
      · simp [h₁,div_eq_mul_inv]
      · by_cases h₂ : w=(-1:ℤ) <;> simp [h₁,h₂,div_eq_mul_inv]
    have hs₁ : Summable (fun w : ℤ => if w=1 then A w else 0) :=
      summable_of_ne_finset_zero (s:={(1:ℤ)}) (fun w hw => by
        have hn : w≠1 := by simpa using hw
        simp [hn])
    have hs₂ : Summable (fun w : ℤ => if w=(-1:ℤ) then A w else 0) :=
      summable_of_ne_finset_zero (s:={(-1:ℤ)}) (fun w hw => by
        have hn : w≠(-1:ℤ) := by simpa using hw
        simp [hn])
    simp_rw [hterm,div_eq_mul_inv,tsum_mul_right]
    rw [hs₁.tsum_add hs₂,tsum_ite_eq,tsum_ite_eq]
  · intro w θ
    rw [norm_mul,norm_mul,Real.norm_eq_abs (Real.cos ((w:ℝ)*θ)),Real.norm_eq_abs (Real.cos θ)]
    have hc : abs (Real.cos ((w:ℝ)*θ)) * abs (Real.cos θ) ≤ 1 :=
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _)
    exact mul_le_of_le_one_right (norm_nonneg _) hc

private theorem ringImage_abs_summable (P : PositiveRingHeat) (l : ℝ) (hl : 0<l) :
    Summable (fun w : ℤ => ‖ringImage P w l‖) := by
  have H := (windingEnvelope_summable P l hl).mul_left (2*P.amplitude/P.gap)
  exact H.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => ringImage_norm_le P w l l hl (by linarith))

private theorem ringPressureImage_abs_summable (P : PositiveRingHeat) (l : ℝ) (hl : 0<l) :
    Summable (fun w : ℤ => ‖ringPressureImage P w l‖) := by
  have H := (windingEnvelope_summable P l hl).mul_left
    (l*((8/l)*(2*P.amplitude/P.gap)))
  apply H.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro w
  rw [ringPressureImage_eq_rate P w l hl,norm_mul,Real.norm_eq_abs,abs_neg,abs_of_pos hl,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ringRate_norm_le P w l l hl (by linarith)) hl.le

theorem original_uniform_holonomy_ground_density (P : PositiveRingHeat) (l : ℝ) (hl : 0<l) :
    uniformHolonomyAverage (fun θ => ringImageEnergy P θ l)=infiniteRingDensity P := by
  simp_rw [ringImageEnergy]
  rw [uniformHolonomyAverage_scale,uniformHolonomy_winding_series _ (ringImage_abs_summable P l hl)]
  unfold infiniteRingDensity ringImage ringImageBody ringRadius
  simp

theorem original_uniform_holonomy_actual_null_stress (P : PositiveRingHeat) (l : ℝ) (hl : 0<l) :
    uniformHolonomyAverage (fun θ => ringAxialNullStress P θ l)=0 := by
  simp_rw [ringAxialNullStress_image_sum P _ l hl]
  rw [uniformHolonomyAverage_scale,
      uniformHolonomy_winding_series _ (ringPressureImage_abs_summable P l hl)]
  simp [ringPressureImage,ringRadius]

private theorem ringImage_first_even (P : PositiveRingHeat) (l : ℝ) :
    ringImage P (-1) l=ringImage P 1 l := by
  unfold ringImage ringImageBody ringRadius
  simp

def physicalHolonomyGroundWork (P : PositiveRingHeat) (l θ : ℝ) : ℝ :=
  l*ringImageEnergy P θ l

theorem original_holonomy_ground_first_cosine (P : PositiveRingHeat) (l : ℝ) (hl : 0<l) :
    uniformHolonomyAverage (fun θ => physicalHolonomyGroundWork P l θ*Real.cos θ)=
      l*(8*Real.pi)⁻¹*ringImage P 1 l := by
  simp_rw [physicalHolonomyGroundWork,ringImageEnergy,mul_assoc]
  rw [uniformHolonomyAverage_scale,uniformHolonomyAverage_scale,
    uniformHolonomy_winding_first_cosine _ (ringImage_abs_summable P l hl),ringImage_first_even]
  ring

theorem original_holonomy_ground_first_cosine_pos (P : PositiveRingHeat) (l : ℝ) (hl : 0<l) :
    0<uniformHolonomyAverage (fun θ => physicalHolonomyGroundWork P l θ*Real.cos θ) := by
  rw [original_holonomy_ground_first_cosine P l hl]
  exact mul_pos (mul_pos hl (by positivity)) (ringImage_pos P 1 l hl)

theorem original_loaded_uniform_holonomy_ground
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SpectralPort ι)
    (x a b δ l : ℝ) (ha : 0<a) (hb : 0<b) (hδ : 0<δ) (hg : ∀ i,δ≤S.mass i^2)
    (hl : 0<l) :
    let P := loadedAxialHeat S x a b δ ha hb hδ hg
    uniformHolonomyAverage (fun θ => ringImageEnergy P θ l)=infiniteRingDensity P ∧
    uniformHolonomyAverage (fun θ => ringAxialNullStress P θ l)=0 ∧
    0<uniformHolonomyAverage (fun θ => physicalHolonomyGroundWork P l θ*Real.cos θ) :=
  ⟨original_uniform_holonomy_ground_density _ l hl,original_uniform_holonomy_actual_null_stress _ l hl,
    original_holonomy_ground_first_cosine_pos _ l hl⟩

def ordinaryHolonomyRotor (P : PositiveRingHeat) (l κ : ℝ) (ψ : ℝ→ℝ) (θ : ℝ) : ℝ :=
  -κ*deriv (deriv ψ) θ+physicalHolonomyGroundWork P l θ*ψ θ

theorem original_mobile_holonomy_nonconstant_ground (P : PositiveRingHeat) (l κ energy c : ℝ)
    (hl : 0<l) (_hκ : 0<κ) (hc : c≠0) :
    ¬∀ θ,ordinaryHolonomyRotor P l κ (fun _ => c) θ=energy*c := by
  intro H
  have hD : deriv (fun _ : ℝ => c)=(fun _ : ℝ => (0:ℝ)) := by funext θ; simp
  have hV : (fun θ => physicalHolonomyGroundWork P l θ)=(fun _ => energy) := by
    funext θ
    have h := H θ
    unfold ordinaryHolonomyRotor at h
    rw [hD] at h
    simp only [deriv_const,mul_zero,zero_add] at h
    exact mul_right_cancel₀ hc h
  have hF : (fun θ => physicalHolonomyGroundWork P l θ*Real.cos θ)=(fun θ => energy*Real.cos θ) := by
    funext θ
    rw [congrFun hV θ]
  have hPos := original_holonomy_ground_first_cosine_pos P l hl
  have hOne : uniformHolonomyAverage Real.cos=0 := by
    simpa only [Int.cast_one,one_mul,one_ne_zero,ite_false] using uniformHolonomyAverage_cos 1
  rw [hF,uniformHolonomyAverage_scale,hOne,mul_zero] at hPos
  exact (lt_irrefl _ hPos)

theorem flux_sector_preparation_strict_variance (p q₁ q₂ : ℝ)
    (hp : 0<p) (hp₁ : p<1) (hq : q₁≠q₂) :
    let μ := p*q₁+(1-p)*q₂
    0<p*(q₁-μ)^2+(1-p)*(q₂-μ)^2 := by
  intro μ
  have h : p*(q₁-μ)^2+(1-p)*(q₂-μ)^2=p*(1-p)*(q₁-q₂)^2 := by
    unfold μ
    ring
  rw [h]
  exact mul_pos (mul_pos hp (sub_pos.mpr hp₁)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hq))

#print axioms uniformHolonomy_winding_series
#print axioms uniformHolonomy_winding_first_cosine
#print axioms original_uniform_holonomy_ground_density
#print axioms original_uniform_holonomy_actual_null_stress
#print axioms original_holonomy_ground_first_cosine
#print axioms original_holonomy_ground_first_cosine_pos
#print axioms original_loaded_uniform_holonomy_ground
#print axioms original_mobile_holonomy_nonconstant_ground
#print axioms flux_sector_preparation_strict_variance
end
end SAQG.Full.Dynamics
