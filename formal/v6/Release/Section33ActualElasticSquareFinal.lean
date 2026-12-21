import Release.Section33ActualElasticSquare
import Release.Section33ActualUnsubtractedCubic

/-! Join the two independent actual readouts: the signed cubic dispersion
on the same physical N and its elastic real L² norm. There is no assumed
signed transform, fitted density or independent response measure here. -/
namespace SAQG.Release.Section33
open Set Filter MeasureTheory
open scoped Topology ENNReal
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredAllTimelike
open SAQG.Release.HalfLineOptical SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Release.RecordBandOptics SAQG.Release.ReleasedMeasureUnique
open SAQG.Release.InverseMoments SAQG.Release.ActualInverseMoments
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem original_actual_elastic_square_strict
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S))
    (N : Measure ℝ)
    (hN : RetardedPresentation (mixedExposureShearMeasure S x a b δ hx hd hg) M
      (MixedInverse.physicalInertia (mixedExposureShearMeasure S x a b δ hx hd hg) M) N)
    (hSupp : N.restrict (Ioi (4*lowest S x))=N) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let P := normalizedActualClamped Q
    let F := MixedInverse.physicalInertia Q M
    let g := fun s=>tidalCoupling F s (fixedLip (clampedRepresentative S x a b) M (4*lowest S x) s)
    let I := moment P 0 0
    let J₂ := moment P 1 0
    let G₀ := ∫ y,g y^2 ∂N
    0 < 9*F*I^6/(J₂-I^2) ∧ 9*F*I^6/(J₂-I^2) ≤ G₀ ∧ 0<G₀ := by
  intro Q P F g I J₂ G₀
  have H := (original_actual_unsubtracted_signed_cubic S M x a b δ hM hx ha hb hd hg hv hDist N hN hSupp).2.1
    0 le_rfl
  obtain ⟨P₀,B⟩ := original_actual_elastic_zero_bound_from_signed_readback S M x a b δ
    hM hx ha hb hd hg hv hDist N hN hSupp H
  exact ⟨P₀,B,P₀.trans_le B⟩

private theorem measured_tidal_real_measurable
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : SpectralPort ι)
    (F M x a b : ℝ) :
    Measurable (fun s=>tidalCoupling F s (fixedLip (clampedRepresentative S x a b) M (4*lowest S x) s)) := by
  let K := fixedLip (clampedRepresentative S x a b) M (4*lowest S x)
  have hK : Measurable K := fixedLip_measurable _
    (actualClampedDensity_measurable S x a b).ennreal_toReal M (4*lowest S x)
  have hS : Measurable (fun s : ℝ=>-(s:ℂ)) := Complex.continuous_ofReal.measurable.neg
  have hH : Measurable (fun s=>hLip F s (K s)) := hK.div (measurable_const.mul hS)
  have hU : Measurable (fun s=>uLip F s (K s)) := (measurable_const.sub hH).div hS
  have hHsq := Complex.continuous_normSq.measurable.comp hH
  have hUre := Complex.continuous_re.measurable.comp hU
  have hUim := Complex.continuous_im.measurable.comp hU
  exact (measurable_const.mul hHsq).mul ((measurable_const.mul (hUre.pow_const 2)).sub (hUim.pow_const 2))

theorem original_actual_elastic_bound_every_spacelike
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S))
    (N : Measure ℝ)
    (hN : RetardedPresentation (mixedExposureShearMeasure S x a b δ hx hd hg) M
      (MixedInverse.physicalInertia (mixedExposureShearMeasure S x a b δ hx hd hg) M) N)
    (hSupp : N.restrict (Ioi (4*lowest S x))=N) (z : ℝ) (Z : 0≤z) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia Q M
    let g := fun s=>tidalCoupling F s (fixedLip (clampedRepresentative S x a b) M (4*lowest S x) s)
    let G₀ := ∫ y,g y^2 ∂N
    let L := signedResolvent N g z
    let D := ∫ y,(y+z)⁻¹^2 ∂N
    0<D ∧ |L|^2/D ≤ G₀ := by
  intro Q F g G₀ L D
  let w : ℝ→ℝ := fun y=>(y+z)⁻¹
  have Gp : 0<G₀ := (original_actual_elastic_square_strict S M x a b δ
    hM hx ha hb hd hg hv hDist N hN hSupp).2.2
  have Npos : 0<N univ := by
    by_contra! T
    have HH : N=0 := Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.1 T)
    simp [G₀,HH] at Gp
  have lo : 0<4*lowest S x := by
    have I : 0<lowest S x := by rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
    positivity
  have Yp : ∀ᵐ y ∂N,0<y := by
    rw [← hSupp]
    filter_upwards [ae_restrict_mem (μ:=N) (s:=Ioi (4*lowest S x)) measurableSet_Ioi] with y Y
    exact lo.trans Y
  have W0 : (fun y : ℝ=>y⁻¹^2)=kernel 1 0 := by
    funext y
    simp [kernel,pow_two]
  have IM := (inverse_moments_of_every_actual_retarded_presentation S M x a b δ hM hx ha hb hd hg N hN).2.2.1
  have WI : Integrable (fun y=>w y^2) N := by
    have G : Measurable (fun y=>w y^2) := by unfold w; fun_prop
    apply IM.mono' G.aestronglyMeasurable
    filter_upwards [Yp] with y Y
    rw [← W0,Real.norm_of_nonneg (sq_nonneg (w y))]
    have RY : 0<y+z := by linarith
    exact pow_le_pow_left₀ (inv_nonneg.mpr RY.le) ((inv_le_inv₀ RY Y).2 (by linarith)) 2
  have Wpos : Function.support (fun y=>w y^2)=ᵐ[N] univ := by
    filter_upwards [Yp] with y Y
    have YZ : 0<y+z := by linarith
    simp [w,YZ.ne']
  have Dpos : 0<D := (integral_pos_iff_support_of_nonneg (fun _=>sq_nonneg _) WI).2
    (by rw [measure_congr Wpos]; exact Npos)
  have GI := (original_actual_released_cubic_moments_finite S M x a b δ hM hx ha hb hd hg hv hDist N hN hSupp).2
  have C := original_released_L2_cauchy_explicit N g w (measured_tidal_real_measurable S F M x a b)
    (by unfold w; fun_prop) GI WI
  have eq : (∫ y,g y*w y ∂N)=L := by simp [w,L,signedResolvent,div_eq_mul_inv]
  rw [eq] at C
  refine ⟨Dpos,(div_le_iff₀ Dpos).2 ?_⟩
  rw [sq_abs]
  exact C

theorem original_zero_variance_cannot_realize_nonzero_cubic_drive
    (N : Measure ℝ) (g : ℝ→ℝ) (G : Measurable g)
    (GI : Integrable (fun y=>g y^2) N) (WI : Integrable (kernel 1 0) N)
    (V : moment N 1 0=0) (I : ℝ) (Ip : 0<I) :
    signedResolvent N g 0 ≠ -3*I^3 := by
  intro E
  let w : ℝ→ℝ := fun y=>y⁻¹
  have W0 : (fun y=>w y^2)=kernel 1 0 := by
    funext y
    simp [w,kernel,pow_two]
  have C := original_released_L2_cauchy_explicit N g w G measurable_id.inv GI
    (show Integrable (fun y=>w y^2) N by rwa [W0])
  have eq : (∫ y,g y*w y ∂N)=signedResolvent N g 0 := by simp [w,signedResolvent,div_eq_mul_inv]
  rw [eq,E,W0] at C
  change _ ≤ (∫ y,g y^2 ∂N)*moment N 1 0 at C
  rw [V,mul_zero] at C
  exact (not_lt_of_ge C) (sq_pos_of_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 Ip.ne')))

theorem original_single_clamped_mass_cubic_obstruction
    (m F : ℝ) (M : 0<m) (N : Measure ℝ) (g : ℝ→ℝ) (G : Measurable g)
    (GI : Integrable (fun y=>g y^2) N) (WI : Integrable (kernel 1 0) N)
    (V : moment N 1 0 =
      (moment (Measure.dirac m) 1 0-(moment (Measure.dirac m) 0 0)^2)/F) :
    signedResolvent N g 0 ≠ -3*(cubicEuclideanU (Measure.dirac m) 0)^3 := by
  have J : moment (Measure.dirac m) 1 0=(m⁻¹)^2 := by
    simp [moment,kernel,pow_two,integral_dirac]
  have I : moment (Measure.dirac m) 0 0=m⁻¹ := by simp [moment,kernel,integral_dirac]
  have U : cubicEuclideanU (Measure.dirac m) 0=m⁻¹ := by
    simp [cubicEuclideanU,signedResolvent,integral_dirac]
  rw [J,I,sub_self,zero_div] at V
  rw [U]
  exact original_zero_variance_cannot_realize_nonzero_cubic_drive N g G GI WI V _ (inv_pos.mpr M)

#print axioms original_actual_elastic_square_strict
#print axioms original_actual_elastic_bound_every_spacelike
#print axioms original_zero_variance_cannot_realize_nonzero_cubic_drive
#print axioms original_single_clamped_mass_cubic_obstruction
end
end SAQG.Release.Section33
