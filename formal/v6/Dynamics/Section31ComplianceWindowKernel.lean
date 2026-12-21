import Dynamics.Section31PhysicalAbelCoordinate
import Dynamics.Section16Reciprocal

/-! The source compliance cut still has a real inverse square root.
A station integration through that edge is uniformly finite, even
when the guide measure has atoms at true integration thresholds. -/
namespace SAQG.Full.Dynamics.Section31
open Section16Reciprocal
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 950000

def clippedVelocity (s y : ℝ) : ℝ := Real.sqrt (max (1-4*y/s) 0)

theorem lowerLipStrength_nonneg (s y : ℝ) : 0≤lowerLipStrength s y := by
  unfold lowerLipStrength
  split
  · positivity
  · rfl

theorem lowerLipStrength_measurable (s : ℝ) : Measurable (lowerLipStrength s) := by
  unfold lowerLipStrength
  apply Measurable.ite
  · exact measurableSet_lt (measurable_id.const_mul 4) measurable_const
  · fun_prop
  · exact measurable_const

private theorem strength_before_edge (s l r : ℝ) (S : 0<s) (L : l≤r) (R : r≤s/4) :
    IntervalIntegrable (lowerLipStrength s) volume l r ∧
    (∫ y in l..r,lowerLipStrength s y)=s/2*(clippedVelocity s l-clippedVelocity s r) := by
  let F := fun y=>-(s/2)*clippedVelocity s y
  have FC : Continuous F := by unfold F clippedVelocity; fun_prop
  have E (y : ℝ) (Y : y≤s/4) : clippedVelocity s y=matterVelocity s y := by
    have Q : 0≤1-4*y/s := sub_nonneg.2 ((div_le_iff₀ S).2 (by linarith))
    rw [clippedVelocity,matterVelocity,max_eq_left Q]
  have J : IntervalIntegrable (lowerLipStrength s) volume l r := by
    rcases L.eq_or_lt with L|L
    · rw [L]
    have G : 4*l<s := by linarith
    have K := matter_velocity_weight_integrable (fun _=>1) s l S G continuousOn_const
    have Y : l≤s/4 := by linarith
    have KI := (intervalIntegrable_iff_integrableOn_Ioc_of_le Y).1 K
    have T : IntegrableOn (fun y=>1/matterVelocity s y) (Ioo l (s/4)) :=
      KI.mono_set Ioo_subset_Ioc_self
    have T' : IntegrableOn (lowerLipStrength s) (Ioo l (s/4)) := by
      refine T.congr_fun ?_ measurableSet_Ioo
      intro y U
      unfold lowerLipStrength matterVelocity
      change 1/Real.sqrt (1-4*y/s) = if 4*y<s then (Real.sqrt (1-4*y/s))⁻¹ else 0
      rw [ite_eq_left (by linarith [U.2]),one_div]
    have U : IntegrableOn (lowerLipStrength s) (Ioc l (s/4)) :=
      T'.congr_set_ae Ioo_ae_eq_Ioc.symm
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le L.le).2
      (U.mono_set (Ioc_subset_Ioc_right R))
  refine ⟨J,?_⟩
  have P (y : ℝ) (Y : y∈Ioo l r) : HasDerivAt F (lowerLipStrength s y) y := by
    have B : 4*y<s := by linarith [Y.2]
    have Q : y<s/4 := by linarith
    have H₀ : ∀ᶠ t : ℝ in 𝓝 y,t<s/4 := Iio_mem_nhds Q
    have H : F =ᶠ[𝓝 y] fun t=>-(s/2)*matterVelocity s t :=
      H₀.mono fun t T=>congrArg (fun a=>-(s/2)*a) (E t T.le)
    have D := ((matterVelocity_hasDerivAt s y S B).const_mul (-(s/2))).congr_of_eventuallyEq H
    have V := matterVelocity_pos s y S B
    have G : (-(s/2))*(-2/(s*matterVelocity s y))=lowerLipStrength s y := by
      rw [lowerLipStrength,ite_eq_left B]
      change _ = (matterVelocity s y)⁻¹
      field_simp [S.ne',V.ne']
    rwa [G] at D
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le L FC.continuousOn P J]
  unfold F
  ring

private theorem strength_after_edge (s l r : ℝ) (L : l≤r) (A : s/4≤l) :
    IntervalIntegrable (lowerLipStrength s) volume l r ∧
    (∫ y in l..r,lowerLipStrength s y)=0 := by
  have Z (y : ℝ) (U : y∈Ioc l r) : lowerLipStrength s y=0 := by
    unfold lowerLipStrength
    exact ite_eq_right (by linarith [U.1])
  have ZI : IntegrableOn (fun _ : ℝ=>(0:ℝ)) (Ioc l r) volume := integrableOn_zero
  have I : IntegrableOn (lowerLipStrength s) (Ioc l r) :=
    ZI.congr_fun (fun y U=>(Z y U).symm) measurableSet_Ioc
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le L).2 I,?_⟩
  rw [intervalIntegral.integral_of_le L,←integral_zero (μ:=volume.restrict (Ioc l r)) (G:=ℝ)]
  exact setIntegral_congr_fun measurableSet_Ioc Z

theorem literal_compliance_edge_primitive (s l r : ℝ) (S : 0<s) (L : l≤r) :
    IntervalIntegrable (lowerLipStrength s) volume l r ∧
    (∫ y in l..r,lowerLipStrength s y)=s/2*(clippedVelocity s l-clippedVelocity s r) := by
  have E (y : ℝ) (Y : s/4≤y) : clippedVelocity s y=0 := by
    have X : 1-4*y/s≤0 := sub_nonpos.2 ((le_div_iff₀ S).2 (by linarith))
    simp [clippedVelocity,max_eq_right X]
  by_cases R : r≤s/4
  · exact strength_before_edge s l r S L R
  by_cases U : s/4≤l
  · have T := strength_after_edge s l r L U
    simpa only [E l U,E r (U.trans L),sub_self,mul_zero] using T
  · obtain ⟨I,J⟩ := strength_before_edge s l (s/4) S (le_of_not_ge U) le_rfl
    obtain ⟨I',J'⟩ := strength_after_edge s (s/4) r (le_of_not_ge R) le_rfl
    refine ⟨I.trans I',?_⟩
    rw [←intervalIntegral.integral_add_adjacent_intervals I I',J,J',add_zero,
      E (s/4) le_rfl,E r (le_of_not_ge R)]

/-- Uniform in the basal mass or the other station's offset. -/
theorem actual_compliance_one_station_bound (s c b : ℝ) (S : 0<s) (B : 0≤b) :
    IntegrableOn (fun u=>lowerLipStrength s (c+u)) (Ioc 0 b) ∧
    (∫ u in Ioc 0 b,lowerLipStrength s (c+u)) ≤ Real.sqrt (s*b) := by
  have H := literal_compliance_edge_primitive s c (c+b) S (by linarith)
  have I : IntervalIntegrable (fun u=>lowerLipStrength s (c+u)) volume 0 b := by
    have I := H.1.comp_add_left c
    rwa [sub_self,add_sub_cancel_left] at I
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le B).1 I,?_⟩
  rw [←intervalIntegral.integral_of_le B,intervalIntegral.integral_comp_add_left,add_zero,H.2]
  let A := max (1-4*c/s) 0
  let D := max (1-4*(c+b)/s) 0
  have UD : 0≤D := le_max_right _ _
  have DA : D≤A := max_le_max
    (sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right B) (by norm_num)) S.le) _) le_rfl
  have AD : A-D≤4*b/s := by
    unfold A D
    apply sub_le_iff_le_add.2
    apply max_le
    · have V : 1-4*(c+b)/s≤max (1-4*(c+b)/s) 0 := le_max_left _ _
      linarith [show 1-4*c/s=(1-4*(c+b)/s)+4*b/s by ring]
    · positivity
  have R : Real.sqrt A-Real.sqrt D≤Real.sqrt (A-D) := by
    apply sub_le_iff_le_add.2
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).1
    nlinarith only [Real.sq_sqrt (sub_nonneg.2 DA),Real.sq_sqrt UD,
      Real.sq_sqrt (UD.trans DA),mul_nonneg (Real.sqrt_nonneg (A-D)) (Real.sqrt_nonneg D)]
  have Q : Real.sqrt (A-D)≤Real.sqrt (4*b/s) := Real.sqrt_le_sqrt AD
  have E : (s/2)*Real.sqrt (4*b/s)=Real.sqrt (s*b) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (mul_nonneg S.le B)]
    field_simp [S.ne']
    ring
  exact (mul_le_mul_of_nonneg_left (R.trans Q) (by positivity)).trans_eq E

#print axioms literal_compliance_edge_primitive
#print axioms actual_compliance_one_station_bound
end
end SAQG.Full.Dynamics.Section31
