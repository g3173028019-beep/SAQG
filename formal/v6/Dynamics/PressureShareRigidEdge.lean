import Dynamics.PressureShareMeasuredLine
import Release.FirstBandExposure
import Release.Threshold

/-! The literal single rigid held gap with both nonzero loads. At the
opening the physical cut samples only the lower load triangle; the
first-window 3/2 power is not postulated as a replacement density. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open MeasureTheory Filter Set PressureLineMoments
open SAQG.Release.FirstBandExposure SAQG.Release.Threshold
open scoped ENNReal Topology
set_option maxHeartbeats 1250000

def rigidOneLevelPhaseCut (y a b M s : ℝ) :=
  M/(8*Real.pi)*(∫ q,if 4*(y+(q.1+q.2))<s then (speed (y+(q.1+q.2)) s)⁻¹ else 0
    ∂exposureMeasure a b)

theorem original_rigid_phase_first_triangle (y a b M h : ℝ)
    (hy : 0<y) (hh : 0<h) (ha : h/4≤a) (hb : h/4≤b) :
    rigidOneLevelPhaseCut y a b M (4*y+h) = firstWindowCut (fun _ => 1) (4*y) M h := by
  let s := 4*y+h
  let d := h/4
  let F := fun t : ℝ => if t∈Ioo (0:ℝ) d then Real.sqrt s/Real.sqrt (h-4*t) else 0
  let G := fun t : ℝ => ENNReal.ofReal (F t)
  have hs : 0<s := by dsimp [s]; positivity
  have hF : Measurable F := by
    change Measurable ((Ioo (0:ℝ) d).piecewise (fun t => Real.sqrt s/Real.sqrt (h-4*t)) (fun _ => 0))
    exact Measurable.piecewise measurableSet_Ioo (by fun_prop) measurable_const
  have hFn (t : ℝ) : 0≤F t := by
    unfold F
    split <;> positivity
  have hG0 : ∀ t ∉ Ioc (0:ℝ) d,G t=0 := by
    intro t ht
    have hN : t∉Ioo (0:ℝ) d := fun hT => ht ⟨hT.1,hT.2.le⟩
    unfold G F
    rw [if_neg hN,ENNReal.ofReal_zero]
  have H := exposure_sum_first_cut a b d ha hb G hF.ennreal_ofReal hG0
  have he : (∫ q,F (q.1+q.2) ∂exposureMeasure a b) =
      ∫ t in Ioc (0:ℝ) d,t*F t := by
    have hLM : Measurable (fun q : ℝ×ℝ => F (q.1+q.2)) :=
      hF.comp (by fun_prop)
    have hLAN : ∀ᵐ q ∂exposureMeasure a b,0≤F (q.1+q.2) :=
      Filter.Eventually.of_forall (fun q => hFn (q.1+q.2))
    have hRAN : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) d),0≤t*F t := by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=d))] with t ht
      exact mul_nonneg ht.1.le (hFn t)
    rw [integral_eq_lintegral_of_nonneg_ae hLAN hLM.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hRAN (measurable_id.mul hF).aestronglyMeasurable]
    apply congrArg ENNReal.toReal
    change (∫⁻ q,G (q.1+q.2) ∂exposureMeasure a b)=_
    rw [H]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=d))] with t ht
    exact (ENNReal.ofReal_mul ht.1.le).symm
  have hEq :
      (fun q : ℝ×ℝ => if 4*(y+(q.1+q.2))<s then (speed (y+(q.1+q.2)) s)⁻¹ else 0)
      =ᵐ[exposureMeasure a b] fun q => F (q.1+q.2) := by
    filter_upwards [exposure_support_inner a b] with q hq
    let t := q.1+q.2
    have ht₀ : 0<t := add_pos hq.1.1 hq.2.1
    have hI : 4*(y+t)<s ↔ t∈Ioo (0:ℝ) d := by
      change _ ↔ 0<t ∧ t<d
      dsimp [s,d]
      constructor
      · intro ht
        exact ⟨ht₀,by linarith⟩
      · rintro ⟨_,ht⟩
        linarith
    change (if 4*(y+t)<s then (speed (y+t) s)⁻¹ else 0)=F t
    unfold F
    by_cases ht : t∈Ioo (0:ℝ) d
    · have ht' : 4*(y+t)<s := hI.mpr ht
      simp only [if_pos ht,if_pos ht']
      have hh' : 0≤h-4*t := by linarith [ht.2]
      have hf' : 1-4*(y+t)/s=(h-4*t)/s := by
        field_simp [hs.ne']
        unfold s
        ring
      rw [speed,hf',Real.sqrt_div hh',inv_div]
    · have ht' : ¬4*(y+t)<s := mt hI.mp ht
      simp only [if_neg ht,if_neg ht']
  unfold rigidOneLevelPhaseCut firstWindowCut
  change M/(8*Real.pi)*(∫ q,ite _ _ _ ∂exposureMeasure a b) =
    M*Real.sqrt s/(8*Real.pi)*(∫ t in Ioo (0:ℝ) d,t*(1:ℝ)/Real.sqrt (h-4*t))
  rw [integral_congr_ae hEq,he,integral_Ioc_eq_integral_Ioo]
  have EI : (∫ t in Ioo (0:ℝ) d,t*F t) =
      Real.sqrt s*(∫ t in Ioo (0:ℝ) d,t*(1:ℝ)/Real.sqrt (h-4*t)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp only [F,if_pos ht,mul_one]
    ring
  rw [EI]
  ring

theorem original_single_rigid_loaded_phase_opens_three_halves (y a b M : ℝ)
    (hy : 0<y) (ha : 0<a) (hb : 0<b) :
    Tendsto (fun h => rigidOneLevelPhaseCut y a b M (4*y+h)/(h*Real.sqrt h))
      (𝓝[>] 0) (𝓝 (M*Real.sqrt (4*y)/(96*Real.pi))) := by
  have H := loaded_cut_edge_limit (fun _ => (1:ℝ)) (4*y) M measurable_const tendsto_const_nhds
  apply H.congr'
  have ha' : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),t ∈ Iio (4*a) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<4*a by positivity))
  have hb' : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),t ∈ Iio (4*b) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<4*b by positivity))
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),ha',hb'] with t ht ha₀ hb₀
  rw [original_rigid_phase_first_triangle y a b M t hy ht (by linarith only [mem_Iio.mp ha₀]) (by linarith only [mem_Iio.mp hb₀])]

#print axioms original_rigid_phase_first_triangle
#print axioms original_single_rigid_loaded_phase_opens_three_halves
end SAQG.Full.Dynamics.PressureShare
