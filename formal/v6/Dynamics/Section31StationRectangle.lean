import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

/-! Original §31.5 four-preparation station rectangle localization.
Actual held densities outside the isolated rectangle may be nonzero. -/
namespace SAQG.Full.Dynamics.Section31
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 680000

def stationArea (a b : ℝ) : Set (ℝ×ℝ) := Ioc 0 a ×ˢ Ioc 0 b

def isolatedStationArea (a₀ a₁ b₀ b₁ : ℝ) : Set (ℝ×ℝ) :=
  Ioc a₀ a₁ ×ˢ Ioc b₀ b₁

def stationDifference (f : ℝ→ℝ→ℝ) (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  f a₁ b₁+f a₀ b₀-f a₁ b₀-f a₀ b₁

def stationExposureIntegral (f : ℝ×ℝ→ℝ) (a b : ℝ) : ℝ :=
  ∫ q in stationArea a b,f q ∂(volume.prod volume)

private def intervalMask (a b u : ℝ) : ℝ :=
  if u∈Ioc a b then 1 else 0

private theorem interval_mask_difference (a b u : ℝ) (A : 0≤a) (B : a≤b) :
    intervalMask 0 b u-intervalMask 0 a u=intervalMask a b u := by
  unfold intervalMask
  by_cases H : u∈Ioc a b
  · have Q : u∈Ioc (0:ℝ) b := ⟨A.trans_lt H.1,H.2⟩
    have R : u∉Ioc (0:ℝ) a := fun R=>H.1.not_ge R.2
    simp [H,Q,R]
  · have E : u∈Ioc (0:ℝ) b ↔ u∈Ioc (0:ℝ) a := by
      constructor
      · intro U
        exact ⟨U.1,le_of_not_gt fun V=>H ⟨V,U.2⟩⟩
      · exact fun U=>⟨U.1,U.2.trans B⟩
    by_cases U : u∈Ioc (0:ℝ) a
    · simp [U,E.mpr U,H]
    · simp [U,mt E.mp U,H]

private theorem box_indicator_mask (f : ℝ×ℝ→ℝ) (a b c d : ℝ) (q : ℝ×ℝ) :
    (Ioc a b ×ˢ Ioc c d).indicator f q =
      intervalMask a b q.1*intervalMask c d q.2*f q := by
  by_cases A : q.1∈Ioc a b <;> by_cases B : q.2∈Ioc c d <;>
    simp [intervalMask,Set.mem_prod,A,B]

theorem actual_station_difference_localizes_rectangle (f : ℝ×ℝ→ℝ)
    (a₀ a₁ b₀ b₁ : ℝ) (A₀ : 0≤a₀) (B₀ : 0≤b₀) (A : a₀<a₁) (B : b₀<b₁)
    (I : IntegrableOn f (stationArea a₁ b₁) (volume.prod volume)) :
    stationDifference (stationExposureIntegral f) a₀ a₁ b₀ b₁ =
      ∫ q in isolatedStationArea a₀ a₁ b₀ b₁,f q ∂(volume.prod volume) := by
  let μ : Measure (ℝ×ℝ) := volume.prod volume
  let S := fun a b=> (stationArea a b).indicator f
  let T := (isolatedStationArea a₀ a₁ b₀ b₁).indicator f
  have V (a b : ℝ) : MeasurableSet (stationArea a b) := measurableSet_Ioc.prod measurableSet_Ioc
  have G : MeasurableSet (isolatedStationArea a₀ a₁ b₀ b₁) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have K (a b : ℝ) (U : a≤a₁) (W : b≤b₁) : Integrable (S a b) μ :=
    (integrable_indicator_iff (V a b)).2
      (I.mono_set (Set.prod_mono (Ioc_subset_Ioc_right U) (Ioc_subset_Ioc_right W)))
  have X : (fun q=>S a₁ b₁ q+S a₀ b₀ q-S a₁ b₀ q-S a₀ b₁ q)=T := by
    funext q
    unfold S T stationArea isolatedStationArea
    simp only [box_indicator_mask]
    have U := interval_mask_difference a₀ a₁ q.1 A₀ A.le
    have W := interval_mask_difference b₀ b₁ q.2 B₀ B.le
    rw [←U,←W]
    ring
  have IA := K a₁ b₁ le_rfl le_rfl
  have IB := K a₀ b₀ A.le B.le
  have IC := K a₁ b₀ le_rfl B.le
  have ID := K a₀ b₁ A.le le_rfl
  unfold stationDifference stationExposureIntegral
  have E := integral_indicator G (f:=f) (μ:=μ)
  rw [←integral_indicator (V a₁ b₁),←integral_indicator (V a₀ b₀),
      ←integral_indicator (V a₁ b₀),←integral_indicator (V a₀ b₁),←E]
  change (∫ q,S a₁ b₁ q ∂μ)+(∫ q,S a₀ b₀ q ∂μ)-
    (∫ q,S a₁ b₀ q ∂μ)-(∫ q,S a₀ b₁ q ∂μ) = ∫ q,T q ∂μ
  have EE := integral_sub ((IA.add IB).sub IC) ID
  have FF := integral_sub (IA.add IB) IC
  have GG := integral_add IA IB
  simp only [Pi.add_apply,Pi.sub_apply] at EE
  simp only [Pi.add_apply] at FF
  rw [←X]
  change _ = ∫ q,S a₁ b₁ q+S a₀ b₀ q-S a₁ b₀ q-S a₀ b₁ q ∂μ
  rw [EE,FF,GG]

theorem one_station_work_cancels_from_measured_rectangle
    (f g : ℝ→ℝ) (a₀ a₁ b₀ b₁ : ℝ) :
    stationDifference (fun a b=>f a+g b) a₀ a₁ b₀ b₁=0 := by
  unfold stationDifference
  ring

theorem actual_rectangle_normalized_strict_excess
    (f g : ℝ×ℝ→ℝ) (a₀ a₁ b₀ b₁ : ℝ) (A : a₀<a₁) (B : b₀<b₁)
    (F : IntegrableOn f (isolatedStationArea a₀ a₁ b₀ b₁) (volume.prod volume))
    (G : IntegrableOn g (isolatedStationArea a₀ a₁ b₀ b₁) (volume.prod volume))
    (P : ∀ q∈isolatedStationArea a₀ a₁ b₀ b₁,0<g q ∧ g q<f q) :
    1<(∫ q in isolatedStationArea a₀ a₁ b₀ b₁,f q ∂(volume.prod volume)) /
      (∫ q in isolatedStationArea a₀ a₁ b₀ b₁,g q ∂(volume.prod volume)) := by
  let μ : Measure (ℝ×ℝ) := volume.prod volume
  let S := isolatedStationArea a₀ a₁ b₀ b₁
  have L : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have Q : 0<μ S := by
    unfold μ S isolatedStationArea
    rw [Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioc]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 A)).ne'
      (ENNReal.ofReal_pos.2 (sub_pos.2 B)).ne'
  have pos (h : ℝ×ℝ→ℝ) (I : IntegrableOn h S μ) (P : ∀ q∈S,0<h q) :
      0<∫ q in S,h q ∂μ := by
    have J : 0≤ᵐ[μ.restrict S] h := by
      filter_upwards [ae_restrict_mem (μ:=μ) L] with q T
      exact (P q T).le
    exact (setIntegral_pos_iff_support_of_nonneg_ae J I).2
      (Q.trans_le (measure_mono (fun q T=>⟨(P q T).ne',T⟩)))
  rw [lt_div_iff₀ (pos g G (fun q T=>(P q T).1)),one_mul]
  have T := pos (fun q=>f q-g q) (F.sub G) (fun q T=>sub_pos.2 (P q T).2)
  rw [integral_sub F G] at T
  exact sub_pos.1 T

#print axioms actual_station_difference_localizes_rectangle
#print axioms one_station_work_cancels_from_measured_rectangle
#print axioms actual_rectangle_normalized_strict_excess

end
end SAQG.Full.Dynamics.Section31
