import Dynamics.Section31StationRectangle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Two finite station steps with one physical load variable c=x+u+v.
Only continuity at the rectangle endpoints is used, allowing x+a₀+b₀=0. -/
namespace SAQG.Full.Dynamics.Section31
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 950000

theorem original_station_double_primitive
    (x a₀ a₁ b₀ b₁ : ℝ) (A : a₀<a₁) (B : b₀<b₁) (f g h : ℝ→ℝ)
    (F : ContinuousOn f (Icc (x+a₀+b₀) (x+a₁+b₁)))
    (G : ContinuousOn g (Icc (x+a₀+b₀) (x+a₁+b₁)))
    (H : ContinuousOn h (Icc (x+a₀+b₀) (x+a₁+b₁)))
    (D₁ : ∀ c∈Ioo (x+a₀+b₀) (x+a₁+b₁),HasDerivAt f (g c) c)
    (D₂ : ∀ c∈Ioo (x+a₀+b₀) (x+a₁+b₁),HasDerivAt g (h c) c) :
    (∫ q in isolatedStationArea a₀ a₁ b₀ b₁,h (x+q.1+q.2) ∂(volume.prod volume))=
      f (x+a₁+b₁)+f (x+a₀+b₀)-f (x+a₁+b₀)-f (x+a₀+b₁) := by
  let μ : Measure (ℝ×ℝ) := volume.prod volume
  let T := fun q : ℝ×ℝ=>x+q.1+q.2
  have C : Continuous T := by unfold T; fun_prop
  have cMap : MapsTo T (Icc a₀ a₁ ×ˢ Icc b₀ b₁) (Icc (x+a₀+b₀) (x+a₁+b₁)) := by
    intro q Q
    unfold T
    exact ⟨by linarith [Q.1.1,Q.2.1],by linarith [Q.1.2,Q.2.2]⟩
  have C₂ : ContinuousOn (fun q=>h (T q)) (Icc a₀ a₁ ×ˢ Icc b₀ b₁) := H.comp C.continuousOn cMap
  have I : IntegrableOn (fun q=>h (T q)) (Ioc a₀ a₁ ×ˢ Ioc b₀ b₁) μ :=
    (C₂.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have Ip : Integrable (fun q=>h (T q)) ((volume.restrict (Ioc a₀ a₁)).prod (volume.restrict (Ioc b₀ b₁))) := by
    rw [Measure.prod_restrict]
    exact I
  have outerMap (v : ℝ) (V : v∈Icc b₀ b₁) :
      MapsTo (fun u=>x+u+v) (Icc a₀ a₁) (Icc (x+a₀+b₀) (x+a₁+b₁)) := by
    intro u U
    exact cMap (show (u,v)∈Icc a₀ a₁ ×ˢ Icc b₀ b₁ from ⟨U,V⟩)
  have innerMap (u : ℝ) (U : u∈Icc a₀ a₁) :
      MapsTo (fun v=>x+u+v) (Icc b₀ b₁) (Icc (x+a₀+b₀) (x+a₁+b₁)) := by
    intro v V
    exact cMap (show (u,v)∈Icc a₀ a₁ ×ˢ Icc b₀ b₁ from ⟨U,V⟩)
  have inner (u : ℝ) (U : u∈Icc a₀ a₁) :
      (∫ v in b₀..b₁,h (x+u+v))=g (x+u+b₁)-g (x+u+b₀) := by
    have K : Continuous (fun v : ℝ=>x+u+v) := by fun_prop
    have J : ContinuousOn (fun v=>h (x+u+v)) (Icc b₀ b₁) := H.comp K.continuousOn (innerMap u U)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le B.le
      (G.comp K.continuousOn (innerMap u U)) ?_ (J.intervalIntegrable_of_Icc B.le)
    intro v V
    have J₀ : x+u+v∈Ioo (x+a₀+b₀) (x+a₁+b₁) :=
      ⟨by linarith [U.1,V.1],by linarith [U.2,V.2]⟩
    have Q := (D₂ _ J₀).comp v ((hasDerivAt_id v).const_add (x+u))
    simpa only [Function.comp_def,id_eq,mul_one] using Q
  have outer (v : ℝ) (V : v∈Icc b₀ b₁) :
      (∫ u in a₀..a₁,g (x+u+v))=f (x+a₁+v)-f (x+a₀+v) := by
    have K : Continuous (fun u : ℝ=>x+u+v) := by fun_prop
    have J : ContinuousOn (fun u=>g (x+u+v)) (Icc a₀ a₁) := G.comp K.continuousOn (outerMap v V)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le A.le
      (F.comp K.continuousOn (outerMap v V)) ?_ (J.intervalIntegrable_of_Icc A.le)
    intro u U
    have J₀ : x+u+v∈Ioo (x+a₀+b₀) (x+a₁+b₁) :=
      ⟨by linarith [U.1,V.1],by linarith [U.2,V.2]⟩
    have D : HasDerivAt (fun t : ℝ=>x+t+v) 1 u :=
      ((hasDerivAt_id u).const_add x).add_const v
    simpa only [Function.comp_def,mul_one] using ((D₁ _ J₀).comp u D)
  have H₀ : b₀∈Icc b₀ b₁ := ⟨le_rfl,B.le⟩
  have H₁ : b₁∈Icc b₀ b₁ := ⟨B.le,le_rfl⟩
  have I₀ : IntervalIntegrable (fun u=>g (x+u+b₀)) volume a₀ a₁ :=
    (G.comp (show Continuous (fun u : ℝ=>x+u+b₀) by fun_prop).continuousOn
      (outerMap b₀ H₀)).intervalIntegrable_of_Icc A.le
  have I₁ : IntervalIntegrable (fun u=>g (x+u+b₁)) volume a₀ a₁ :=
    (G.comp (show Continuous (fun u : ℝ=>x+u+b₁) by fun_prop).continuousOn
      (outerMap b₁ H₁)).intervalIntegrable_of_Icc A.le
  have Q := integral_prod (fun q=>h (T q)) Ip
  rw [Measure.prod_restrict] at Q
  change (∫ q in isolatedStationArea a₀ a₁ b₀ b₁,h (T q) ∂μ)=_
  unfold isolatedStationArea μ
  rw [Q]
  have R : (∫ u in Ioc a₀ a₁,∫ v in Ioc b₀ b₁,h (T (u,v))) =
      ∫ u in Ioc a₀ a₁,g (x+u+b₁)-g (x+u+b₀) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u U
    change (∫ v in Ioc b₀ b₁,h (x+u+v))=_
    rw [←intervalIntegral.integral_of_le B.le]
    exact inner u (Ioc_subset_Icc_self U)
  rw [R,←intervalIntegral.integral_of_le A.le,intervalIntegral.integral_sub I₁ I₀,
    outer b₁ H₁,outer b₀ H₀]
  ring

#print axioms original_station_double_primitive
end
end SAQG.Full.Dynamics.Section31
