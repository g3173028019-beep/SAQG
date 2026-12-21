import Gravity.Section08ActualFiniteTestPartition

/-! The original compact localized test transported by the inverse of
its true normal chart. The zero extension is proved smooth because
its complete image support is compact and stays inside the chart. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1500000

def actualNormalChartTransportTest (V : Set Coord) (inv : Coord→Coord) (u : Coord→ℝ) : Coord→ℝ :=
  V.indicator (u ∘ inv)

theorem actual_normal_chart_test_transport
    (U V : Set Coord) (Ψ inv : Coord→Coord)
    (openV : IsOpen V) (map : MapsTo Ψ U V) (_inverseMap : MapsTo inv V U)
    (left : LeftInvOn inv Ψ U) (right : RightInvOn inv Ψ V)
    (coord : ContinuousOn Ψ U) (smoothInv : ContDiffOn ℝ ∞ inv V)
    (u : Coord→ℝ) (smooth : ContDiff ℝ ∞ u) (compact : HasCompactSupport u)
    (inside : tsupport u⊆U) :
    let W := actualNormalChartTransportTest V inv u
    ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W⊆V ∧
      U.indicator (W ∘ Ψ)=u := by
  intro W
  let K := tsupport u
  let C := Ψ '' K
  have hC : IsCompact C := compact.image_of_continuousOn (coord.mono inside)
  have CV : C⊆V := by
    rintro _ ⟨x,hx,rfl⟩
    exact map (inside hx)
  have supp : Function.support W⊆C := by
    intro y hy
    have yV : y∈V := by
      by_contra H
      exact hy (Set.indicator_of_notMem H _)
    have B : inv y∈K := by
      apply subset_tsupport
      intro h
      exact hy (by simp only [W,actualNormalChartTransportTest,Set.indicator_of_mem yV,Function.comp_apply,h])
    exact ⟨inv y,B,right yV⟩
  have ts : tsupport W⊆C := hC.isClosed.closure_subset_iff.mpr supp
  refine ⟨?_,hC.of_isClosed_subset isClosed_closure ts,ts.trans CV,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases yV : y∈V
    · have E0 : ∀ᶠ z in 𝓝 y,z∈V := openV.mem_nhds yV
      have E : W=ᶠ[𝓝 y] (u ∘ inv) :=
        E0.mono (fun z hz=>Set.indicator_of_mem hz _)
      have S : ContDiffAt ℝ ∞ inv y := (smoothInv y yV).contDiffAt (openV.mem_nhds yV)
      exact (smooth.contDiffAt.comp y S).congr_of_eventuallyEq E
    · have H : y∉C := fun h=>yV (CV h)
      have E0 : ∀ᶠ z in 𝓝 y,z∈Cᶜ := hC.isClosed.isOpen_compl.mem_nhds H
      have E : W=ᶠ[𝓝 y] (fun _=>0) :=
        E0.mono (fun z hz=>by
          by_contra e
          exact hz (supp e))
      exact contDiffAt_const.congr_of_eventuallyEq E
  · funext x
    by_cases hx : x∈U
    · rw [Set.indicator_of_mem hx]
      change V.indicator (u ∘ inv) (Ψ x)=u x
      rw [Set.indicator_of_mem (map hx),Function.comp_apply,left hx]
    · rw [Set.indicator_of_notMem hx]
      exact (image_eq_zero_of_notMem_tsupport (fun h=>hx (inside h))).symm

#print axioms actual_normal_chart_test_transport
end
end SAQG.Sections.Gravity.ReggeInterpolation
