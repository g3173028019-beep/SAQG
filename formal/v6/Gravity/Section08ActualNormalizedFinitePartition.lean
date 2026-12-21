import Gravity.Section08ActualNormalizedLocalData
import Gravity.Section08CompactPrimitiveTube

/-! A bounded-overlap is not needed for the weighted remainder: a
nonnegative finite partition sums to one on actual source samples.
Every member uses its own exact normalized fields and same compact
physical scalar, with the genuine finite cover drawn from the source. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP
open scoped Topology ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 680

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

structure ActualNormalizedFiniteTestPartition (G : PhysicalGeodesicHistory R) (t : ℝ)
    (φ : Coord→ℝ) (m D r τ : ℝ) where
  I : Type
  finiteI : Fintype I
  center : I→Coord
  physical : ∀ i,center i∈tsupport φ
  J : I→Coord≃L[ℝ]Coord
  localField : ∀ i,ActualNormalizedLocalFields G t (center i) (J i) m D r τ
  weight : I→Coord→ℝ
  nonnegative : ∀ i x,0≤weight i x
  partition : letI := finiteI; ∀ x∈tsupport φ,∑ i : I,weight i x=1
  localization : ∀ i,tsupport (fun x=>weight i x*φ x)⊆ball (center i) (r/16)
  w : I→Coord→ℝ
  smooth : ∀ i,ContDiff ℝ ∞ (w i)
  compact : ∀ i,HasCompactSupport (w i)
  targetSupport : ∀ i,tsupport (w i)⊆(localField i).Ξ '' tsupport (fun x=>weight i x*φ x)
  exactWeight : ∀ i,(ball (center i) (r/4)).indicator (w i ∘ (localField i).Ξ)=(fun x=>weight i x*φ x)
  lip : ∀ i,∃ L≥0,∀ x y,|w i x-w i y|≤L*‖x-y‖

theorem original_actual_normalized_finite_test_partition
    (G : PhysicalGeodesicHistory R) (t : ℝ) (φ : Coord→ℝ)
    (smooth : ContDiff ℝ ∞ φ) (support : HasCompactSupport φ)
    (hg : ContDiff ℝ 2 G.g) (hΓ : ContDiff ℝ 2 G.Γ) (m τ : ℝ) (hm : 0<m) (τ0 : 0≤τ)
    (frame : ∀ c∈tsupport φ,∃ J : Coord≃L[ℝ]Coord,
      ‖(J : Coord→L[ℝ]Coord)-ContinuousLinearMap.id ℝ Coord‖≤τ ∧
      ‖(J : Coord→L[ℝ]Coord)‖≤3/2 ∧ ‖(J.symm : Coord→L[ℝ]Coord)‖≤2 ∧
      G.g (t,c)=chartPullbackEdgeMetric (J : Coord→L[ℝ]Coord) flatPairContinuous) :
    ∃ D≥0,∃ r₀>0,∀ r>0,r≤r₀→ Nonempty (ActualNormalizedFiniteTestPartition G t φ m D r τ) := by
  classical
  let K : Set NormalChartParameters := ({t}:Set ℝ)×ˢtsupport φ
  have hK : IsCompact K := isCompact_singleton.prod support
  obtain ⟨D,D0,r',r'0,localFields⟩ := original_actual_normalized_local_field_data G K hK hg hΓ m hm
  obtain ⟨C,Cb⟩ := support.bddAbove_image (show ContinuousOn (fun x : Coord=>‖x‖) (tsupport φ) from continuous_norm.continuousOn)
  obtain ⟨Λ,_,Λ0,_,Λb,_⟩ := GeodesicRescaled.actual_compact_chart_spatial_bounds G.Γ (hΓ.of_le (by norm_num)) |t| C
  let R₀ := min r' (1/(4*(Λ+1)))
  have den : 0<4*(Λ+1) := by positivity
  refine ⟨D,D0,R₀,lt_min r'0 (div_pos one_pos den),?_⟩
  intro r hr small
  let X := tsupport φ
  obtain ⟨I,fi,i,ρ,S,pos,sum⟩ := original_compact_test_smooth_partition
    (fun c : X=>ball c.1 (r/16)) (fun _=>isOpen_ball) X support
    (fun y hy=>mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (by positivity)⟩)
  let fin : Fintype I := fi
  let c := fun k : I=>(i k).1
  have whereC (k : I) : (t,c k)∈K := ⟨mem_singleton _,(i k).2⟩
  have Γsmall (k : I) : ‖G.Γ (t,c k)‖*r≤1/4 := by
    have L := Λb t (c k) le_rfl (Cb (mem_image_of_mem _ (i k).2))
    have Dr := (le_div_iff₀ den).mp (small.trans (min_le_right _ _))
    nlinarith only [mul_le_mul_of_nonneg_right L hr.le,Dr,hr.le]
  choose J near nor inv ident using fun k : I=>frame (c k) (i k).2
  have A (k : I) : Nonempty (ActualNormalizedLocalFields G t (c k) (J k) m D r τ) :=
    localFields (t,c k) (whereC k) (J k) τ τ0 (near k) (nor k) (inv k) (ident k)
      r hr (small.trans (min_le_left _ _)) (Γsmall k)
  let M := fun k : I=>Classical.choice (A k)
  let u := fun k x=>ρ k x*φ x
  have U (k : I) : tsupport (u k)⊆tsupport (ρ k) := by
    apply closure_mono
    exact fun x hx e=>hx (by change ρ k x*φ x=0; rw [e,zero_mul])
  have ul (k : I) : tsupport (u k)⊆ball (c k) (r/16) := (U k).trans (S k).2.2
  have uc (k : I) : HasCompactSupport (u k) := (S k).2.1.of_isClosed_subset isClosed_closure (U k)
  have us (k : I) : ContDiff ℝ ∞ (u k) := (S k).1.mul smooth
  let f := fun k : I=>G.normalizedMasterChart t (c k) (J k)
  let V := fun k : I=>ball (0:Coord) (r/2) ∩ (f k) ⁻¹' ball (c k) (r/4)
  let w := fun k : I=>actualNormalChartTransportTest (V k) (f k) (u k)
  have VV (k : I) := (M k).actual_same_compact_test_in_chart (Γsmall k) (inv k) (u k) (us k) (uc k)
    ((ul k).trans (ball_subset_ball (by linarith only [hr])))
  have wl (k : I) : ∃ L≥0,∀ x y,|w k x-w k y|≤L*‖x-y‖ := by
    obtain ⟨C,Cp⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (VV k).2.2.2.2.1 (VV k).2.2.2.1 (by simp)
    exact ⟨(C:ℝ),C.2,fun x y=>by simpa only [Real.norm_eq_abs] using Cp.norm_sub_le x y⟩
  exact ⟨⟨I,fi,c,fun k=>(i k).2,J,M,ρ,pos,sum,ul,w,fun k=>(VV k).2.2.2.1,
    fun k=>(VV k).2.2.2.2.1,fun k=>(VV k).2.2.2.2.2.1,fun k=>(VV k).2.2.2.2.2.2,wl⟩⟩

#print axioms original_actual_normalized_finite_test_partition
end
end SAQG.Sections.Gravity.ReggeInterpolation
