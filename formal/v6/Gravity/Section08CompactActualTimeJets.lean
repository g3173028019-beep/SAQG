import Gravity.GeodesicScaleJetCommute
import Gravity.ReggeAdaptiveVariation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Uniform time jets with compact *common parameters*, rather than
independent constants for the individual mesh stars. Useful for the
two-variable geodesic rescaling and the strict Gram/area branches. -/
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.ReggeInterpolation
open GeodesicScaleTaylor GeodesicRescaled RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def commonTimeJet (f : P×ℝ→ℝ) (j : ℕ) (q : P×ℝ) : ℝ :=
  iteratedDeriv j (fun t=>f (q.1,t)) q.2

theorem commonTimeJet_direction (f : P×ℝ→ℝ) (j : ℕ)
    (h : ContDiff ℝ j f) (q : P×ℝ) :
    commonTimeJet f j q=iteratedFDeriv ℝ j f q (fun _=>(0,1)) := by
  let a : P×ℝ := (q.1,0)
  let L : ℝ →L[ℝ] P×ℝ := ContinuousLinearMap.inr ℝ P ℝ
  let F : P×ℝ→ℝ := fun y=>f (a+y)
  have hF : ContDiff ℝ j F := h.comp (contDiff_const.add contDiff_id)
  have E : (fun t=>f (q.1,t))=F ∘ L := by funext t; simp [F,a,L]
  rw [commonTimeJet,E,iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right hF _ le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ j (fun z=>f (a+z)) (L q.2) (fun _=>L 1)=_
  rw [iteratedFDeriv_comp_add_left]
  simp [L,a]

theorem commonTimeJet_contDiff (f : P×ℝ→ℝ) (j : ℕ) (m : ℕ∞ω)
    (h : ContDiff ℝ (m+j) f) : ContDiff ℝ m (commonTimeJet f j) := by
  have hj : (j:ℕ∞ω)≤m+j := le_add_of_nonneg_left zero_le
  rw [funext (commonTimeJet_direction f j (h.of_le hj))]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j=>P×ℝ) ℝ
    (fun _=>(0,1))).contDiff.comp (h.iteratedFDeriv_right' (i:=j))

theorem uniform_compact_real_time_jets (f : P×ℝ→ℝ) (K : Set P) (hK : IsCompact K)
    (T : ℝ) (h : ContDiff ℝ 3 f) :
    ∃ C≥0,∀ p∈K,∀ t∈Icc (-T) T,∀ j≤(3:ℕ),
      |iteratedDeriv j (fun s=>f (p,s)) t|≤C := by
  let L := K ×ˢ Icc (-T) T
  have hh : IsCompact L := hK.prod isCompact_Icc
  have hB (j : ℕ) (hj : j≤3) : ∃ C≥0, ∀ p∈K,∀ t∈Icc (-T) T,
      |iteratedDeriv j (fun s=>f (p,s)) t|≤C := by
    have H : Continuous (commonTimeJet f j) := (commonTimeJet_contDiff f j 0
      (by simpa only [zero_add] using h.of_le (by exact_mod_cast hj))).continuous
    obtain ⟨C,Hc⟩ := hh.bddAbove_image H.norm.continuousOn
    exact ⟨max 0 C,le_max_left _ _,fun p hp t ht=>
      (Hc (mem_image_of_mem (fun z=>‖commonTimeJet f j z‖) (show (p,t)∈L from ⟨hp,ht⟩))).trans
        (le_max_right _ _)⟩
  choose c hc hjet using hB
  let C (j : Fin 4) := c j (Nat.le_of_lt_succ j.isLt)
  refine ⟨∑ j : Fin 4,C j,Finset.sum_nonneg (fun j _=>hc j _),?_⟩
  intro p hp t ht j hj
  let i : Fin 4 := ⟨j,Nat.lt_succ_of_le hj⟩
  have HC : C i≤∑ k : Fin 4,C k :=
    Finset.single_le_sum (f:=C) (fun k _=>hc k _) (Finset.mem_univ i)
  exact (hjet j hj p hp t ht).trans HC

/-- On one common compact control set, bound the true mixed Taylor
remainder in scale uniformly through three time derivatives. The
coefficient comes from the derivative of the same surface of data. -/
theorem common_compact_affine_scale_time_jets (f : ℝ × (P×ℝ)→ℝ)
    (C5 : ContDiff ℝ 5 f) (K : Set P) (hK : IsCompact K)
    (A T : ℝ) (hA : 0≤A) (j : ℕ) (hj : j≤3) :
    ∃ B≥0,∀ p∈K,∀ a∈Icc (-A) A,∀ t∈Icc (-T) T,
      |iteratedDeriv j (fun u=>f (a,(p,u))) t-
        iteratedDeriv j (fun u=>f (0,(p,u))) t-
        a*iteratedDeriv j (fun u=>deriv (fun s=>f (s,(p,u))) 0) t|≤B*a^2/2 := by
  let f' : (ℝ×P)×ℝ→ℝ := fun z=>f (z.1.1,(z.1.2,z.2))
  have f5 : ContDiff ℝ 5 f' := C5.comp
    ((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  let J := commonTimeJet f' j
  have j2 : ContDiff ℝ 2 J := commonTimeJet_contDiff f' j 2
    (f5.of_le (by
      have E : 2+j≤5 := by omega
      exact_mod_cast E))
  let F : (P×ℝ)×ℝ→ℝ := fun z=>J ((z.2,z.1.1),z.1.2)
  have f2 : ContDiff ℝ 2 F := j2.comp
    ((contDiff_snd.prodMk (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst))
  have H : Continuous (commonTimeJet F 2) := (commonTimeJet_contDiff F 2 0 (by simpa using f2)).continuous
  let M := (K ×ˢ Icc (-T) T) ×ˢ Icc (-A) A
  have hM : IsCompact M := (hK.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨B,hB⟩ := hM.bddAbove_image H.norm.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro p hp a ha t ht
  have scaleBound : |F ((p,t),a)-F ((p,t),0)-a*deriv (fun s=>F ((p,t),s)) 0|≤max B 0*a^2/2 := by
    apply scale_taylor_two _ _ _ (le_max_right _ _) (f2.comp (contDiff_const.prodMk contDiff_id))
    intro s hs
    have hzero : (0:ℝ)∈Icc (-A) A := ⟨neg_nonpos.mpr hA,hA⟩
    have sa : s∈Icc (-A) A := uIcc_subset_Icc hzero ha hs
    exact (hB (mem_image_of_mem (fun z=>‖commonTimeJet F 2 z‖)
      (show ((p,t),s)∈M from ⟨⟨hp,ht⟩,sa⟩))).trans (le_max_left _ _)
  let fp : ℝ×ℝ→ℝ := fun z=>f (z.1,(p,z.2))
  have fp5 : ContDiff ℝ 5 fp := C5.comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hp' : (j:ℕ∞ω)+1≤5 := by
    have L : j+1≤5 := by omega
    exact_mod_cast L
  have hd : ContDiff ℝ 1 (variationJet fp j) :=
    variationJet_contDiff fp j 1 (by simpa only [add_comm] using fp5.of_le hp')
  have E : (fun s=>F ((p,t),s))=(fun s=>variationJet fp j (s,t)) := rfl
  have First := deriv_slice_left (variationJet fp j) (hd.differentiable (by decide)) 0 t
  rw [scale_direction_comm_variationJet fp j (fp5.of_le hp')] at First
  have D : (fun u=>deriv (fun s=>fp (s,u)) 0)=(fun u=>directional (1,0) fp (0,u)) :=
    funext (deriv_slice_left fp (fp5.differentiable (by decide)) 0)
  rw [E,First] at scaleBound
  change |iteratedDeriv j (fun u=>fp (a,u)) t-iteratedDeriv j (fun u=>fp (0,u)) t-
     a*iteratedDeriv j (fun u=>deriv (fun s=>fp (s,u)) 0) t|≤_
  rw [D]
  exact scaleBound

theorem common_compact_strict_extension
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f : V→ℝ) (U K : Set V) (openU : IsOpen U) (compactK : IsCompact K)
    (sub : K⊆U) (n : ℕ∞) (smooth : ContDiffOn ℝ n f U) :
    ∃ U' : Set V, IsOpen U' ∧ K⊆U' ∧ ∃ g : V→ℝ, ContDiff ℝ n g ∧ EqOn g f U' := by
  obtain ⟨δ,hδ,δU⟩ := compactK.exists_cthickening_subset_open openU sub
  have ht : cthickening (δ/2) K ⊆ thickening δ K :=
    cthickening_subset_thickening' hδ (half_lt_self hδ) _
  obtain ⟨χ,sχ,_range,hχ,hOne⟩ := exists_contDiff_support_eq_eq_one_iff (n:=n)
    isOpen_thickening (isClosed_cthickening : IsClosed (cthickening (δ/2) K)) ht
  let F := fun x=>χ x*f x
  have cl : closure (Function.support χ)⊆U := by
    rw [hχ]
    exact (closure_thickening_subset_cthickening δ K).trans δU
  have fS : ContDiff ℝ n F := by
    apply contDiff_iff_contDiffAt.2
    intro x
    by_cases hx : x∈U
    · exact sχ.contDiffAt.mul (smooth.contDiffAt (openU.mem_nhds hx))
    · have N : x∈(closure (Function.support χ))ᶜ := fun h=>hx (cl h)
      have E : F=ᶠ[𝓝 x] (fun _=>0) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds N] with y hy
        have hy' : y ∉ Function.support χ := fun z=>hy (subset_closure z)
        simp [F,Function.notMem_support.mp hy']
      exact contDiffAt_const.congr_of_eventuallyEq E
  refine ⟨thickening (δ/2) K,isOpen_thickening,self_subset_thickening (half_pos hδ) _, F,fS,?_⟩
  intro x hx
  have hx' := thickening_subset_cthickening (δ/2) K hx
  simp [F,(hOne x).mp hx']

#print axioms commonTimeJet_direction
#print axioms uniform_compact_real_time_jets
#print axioms common_compact_affine_scale_time_jets
#print axioms common_compact_strict_extension
end
end SAQG.Sections.Gravity.ReggeInterpolation
