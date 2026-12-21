import CK.InputNormalize
/-! Exact absence of an explicit normal coordinate in the coupled
autonomous CK encoding, carried through actual analytic Taylor
extraction and the common positive scaling. -/
namespace SAQG.Sections.Gravity.MaterialCK
open Filter Set Finset MvPowerSeries
open scoped Topology NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ignoreCoordinate (t : ι) : (ι→ℝ)→L[ℝ](ι→ℝ) :=
  ContinuousLinearMap.pi (fun i=>if i=t then 0 else ContinuousLinearMap.proj i)

theorem ignore_coordinate_basis (t : ι) : ignoreCoordinate t (ckBasis t)=0 := by
  funext i
  change (if i=t then (0:(ι→ℝ)→L[ℝ]ℝ) else ContinuousLinearMap.proj i) (ckBasis t)=0
  by_cases E : i=t <;> simp [E,ckBasis,Pi.single_apply]

private theorem count_nonzero_word {n : ℕ} (w : Fin n→ι) (t : ι)
    (H : ckWordCount w t≠0) : ∃ j,w j=t := by
  by_contra! N;apply H
  unfold ckWordCount
  rw [Finsupp.coe_finsetSum,Finset.sum_apply]
  refine Finset.sum_eq_zero (fun i _=>?_ )
  exact Finsupp.single_eq_of_ne (Ne.symm (N i))

theorem ignoring_coordinate_nonzero_indices (p : FormalMultilinearSeries ℝ (ι→ℝ) ℝ) (t : ι)
    (d : ι→₀ℕ) (D : d t≠0) :
    coeff d (coordinateExtract (p.compContinuousLinearMap (ignoreCoordinate t)))=0 := by
  change (∑ w : Fin (coordinateDegree d)→ι with ckWordCount w=d,
    (p.compContinuousLinearMap (ignoreCoordinate t)) (coordinateDegree d) (fun j=>ckBasis (w j)))=0
  apply Finset.sum_eq_zero;intro w W
  have H := (Finset.mem_filter.mp W).2
  obtain ⟨j,J⟩:=count_nonzero_word w t (by rwa [H])
  change p (coordinateDegree d) (fun i=>ignoreCoordinate t (ckBasis (w i)))=0
  apply ContinuousMultilinearMap.map_coord_zero (i:=j)
  rw [J,ignore_coordinate_basis]

theorem extract_actual_autonomous_analytic (t : ι) (f : (ι→ℝ)→ℝ) (F : AnalyticAt ℝ f 0) :
    ∃ p : MvPowerSeries ι ℝ,∃ C r : ℝ,0<C ∧ 0<r ∧
      ((f ∘ ignoreCoordinate t) =ᶠ[𝓝 0] (actualCoordinateMultilinearSeries p).sum) ∧
      (∀ d : ι→₀ℕ, |coeff d p|≤C/r^(coordinateDegree d)) ∧
      (∀ d : ι→₀ℕ,d t≠0→coeff d p=0) := by
  obtain ⟨w,W⟩:=F
  have T : HasFPowerSeriesAt f w (ignoreCoordinate t 0) := by simp [W]
  let v:=w.compContinuousLinearMap (ignoreCoordinate t)
  have V : HasFPowerSeriesAt (f ∘ ignoreCoordinate t) v 0:=T.compContinuousLinearMap
  obtain ⟨r,r₀,rR⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp V.radius_pos
  have R : 0<r:=ENNReal.coe_pos.mp r₀
  obtain ⟨C,C₀,H⟩:=coordinate_extract_geometric v r R rR
  refine ⟨coordinateExtract v,C,(r:ℝ)/(max (Fintype.card ι:ℝ) 1),C₀,div_pos R
    (zero_lt_one.trans_le (le_max_right _ _)),?_,?_,ignoring_coordinate_nonzero_indices w t⟩
  · filter_upwards [V.eventually_hasSum] with z S
    unfold FormalMultilinearSeries.sum
    simp_rw [coordinate_extract_true_homogeneous]
    simpa only [zero_add] using S.tsum_eq.symm
  · intro d
    let b : DegreeFibre ι (coordinateDegree d):=⟨d,rfl⟩
    let g : DegreeFibre ι (coordinateDegree d)→ℝ := fun q=>|coeff q.1 (coordinateExtract v)|
    have Q : g b≤∑ x, g x := Finset.single_le_sum (f:=g) (fun x _=>abs_nonneg _) (Finset.mem_univ b)
    exact Q.trans (H (coordinateDegree d))

theorem normalize_actual_autonomous_family {I : Type*} [Fintype I] [Nonempty I]
    (t : ι) (f : I→(ι→ℝ)→ℝ) (A : ∀ i, AnalyticAt ℝ (f i) 0) :
    ∃ P : I→MvPowerSeries ι ℝ, ∃ C s : ℝ,0<C ∧ 0<s ∧
      ∀ i, ((fun x=>f i (ignoreCoordinate t (s•x))) =ᶠ[𝓝 0] (actualCoordinateMultilinearSeries (P i)).sum) ∧
        (∀ d : ι→₀ℕ, |coeff d (P i)|≤C) ∧ (∀ d : ι→₀ℕ,d t≠0→coeff d (P i)=0) := by
  classical
  choose p C R C₀ R₀ H B Z using fun i=>extract_actual_autonomous_analytic t (f i) (A i)
  let s:=(Finset.univ : Finset I).inf' Finset.univ_nonempty R
  let c:=1+∑ i,C i
  have S : 0<s := (Finset.lt_inf'_iff _).mpr (fun i _=>R₀ i)
  have c₀ : 0<c := by
    have NN : 0≤∑ i,C i:=Finset.sum_nonneg (fun i _=>(C₀ i).le)
    dsimp [c];linarith
  refine ⟨fun i=>MvPowerSeries.rescale (fun _=>s) (p i),c,s,c₀,S,?_⟩
  intro i
  have T : Tendsto (fun x : ι→ℝ=>s•x) (𝓝 0) (𝓝 0) := by
    have E : Continuous (fun x : ι→ℝ=>s•x) := continuous_const_smul s
    simpa only [smul_zero] using (E.continuousAt (x:=0)).tendsto
  have W : ∀ᶠ x in 𝓝 (0:ι→ℝ),f i (ignoreCoordinate t (s•x))=(actualCoordinateMultilinearSeries (p i)).sum (s•x) :=
    T.eventually (show ∀ᶠ x in 𝓝 (0:ι→ℝ),f i (ignoreCoordinate t x)=(actualCoordinateMultilinearSeries (p i)).sum x from H i)
  refine ⟨W.mono (fun x J=>J.trans (evaluation_commutes_uniform_rescale (p i) s x).symm),?_,?_⟩
  · intro d
    have L : C i≤c := by
      have B₀ : C i≤∑ i,C i :=
        Finset.single_le_sum (f:=C) (fun j _=>(C₀ j).le) (Finset.mem_univ i)
      dsimp [c];linarith
    exact (scaled_coefficient_bound (p i) S (inf'_le R (Finset.mem_univ i)) (C₀ i).le (B i) d).trans L
  · intro d D
    rw [uniform_rescale_coeff,Z i d D,mul_zero]
#print axioms ignoring_coordinate_nonzero_indices
#print axioms extract_actual_autonomous_analytic
#print axioms normalize_actual_autonomous_family
end
end SAQG.Sections.Gravity.MaterialCK
