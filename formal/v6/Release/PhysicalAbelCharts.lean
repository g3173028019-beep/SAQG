import Release.PairAbelCoordinates
import Release.AbelClosedSourceChart
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Compact actual source charts. Strict measured threshold slope and
the true zero rectangular endpoints supply globally Lipschitz extensions
of the Abel profile and the transverse threshold. -/
namespace SAQG.Release.PhysicalAbelCharts
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LoadedBranches SAQG.Full.Dynamics.LoadedBranchChart
open SAQG.Release.AllBandExposure SAQG.Release.MeasuredPairThresholds
open SAQG.Release.AbelTransport SAQG.Release.AllBandKallenAbel
open SAQG.Release.AbelClosedSourceChart Set
open scoped NNReal
noncomputable section
set_option maxHeartbeats 1150000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (S : SpectralPort ι) (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
variable (ij : ι×ι) (x a b : ℝ)

def loadInv (y : ℝ) : ℝ :=
  Function.invFunOn (loadThreshold S hv hd ij x) (Icc 0 (a+b)) y

def closedLoadInv (y : ℝ) : ℝ :=
  loadInv S hv hd ij x a b
    (sourceClamp (loadThreshold S hv hd ij x 0) (loadThreshold S hv hd ij x (a+b)) y)

def transverseEdge (y : ℝ) : ℝ :=
  minusEdge S hv hd ij (x+closedLoadInv S hv hd ij x a b y)

private theorem load_image (hx : 0 ≤ x) (hT : 0 ≤ a+b) :
    loadThreshold S hv hd ij x '' Icc 0 (a+b) =
      Icc (loadThreshold S hv hd ij x 0) (loadThreshold S hv hd ij x (a+b)) :=
  (loadThreshold_cont S hv hd ij x _ hx).image_Icc_of_monotoneOn hT
    (loadThreshold_strict S hv hd ij x _ hx).monotoneOn

private theorem slope_diff (hx : 0 ≤ x) :
    ContDiffOn ℝ 3 (loadSlope S hv hd ij x) (Icc 0 (a+b)) :=
  (plus_slope_contDiffOn S hv hd ij).comp
    (by fun_prop) (fun _ ht => add_nonneg hx ht.1)

private theorem closedLoadInv_mem (hx : 0 ≤ x) (hT : 0 ≤ a+b) (y : ℝ) :
    closedLoadInv S hv hd ij x a b y ∈ Icc 0 (a+b) := by
  let A := loadThreshold S hv hd ij x
  have hA : A 0 ≤ A (a+b) :=
    (loadThreshold_strict S hv hd ij x (a+b) hx).monotoneOn
      ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩ hT
  have h := sourceClamp_mem (A 0) (A (a+b)) hA y
  rw [← load_image S hv hd ij x a b hx hT] at h
  exact Function.invFunOn_mem h

private theorem closedLoadInv_eq (y : ℝ)
    (hy : y ∈ Icc (loadThreshold S hv hd ij x 0) (loadThreshold S hv hd ij x (a+b))) :
    closedLoadInv S hv hd ij x a b y = loadInv S hv hd ij x a b y := by
  unfold closedLoadInv sourceClamp
  rw [max_eq_right hy.1,min_eq_right hy.2]

private theorem loadInv_lip (hx : 0 ≤ x) (hT : 0 < a+b) :
    ∃ K : ℝ≥0, LipschitzOnWith K (loadInv S hv hd ij x a b)
      (Icc (loadThreshold S hv hd ij x 0) (loadThreshold S hv hd ij x (a+b))) := by
  let A := loadThreshold S hv hd ij x
  let D := loadSlope S hv hd ij x
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le)
    (slope_diff S hv hd ij x a b hx).continuousOn
  have hzD : 0 < D z := pair_edge_slope_pos S hv hd ij (add_nonneg hx hz.1)
  rw [← load_image S hv hd ij x a b hx hT.le]
  refine ⟨⟨(D z)⁻¹,(inv_pos.mpr hzD).le⟩,?_⟩
  apply inverse_lipschitz_on_exact_image 0 (a+b) (D z) hzD A _ D
    (loadThreshold_cont S hv hd ij x _ hx)
  · intro t ht
    change HasDerivAt (loadThreshold S hv hd ij x) (loadSlope S hv hd ij x t) t
    exact (pair_edge_hasDerivAt S hv hd ij (show 0 < x+t by linarith [ht.1])).comp t
      ((hasDerivAt_id t).const_add x) |>.congr_deriv (mul_one _)
  · exact fun t ht => hm (Ioo_subset_Icc_self ht)
  · exact fun t ht => (loadThreshold_strict S hv hd ij x _ hx).injOn.leftInvOn_invFunOn ht

theorem transverse_edge_lipschitz (hx : 0 ≤ x) (hT : 0 < a+b) :
    ∃ K : ℝ≥0, LipschitzWith K (transverseEdge S hv hd ij x a b) := by
  let A := loadThreshold S hv hd ij x
  have hA : A 0 ≤ A (a+b) :=
    (loadThreshold_strict S hv hd ij x (a+b) hx).monotoneOn
      ⟨le_rfl,hT.le⟩ ⟨hT.le,le_rfl⟩ hT.le
  obtain ⟨K,hK⟩ := loadInv_lip S hv hd ij x a b hx hT
  have hD : ContDiffOn ℝ 3 (fun t => minusEdge S hv hd ij (x+t)) (Icc 0 (a+b)) :=
    (minus_edge_contDiffOn S hv hd ij).comp (by fun_prop) (fun _ ht => add_nonneg hx ht.1)
  obtain ⟨C,hC⟩ := hD.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  refine ⟨C*K,LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  have h₁ := hC.dist_le_mul _ (closedLoadInv_mem S hv hd ij x a b hx hT.le y) _
    (closedLoadInv_mem S hv hd ij x a b hx hT.le z)
  have h₂ := hK.dist_le_mul _ (sourceClamp_mem (A 0) (A (a+b)) hA y) _
    (sourceClamp_mem (A 0) (A (a+b)) hA z)
  have h₃ := (sourceClamp_lipschitz (A 0) (A (a+b))).dist_le_mul y z
  simp only [NNReal.coe_one,one_mul] at h₃
  exact h₁.trans ((mul_le_mul_of_nonneg_left (h₂.trans
    (mul_le_mul_of_nonneg_left h₃ K.coe_nonneg)) C.coe_nonneg).trans_eq (by push_cast; ring))

/-- Uniform positive separation between the true plus and minus
thresholds along the entire physical compact load interval. -/
theorem separation_floor (hx : 0 ≤ x) (hT : 0 ≤ a+b) :
    ∃ d > 0, ∀ y ∈ Icc (loadThreshold S hv hd ij x 0) (loadThreshold S hv hd ij x (a+b)),
      d ≤ y-transverseEdge S hv hd ij x a b y := by
  let A := loadThreshold S hv hd ij x
  let B := fun t => minusEdge S hv hd ij (x+t)
  have hB : ContinuousOn B (Icc 0 (a+b)) :=
    (minus_edge_contDiffOn S hv hd ij).continuousOn.comp (by fun_prop)
      (fun _ ht => add_nonneg hx ht.1)
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT)
    ((loadThreshold_cont S hv hd ij x _ hx).sub hB)
  refine ⟨A z-B z,pair_edges_separated S hv hd ij (add_nonneg hx hz.1),?_⟩
  intro y hy
  rw [← load_image S hv hd ij x a b hx hT] at hy
  obtain ⟨t,ht,rfl⟩ := hy
  have hy' : A t ∈ Icc (A 0) (A (a+b)) := by
    rw [← load_image S hv hd ij x a b hx hT]
    exact mem_image_of_mem A ht
  have hE := closedLoadInv_eq S hv hd ij x a b (A t) hy'
  have hI : loadInv S hv hd ij x a b (A t) = t :=
    (loadThreshold_strict S hv hd ij x _ hx).injOn.leftInvOn_invFunOn ht
  change A z-B z ≤ A t-minusEdge S hv hd ij (x+closedLoadInv S hv hd ij x a b (A t))
  rw [hE,hI]
  exact hm ht

private theorem locally_bounded_product {f g : ℝ → ℝ} {l r : ℝ} {A B : ℝ≥0}
    (hf : LipschitzOnWith A f (Icc l r)) (hg : LipschitzOnWith B g (Icc l r)) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun s => f s*g s) (Icc l r) := by
  obtain ⟨F,hF⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨G,hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  let F' := max F 0
  let G' := max G 0
  let L := G'*(A:ℝ)+F'*(B:ℝ)
  have hF' : 0 ≤ F' := le_max_right _ _
  have hG' : 0 ≤ G' := le_max_right _ _
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨⟨L,hL⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro s hs t ht
  simp only [Real.dist_eq]
  have h₁ : |f s-f t| ≤ (A:ℝ)*|s-t| := by simpa only [Real.dist_eq] using hf.dist_le_mul s hs t ht
  have h₂ : |g s-g t| ≤ (B:ℝ)*|s-t| := by simpa only [Real.dist_eq] using hg.dist_le_mul s hs t ht
  have h₃ : |f t| ≤ F' := (by simpa only [Real.norm_eq_abs] using hF t ht : |f t| ≤ F).trans (le_max_left _ _)
  have h₄ : |g s| ≤ G' := (by simpa only [Real.norm_eq_abs] using hG s hs : |g s| ≤ G).trans (le_max_left _ _)
  rw [show f s*g s-f t*g t = (f s-f t)*g s+f t*(g s-g t) by ring]
  calc
    _ ≤ |(f s-f t)*g s|+|f t*(g s-g t)| := abs_add_le _ _
    _ ≤ (A:ℝ)*|s-t| * G'+ F'*((B:ℝ)*|s-t|) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul h₁ h₄ (abs_nonneg _) (by positivity))
        (mul_le_mul h₃ h₂ (abs_nonneg _) hF')
    _ = _ := by
      change (A:ℝ)*|s-t| * G'+F'*((B:ℝ)*|s-t|) = L*|s-t|
      unfold L
      ring

def chartAmplitude (t : ℝ) : ℝ :=
  loadNumerator S hv hd ij x a b t / loadSlope S hv hd ij x t

private theorem chartAmplitude_lip (hx : 0 ≤ x) :
    ∃ K : ℝ≥0, LipschitzOnWith K (chartAmplitude S hv hd ij x a b) (Icc 0 (a+b)) := by
  let P (i : ι) := fun t : ℝ => projector S hv hd i (x+t)
  let F := fun t : ℝ => 2*(P ij.1 t*P ij.2 t) / loadSlope S hv hd ij x t
  have hP (i : ι) : ContDiffOn ℝ 3 (P i) (Icc 0 (a+b)) :=
    (projector_contDiffOn S hv hd i).comp (by fun_prop) (fun _ ht => add_nonneg hx ht.1)
  have hF : ContDiffOn ℝ 3 F (Icc 0 (a+b)) :=
    ((contDiffOn_const (c := (2:ℝ))).mul ((hP ij.1).mul (hP ij.2))).div
      (slope_diff S hv hd ij x a b hx)
      (fun _ ht => (pair_edge_slope_pos S hv hd ij (add_nonneg hx ht.1)).ne')
  obtain ⟨K,hK⟩ := hF.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  obtain ⟨L,hL⟩ := locally_bounded_product (exposureProfile_lipschitz a b).lipschitzOnWith hK
  have he : (fun t => exposureProfile a b t*F t) = chartAmplitude S hv hd ij x a b := by
    ext t
    unfold F P chartAmplitude loadNumerator
    ring
  exact ⟨L,he ▸ hL⟩

/-- The exact physical opening amplitude, zero on the unattained side of
each endpoint, is globally Lipschitz and bounded. This holds even when
the rectangular profile has two interior slope discontinuities. -/
theorem opening_lipschitz_bounded (hx : 0 ≤ x) (hT : 0 < a+b) :
    ∃ K : ℝ≥0, ∃ H : ℝ, LipschitzWith K (pairOpening S hv hd ij x a b) ∧
      (∀ y, |pairOpening S hv hd ij x a b y| ≤ H) := by
  let A := loadThreshold S hv hd ij x
  let f := fun y => chartAmplitude S hv hd ij x a b (loadInv S hv hd ij x a b y)
  have hA : A 0 < A (a+b) :=
    loadThreshold_strict S hv hd ij x (a+b) hx ⟨le_rfl,hT.le⟩ ⟨hT.le,le_rfl⟩ hT
  obtain ⟨K,hK⟩ := chartAmplitude_lip S hv hd ij x a b hx
  obtain ⟨L,hL⟩ := loadInv_lip S hv hd ij x a b hx hT
  have hI (y : ℝ) (hy : y ∈ Icc (A 0) (A (a+b))) :
      loadInv S hv hd ij x a b y ∈ Icc 0 (a+b) := by
    rw [← load_image S hv hd ij x a b hx hT.le] at hy
    exact Function.invFunOn_mem hy
  have hf : LipschitzOnWith (K*L) f (Icc (A 0) (A (a+b))) := hK.comp hL hI
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) (a+b)) : loadInv S hv hd ij x a b (A t) = t :=
    (loadThreshold_strict S hv hd ij x _ hx).injOn.leftInvOn_invFunOn ht
  have h₀ : f (A 0) = 0 := by
    change chartAmplitude S hv hd ij x a b (loadInv S hv hd ij x a b (A 0)) = 0
    rw [hi 0 ⟨le_rfl,hT.le⟩]
    simp [chartAmplitude,loadNumerator,exposureProfile_boundary a b 0 (Or.inl le_rfl)]
  have h₁ : f (A (a+b)) = 0 := by
    change chartAmplitude S hv hd ij x a b (loadInv S hv hd ij x a b (A (a+b))) = 0
    rw [hi (a+b) ⟨hT.le,le_rfl⟩]
    simp [chartAmplitude,loadNumerator,exposureProfile_boundary a b (a+b) (Or.inr le_rfl)]
  obtain ⟨hExt,hOn,hOff⟩ := extension_zero_lipschitz _ _ hA.le f _ hf h₀ h₁
  have he : pairOpening S hv hd ij x a b = fun y => f (sourceClamp (A 0) (A (a+b)) y) := by
    ext y
    by_cases hy : y ∈ Ioo (A 0) (A (a+b))
    · rw [hOn y (Ioo_subset_Icc_self hy)]
      exact ite_eq_left hy
    · have hz : pairOpening S hv hd ij x a b y = 0 := ite_eq_right hy
      rw [hz]
      by_cases hy' : y ∈ Icc (A 0) (A (a+b))
      · rw [hOn y hy']
        rcases hy'.1.eq_or_lt with he|he
        · rw [← he,h₀]
        · rcases hy'.2.eq_or_lt with he'|he'
          · rw [he',h₁]
          · exact (hy ⟨he,he'⟩).elim
      · exact (hOff y hy').symm
  obtain ⟨H,hH⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨K*L,H,he ▸ hExt,?_⟩
  intro y
  rw [he]
  simpa only [Real.norm_eq_abs] using hH _ (sourceClamp_mem _ _ hA.le y)

#print axioms transverse_edge_lipschitz
#print axioms separation_floor
#print axioms opening_lipschitz_bounded

end
end SAQG.Release.PhysicalAbelCharts
