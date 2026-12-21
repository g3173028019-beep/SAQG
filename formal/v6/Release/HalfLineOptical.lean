import Release.MeasuredFullOptical

/-! One representative and one radius rule for the entire actual optical cut.
The lower lip uniquely identifies the finite-band expressions on overlaps,
and an increasing exhaustion passes their measure equality to the half-line. -/
namespace SAQG.Release.HalfLineOptical
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredAllTimelike SAQG.Release.MeasuredTimelike
open SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Release.ReleasedOpenBand SAQG.Release.ReleasedMeasureUnique
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1350000

def fixedLip (p : ℝ → ℝ) (M lo s : ℝ) : ℂ :=
  pairLipValue p M s ((s-lo)/2)

/-- The optical density as a function of the full complex clamped lower lip. -/
def opticalOfLip (K : ℂ) : ℝ :=
  (-2*K.im)/(2*Real.pi*Complex.normSq K)

def halfDensity (p : ℝ → ℝ) (M lo s : ℝ) : ℝ :=
  if lo < s then opticalOfLip (fixedLip p M lo s) else 0

theorem fixedLip_measurable (p : ℝ → ℝ) (hp : Measurable p) (M lo : ℝ) :
    Measurable (fixedLip p M lo) := by
  let w := weightedSpectralDensity p
  have hw : Measurable w := measurable_id.mul hp
  let r := fun s : ℝ => (s-lo)/2
  have hr : Measurable r := by unfold r; fun_prop
  have hc : Measurable (fun x : ℝ×ℝ =>
      PrincipalValue.constantCore x.1 (r x.1) (w x.1) x.2) := by
    unfold PrincipalValue.constantCore PrincipalValue.window
    simp_rw [Set.indicator,Set.mem_ofPred_eq]
    exact (hw.comp measurable_fst).ite (measurableSet_lt (by fun_prop)
      (hr.comp measurable_fst)) measurable_const
  have hv : Measurable (fun s : ℝ => PrincipalValue.principalValue w s (r s)) := by
    unfold PrincipalValue.principalValue
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (((hw.comp measurable_snd).sub hc).div (measurable_snd.sub measurable_fst)).stronglyMeasurable
  have hC := Complex.continuous_ofReal.measurable
  have hi : Measurable (fun s : ℝ => (↑(Real.pi*w s):ℂ)*Complex.I) :=
    (hC.comp (measurable_const.mul hw)).mul measurable_const
  exact ((hC.comp measurable_id).neg.mul measurable_const).mul ((hC.comp hv).add hi)

theorem halfDensity_measurable (p : ℝ → ℝ) (hp : Measurable p) (M lo : ℝ) :
    Measurable (halfDensity p M lo) := by
  have hK := fixedLip_measurable p hp M lo
  have h : Measurable (fun s => opticalOfLip (fixedLip p M lo s)) := by
    unfold opticalOfLip
    exact (measurable_const.mul (Complex.continuous_im.measurable.comp hK)).div
      (measurable_const.mul (Complex.continuous_normSq.measurable.comp hK))
  exact h.ite measurableSet_Ioi measurable_const

theorem bandDensity_opticalOfLip (p : ℝ → ℝ) (M lo hi s : ℝ) :
    bandDensity p M lo hi s = opticalOfLip (bandLip p M lo hi s) := by
  unfold bandDensity opticalOfLip bandLip
  rw [pairLip_normalization]

theorem halfDensity_physical_numerator (p : ℝ → ℝ) (M lo s : ℝ) (hs : lo < s) :
    halfDensity p M lo s = clampedPairAbsorption p M s/
      (2*Real.pi*Complex.normSq (fixedLip p M lo s)) := by
  rw [halfDensity,ite_eq_left hs,opticalOfLip,fixedLip,pairLip_normalization]

private theorem same_response (Q : PositiveShearMeasure) (M : ℝ) (z : ℂ) :
    clampedComplex Q M z = pairResponseComplex Q M z := by
  unfold clampedComplex pairResponseComplex
  rw [integral_const_mul]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem s₀_pos (S : SpectralPort ι) (x : ℝ) (hx : 0 ≤ x) : 0 < 4*lowest S x := by
  rw [lowest_eq S x hx]
  positivity [(loadedPort S x hx).positive (firstIndex S x hx)]

omit [Nonempty ι] in
/-- Any positive local radius staying in positive probe energies gives the
same true fixed-energy complex limit. The estimates come from the actual
all-energy finite-port density, not from arbitrary radius-independent data. -/
theorem actual_lip_at_radius (S : SpectralPort ι) (M x a b δ s r : ℝ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i)
    (hd : Function.Injective (baseGap S)) (hr : 0 < r) (h₀ : 0 < s-r) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let p := clampedRepresentative S x a b
    Tendsto (fun ε : ℝ => clampedComplex Q M
      (Boundary.denominator s ε 0)) (𝓝[>] (0:ℝ)) (𝓝 (pairLipValue p M s r)) := by
  intro Q p
  have H := MeasuredFullOptical.actual_measured_weighted_regular S x a b hx ha hb hv hd
  obtain ⟨L,hL⟩ := (H (s-r) (s+r) h₀).2
  have hLoc (y : ℝ) (hy : |y-s| < r) :
      |weightedSpectralDensity p y-weightedSpectralDensity p s| ≤ (L:ℝ)*|y-s| := by
    obtain ⟨hy₁,hy₂⟩ := abs_lt.mp hy
    have hy' : y ∈ Icc (s-r) (s+r) := ⟨by linarith,by linarith⟩
    have hs' : s ∈ Icc (s-r) (s+r) := ⟨by linarith,by linarith⟩
    simpa only [Real.dist_eq] using hL.dist_le_mul y hy' s hs'
  have hpM : Measurable p := (actualClampedDensity_measurable S x a b).ennreal_toReal
  have hp := actual_mixed_density_representative S x a b δ hx hδ hg
  exact (mixedPair_full_lowerLip S M x a b δ s r L hx hδ hg p hpM hp hr L.coe_nonneg hLoc).congr'
    (.of_forall fun ε => (same_response Q M (Boundary.denominator s ε 0)).symm)

theorem actual_fixed_lip (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i)
    (hd : Function.Injective (baseGap S)) (hs : 4*lowest S x < s) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let p := clampedRepresentative S x a b
    let K := fixedLip p M (4*lowest S x) s
    Tendsto (fun ε : ℝ => clampedComplex Q M
      (Boundary.denominator s ε 0)) (𝓝[>] (0:ℝ)) (𝓝 K) ∧ K ≠ 0 := by
  intro Q p K
  have H := MeasuredFullOptical.actual_full_lower_lip S M x a b δ s hM hx ha hb hδ hg hv hd hs
  exact ⟨H.1.congr' (.of_forall fun ε => (same_response Q M (Boundary.denominator s ε 0)).symm),H.2⟩

private theorem actual_band_eq_halfDensity (S : SpectralPort ι) (M x a b δ hi s : ℝ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (hs : s ∈ Ioo (4*lowest S x) hi) :
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    bandDensity p M lo hi s = halfDensity p M lo s := by
  intro p lo
  let r := bandRadius lo hi s
  have hr' : 0 < (s-lo)/2 := half_pos (sub_pos.mpr hs.1)
  have h₀' : 0 < s-(s-lo)/2 := by linarith [s₀_pos S x hx,hs.1]
  have hr : 0 < r := half_pos (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2))
  have h₀ : 0 < s-r := by
    have H := min_le_left (s-lo) (hi-s)
    unfold r bandRadius
    linarith
  have hNB : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hE : bandLip p M lo hi s = fixedLip p M lo s :=
    tendsto_nhds_unique
      (actual_lip_at_radius S M x a b δ s r hx ha hb hδ hg hv hd hr h₀)
      (actual_lip_at_radius S M x a b δ s ((s-lo)/2) hx ha hb hδ hg hv hd hr' h₀')
  rw [bandDensity_opticalOfLip,hE,halfDensity,ite_eq_left hs.1]

theorem actual_halfDensity_pos (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (hs : 4*lowest S x < s) :
    0 < halfDensity (clampedRepresentative S x a b) M (4*lowest S x) s := by
  let hi := s+1
  have hI : s ∈ Ioo (4*lowest S x) hi := ⟨hs,by unfold hi; linarith⟩
  rw [← actual_band_eq_halfDensity S M x a b δ hi s hx ha hb hδ hg hv hd hI]
  exact MeasuredFullOptical.actual_optical_rep_pos S M x a b hi s hM hx ha hb hv hd hI

/-- A single equality on the entire actual open cut, with a single
measurable chosen density; every finite tested interval is literally
a restriction of this formula. -/
theorem actual_released_halfLine (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (N : Measure ℝ)
    (hN : RetardedPresentation (mixedExposureShearMeasure S x a b δ hx hδ hg) M
      (MixedInverse.physicalInertia (mixedExposureShearMeasure S x a b δ hx hδ hg) M) N) :
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    N.restrict (Ioi lo) = (volume.restrict (Ioi lo)).withDensity
      (fun s => ENNReal.ofReal (halfDensity p M lo s)) := by
  intro p lo
  let T (k : ℕ) := Ioo lo (lo+(k:ℝ)+1)
  let n := fun s => ENNReal.ofReal (halfDensity p M lo s)
  let V := (volume : Measure ℝ).withDensity n
  have hE (k : ℕ) : N.restrict (T k) = V.restrict (T k) := by
    let topK := lo+(k:ℝ)+1
    have hk : lo < topK := by unfold topK; linarith [Nat.cast_nonneg (α := ℝ) k]
    have H := (MeasuredFullOptical.actual_released_optical_on_band S M x a b δ topK hM hx ha hb
      hδ hg hv hd hk N hN).2
    change N.restrict (T k) = _ at H
    unfold V
    rw [H,restrict_withDensity measurableSet_Ioo]
    apply withDensity_congr_ae
    exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
      congrArg ENNReal.ofReal (actual_band_eq_halfDensity S M x a b δ topK s hx ha hb hδ hg hv hd hs)
  have hU : (⋃ k, T k) = Ioi lo := by
    ext s
    constructor
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact hk.1
    · intro hs
      obtain ⟨k,hk⟩ := exists_nat_gt (s-lo)
      exact mem_iUnion.mpr ⟨k,⟨hs,by linarith⟩⟩
  have hD : Directed (· ⊆ ·) T := by
    intro i j
    refine ⟨max i j,?_ ,?_⟩
    · apply Ioo_subset_Ioo le_rfl
      have h := Nat.cast_le (α := ℝ).mpr (le_max_left i j)
      linarith
    · apply Ioo_subset_Ioo le_rfl
      have h := Nat.cast_le (α := ℝ).mpr (le_max_right i j)
      linarith
  change N.restrict (Ioi lo) = (volume.restrict (Ioi lo)).withDensity n
  rw [← restrict_withDensity measurableSet_Ioi,← hU]
  ext A hA
  rw [Measure.restrict_iUnion_apply_eq_iSup hD hA,Measure.restrict_iUnion_apply_eq_iSup hD hA]
  change (⨆ i, (N.restrict (T i)) A) = ⨆ i, (V.restrict (T i)) A
  simp_rw [hE]

#print axioms fixedLip_measurable
#print axioms halfDensity_measurable
#print axioms actual_lip_at_radius
#print axioms actual_fixed_lip
#print axioms actual_halfDensity_pos
#print axioms actual_released_halfLine
end
end SAQG.Release.HalfLineOptical
