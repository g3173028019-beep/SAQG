import Release.ReleasedGapRealTrace
import Release.MeasuredClampedImFloor
import Release.ReleasedBelowFirstThreshold

/-! Exact support of the measured positive released measure.
A hypothetical open gap gives a real inverse trace strictly increased
by the separate massless pole; that contradicts the actual clamped
absorption wherever the inverse trace is nonzero. -/
namespace SAQG.Release.ActualReleasedSupport
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredClampedImFloor
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ReleasedGapRealTrace
open SAQG.Release.ReleasedBelowFirstThreshold
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1150000

private theorem pick_nonzero_real_trace (Q : PositiveShearMeasure) (M F : ℝ)
    (hF : 0<F) (N : Measure ℝ) (hN : RetardedPresentation Q M F N)
    (l r : ℝ) (hl : 0≤l) (hlr : l<r) (hNull : N (Ioo l r)=0) :
    ∃ s ∈ Ioo l r, realReleasedGapTrace N F s ≠ 0 := by
  let s := (2*l+r)/3
  let t := (l+2*r)/3
  have hs : s ∈ Ioo l r := ⟨by unfold s; linarith,by unfold s; linarith⟩
  have ht : t ∈ Ioo l r := ⟨by unfold t; linarith,by unfold t; linarith⟩
  have hst : s<t := by unfold s t; linarith
  have hI := real_released_gap_strictMono Q M F hF N hN l r hl hNull hs ht hst
  by_cases hS : realReleasedGapTrace N F s=0
  · exact ⟨t,ht,ne_of_gt (hS ▸ hI)⟩
  · exact ⟨s,hs,hS⟩

private theorem clamped_im_tends_zero_on_nonzero_released_gap (Q : PositiveShearMeasure)
    (M F : ℝ) (hF : 0<F) (N : Measure ℝ) (hN : RetardedPresentation Q M F N)
    (l r s : ℝ) (hs : s∈Ioo l r) (hs0 : 0<s)
    (hNull : N (Ioo l r)=0) (hZ : realReleasedGapTrace N F s≠0) :
    Tendsto (fun ε : ℝ => -(clampedComplex Q M (Boundary.denominator s ε 0)).im)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let D := realReleasedGapTrace N F s
  have hLip := actual_real_released_gap_lip Q M F hF N hN l r s hs hs0 hNull
  have hZn : (D:ℂ)≠0 := by exact_mod_cast hZ
  have hInv : Tendsto (fun ε : ℝ => clampedComplex Q M (Boundary.denominator s ε 0))
      (𝓝[>] (0:ℝ)) (𝓝 (↑(D⁻¹):ℂ)) := by
    simpa only [inv_inv,← Complex.ofReal_inv] using hLip.inv₀ hZn
  have hIm := (Complex.continuous_im.continuousAt.tendsto.comp hInv).neg
  simpa only [Function.comp_apply,Complex.ofReal_im,neg_zero] using hIm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A nonempty open interval strictly above the real measured onset
cannot be a gap of the same measured released measure. This is weaker
than an everywhere positive released RN density, and does not assert it. -/
theorem actual_released_mass_open_above (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ l r : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ j, δ≤S.mass j^2) (hv : ∀ j, 0<S.w j) (hDist : Function.Injective (baseGap S))
    (hl : 4*lowest S x<l) (hlr : l<r) (N : Measure ℝ) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    RetardedPresentation Q M (MixedInverse.physicalInertia Q M) N →
      0<N (Ioo l r) := by
  intro Q hN
  by_contra hPos
  have hNull : N (Ioo l r)=0 := le_antisymm (le_of_not_gt hPos) zero_le
  have hF : 0<MixedInverse.physicalInertia Q M :=
    (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hd hg).1
  have hLow : 0<lowest S x := by rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
  have hl0 : 0<l := (by positivity : 0<4*lowest S x).trans hl
  obtain ⟨s,hs,hsZ⟩ := pick_nonzero_real_trace Q M (MixedInverse.physicalInertia Q M) hF N hN l r hl0.le hlr hNull
  have hsEdge : 4*lowest S x<s := hl.trans hs.1
  have hs0 : 0<s := hl0.trans hs.1
  have hK0 := clamped_im_tends_zero_on_nonzero_released_gap Q M (MixedInverse.physicalInertia Q M)
    hF N hN l r s hs hs0 hNull hsZ
  obtain ⟨c,hc,ε₀,hε₀,hFloor⟩ :=
    actual_clamped_im_floor_at_probe S B M x a b δ s hM hx ha hb hd hg hv hDist hsEdge
  have hEv₀ : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 ε₀ := Ioo_mem_nhdsGT hε₀
  have hEv : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      c≤-(clampedComplex Q M (Boundary.denominator s ε 0)).im :=
    hEv₀.mono fun ε he => hFloor ε he.1 he.2
  have hn : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact hc.not_ge (ge_of_tendsto hK0 hEv)

/-- The exact topological support of every actual positive released
presentation is the closed half-line from its first true loaded
threshold, even if a chosen RN density vanishes at individual energies. -/
theorem actual_released_support_eq (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ j, δ≤S.mass j^2) (hv : ∀ j, 0<S.w j) (hDist : Function.Injective (baseGap S))
    (N : Measure ℝ) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    RetardedPresentation Q M (MixedInverse.physicalInertia Q M) N →
      N.support = Ici (4*lowest S x) := by
  intro Q hN
  apply Subset.antisymm
  · exact Measure.support_subset_of_isClosed isClosed_Ici
      (actual_released_support_true_threshold S M x a b δ hM hx ha hb hd hg N hN)
  · intro s hs
    apply (Measure.mem_support_iff_forall s).2
    intro V hV
    obtain ⟨e,he,hBall⟩ := Metric.mem_nhds_iff.mp hV
    let l := s+e/4
    let r := s+e/2
    have hl : 4*lowest S x<l := lt_of_le_of_lt hs (by unfold l; linarith)
    have hlr : l<r := by unfold l r; linarith
    have hSB : Ioo l r ⊆ Metric.ball s e := by
      intro y hy
      have hLow' : s<y := lt_trans (show s<l by unfold l; linarith) hy.1
      have hHigh' : y<s+e/2 := hy.2
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hLow')]
      linarith
    have hSub : Ioo l r⊆V := hSB.trans hBall
    exact (actual_released_mass_open_above S B M x a b δ l r hM hx ha hb hd hg hv hDist hl hlr N hN).trans_le
      (measure_mono hSub)

#print axioms actual_released_mass_open_above
#print axioms actual_released_support_eq

end
end SAQG.Release.ActualReleasedSupport
