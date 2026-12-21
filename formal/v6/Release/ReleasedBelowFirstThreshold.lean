import Release.ClampedSubthreshold
import Release.FirstBandOpeningBound
import Release.ReleasedPoissonDomination

/-! Genuine positive released spectrum starts at the actual loaded
threshold, not merely the coarse bare lower bound in the construction.
The massless pole is kept separate in the retarded identity. -/
namespace SAQG.Release.ReleasedBelowFirstThreshold
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredTimelike SAQG.Release.ReleasedAnalyticIdentity
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ReleasedIntervalInversion
open SAQG.Release.ReleasedPoissonDomination SAQG.Release.FirstBandOpeningBound
open SAQG.Release.ClampedSubthreshold
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

private theorem imaginary_shifted_inverse (s ε y : ℝ) :
    (((y:ℂ)+Boundary.denominator s ε 0)⁻¹).im=Boundary.poisson s ε y := by
  have h : (y:ℂ)+Boundary.denominator s ε 0=Boundary.denominator s ε y := by
    unfold Boundary.denominator
    push_cast
    ring
  rw [h]
  simp [Boundary.denominator,Boundary.poisson,Complex.inv_im,Complex.normSq_apply,
    Complex.mul_im,Complex.mul_re,pow_two]

private theorem presentation_poisson_integrable (Q : PositiveShearMeasure) (M F : ℝ)
    (N : Measure ℝ) (h : RetardedPresentation Q M F N) (s ε : ℝ) (he : 0<ε) :
    Integrable (fun y => Boundary.poisson s ε y) N := by
  have hi := (h.2 _ (timelike_retarded_mem s ε he)).1
  exact (Complex.imCLM.integrable_comp hi).congr
    (ae_of_all _ fun y => imaginary_shifted_inverse s ε y)

private theorem presentation_poisson_le_inverse_im (Q : PositiveShearMeasure) (M F : ℝ) (hF : 0<F)
    (N : Measure ℝ) (h : RetardedPresentation Q M F N) (s ε : ℝ) (he : 0<ε) :
    (∫ y, Boundary.poisson s ε y ∂N) ≤ ((clampedComplex Q M (Boundary.denominator s ε 0))⁻¹).im := by
  let z := Boundary.denominator s ε 0
  obtain ⟨hi,hR⟩ := h.2 z (timelike_retarded_mem s ε he)
  have hh := Complex.imCLM.integral_comp_comm hi
  change (∫ t : ℝ, (((t:ℂ)+z)⁻¹).im ∂N) = (∫ t : ℝ, ((t:ℂ)+z)⁻¹ ∂N).im at hh
  simp_rw [z,imaginary_shifted_inverse] at hh
  change _ ≤ ((clampedComplex Q M z)⁻¹).im
  rw [hR,Complex.add_im]
  change _ ≤ (((F:ℂ)*z)⁻¹).im+(∫ t, ((t:ℂ)+Boundary.denominator s ε 0)⁻¹ ∂N).im
  rw [← hh,mul_inv_rev,← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add]
  have hZ : (z⁻¹).im=Boundary.poisson s ε 0 := by
    simpa [z] using imaginary_shifted_inverse s ε 0
  rw [hZ]
  exact le_add_of_nonneg_left (by unfold Boundary.poisson; positivity)

private theorem presentation_inverse_moment (Q : PositiveShearMeasure) (M F : ℝ)
    (N : Measure ℝ) (h : RetardedPresentation Q M F N) :
    Integrable (fun y : ℝ => (y+1)⁻¹) N := by
  have h₁ : (1:ℂ)∈retardedDomain := Or.inl (by norm_num)
  have H := (h.2 1 h₁).1.re
  refine H.congr (ae_of_all _ fun y => ?_)
  change (((y:ℂ)+1)⁻¹).re=(y+1)⁻¹
  push_cast [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_inv]
  rfl

/-- Positive-measure Poisson recovery, with an arbitrarily small strip
bound, kills the **entire** interval mass, not only its atoms. -/
theorem released_gap_interval_zero (Q : PositiveShearMeasure) (M a l r : ℝ)
    (hM : 0<M) (hF : 0<MixedInverse.physicalInertia Q M)
    (hl : 0<l) (hlr : l<r) (hr : r<a) (hQ : ∀ᵐ y ∂Q.mu, a≤y)
    (N : Measure ℝ) (hN : RetardedPresentation Q M (MixedInverse.physicalInertia Q M) N) :
    N (Ioo l r) = 0 := by
  let O := Ioo l r
  have hMom := presentation_inverse_moment Q M (MixedInverse.physicalInertia Q M) N hN
  have hLoc : IsLocallyFiniteMeasure N := weightedTail_locallyFinite N hN.1 hMom
  obtain ⟨C,hC,ε₀,hε₀,hStrip⟩ :=
    clamped_subthreshold_inverse_im_linear Q M a l r hM hF hl hlr hr hQ
  have hSmall (b : ℝ) (hb : 0<b) :
      ENNReal.ofReal Real.pi * N O ≤ ENNReal.ofReal b * volume O := by
    let η := min ε₀ (b/C)
    have hη : 0<η := lt_min hε₀ (div_pos hb hC)
    apply open_mass_le_volume_of_poisson_bound N O O isOpen_Ioo Subset.rfl b η hη
    · exact presentation_poisson_integrable Q M (MixedInverse.physicalInertia Q M) N hN
    · intro s hs ε he hε
      have hε₁ : ε < ε₀ := hε.trans_le (min_le_left _ _)
      have hε₂ : ε ≤ b/C := hε.le.trans (min_le_right _ _)
      exact ((presentation_poisson_le_inverse_im Q M (MixedInverse.physicalInertia Q M) hF N hN s ε he).trans
        (hStrip s (Ioo_subset_Icc_self hs) ε he hε₁)).trans
        (by rw [mul_comm]; exact (le_div_iff₀ hC).1 hε₂)
  have hVol : volume O = ENNReal.ofReal (r-l) := Real.volume_Ioo
  have hRhsFin (b : ℝ) : ENNReal.ofReal b*volume O ≠ ∞ := by
    rw [hVol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  let A := ENNReal.ofReal Real.pi * N O
  change N O = 0
  by_contra hNZ
  have hA : A ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' hNZ
  have hAtop : A ≠ ∞ := ne_top_of_le_ne_top (hRhsFin 1) (hSmall 1 one_pos)
  have hm : 0<A.toReal := ENNReal.toReal_pos hA hAtop
  let b := A.toReal/(2*(r-l))
  have hb : 0<b := div_pos hm (mul_pos (by norm_num) (sub_pos.mpr hlr))
  have hh := ENNReal.toReal_mono (hRhsFin b) (hSmall b hb)
  change A.toReal ≤ _ at hh
  have hh' : A.toReal ≤ b*(r-l) := by
    calc
      _ ≤ (ENNReal.ofReal b*volume O).toReal := hh
      _ = _ := by rw [hVol,← ENNReal.ofReal_mul hb.le,ENNReal.toReal_ofReal
        (mul_nonneg hb.le (sub_nonneg.mpr hlr.le))]
  have hHalf : b*(r-l)=A.toReal/2 := by
    unfold b
    field_simp [(sub_pos.mpr hlr).ne']
  linarith

private def exhaustionRadius (a : ℝ) (n : ℕ) : ℝ := a/((n:ℝ)+3)

private theorem exhaustion_subthreshold (a : ℝ) :
    Ioo (0:ℝ) a ⊆ ⋃ n : ℕ, Ioo (exhaustionRadius a n) (a-exhaustionRadius a n) := by
  intro s hs
  let t := min s (a-s)
  have ht : 0<t := lt_min hs.1 (sub_pos.mpr hs.2)
  obtain ⟨n,hn⟩ := exists_nat_gt (a/t)
  have hA := (div_lt_iff₀ ht).1 hn
  have hNat : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hDen : 0 < (n:ℝ)+3 := by positivity
  have hR : exhaustionRadius a n<t := by
    unfold exhaustionRadius
    exact (div_lt_iff₀ hDen).2 (by nlinarith)
  refine mem_iUnion.mpr ⟨n,?_⟩
  have h₁ : t≤s := min_le_left _ _
  have h₂ : t≤a-s := min_le_right _ _
  exact ⟨hR.trans_le h₁,by linarith⟩

/-- Any retarded presentation with the massless pole already absent
from its positive gapped measure has no spectral weight below the
actual clamped support edge. -/
theorem released_true_gap_of_clamped_gap (Q : PositiveShearMeasure) (M a : ℝ)
    (hM : 0<M) (hF : 0<MixedInverse.physicalInertia Q M) (ha : 0<a)
    (hQ : ∀ᵐ y ∂Q.mu, a≤y) (N : Measure ℝ)
    (hN : RetardedPresentation Q M (MixedInverse.physicalInertia Q M) N)
    (hN0 : ∀ᵐ y ∂N, 0<y) :
    ∀ᵐ y ∂N, a≤y := by
  have hZ (n : ℕ) : N (Ioo (exhaustionRadius a n) (a-exhaustionRadius a n)) = 0 := by
    let e := exhaustionRadius a n
    have he : 0<e := by unfold e exhaustionRadius; positivity
    have he₂ : 2*e<a := by
      unfold e exhaustionRadius
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < (n:ℝ)+3)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) n,mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) n)]
    exact released_gap_interval_zero Q M a e (a-e) hM hF he (by linarith) (by linarith) hQ N hN
  have hNull : N (Ioo (0:ℝ) a)=0 := measure_mono_null (exhaustion_subthreshold a)
    (measure_iUnion_null hZ)
  have hout : ∀ᵐ y ∂N, y ∉ Ioo (0:ℝ) a := by
    rw [ae_iff]
    have he : {y : ℝ | ¬ y ∉ Ioo 0 a} = Ioo 0 a := by ext y; simp
    rwa [he]
  filter_upwards [hN0,hout] with y hy hY
  by_contra! h
  exact hY ⟨hy,h⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- For the actual finite loaded mixture, every positive retarded
inverse presentation has genuine lower support at 4λ₁(x).
Uniqueness is used only to inherit the older positive gap which
separates the massless pole, before sharpening that bound. -/
theorem actual_released_support_true_threshold (S : SpectralPort ι)
    (M x a b δ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (N : Measure ℝ) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    RetardedPresentation Q M (MixedInverse.physicalInertia Q M) N →
      ∀ᵐ y ∂N, 4*lowest S x≤y := by
  intro Q hN
  obtain ⟨J,hJ,hTail,hRet⟩ := released_actual_retarded S M x a b δ hM hx ha hb hd hg
  have hF := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hd hg).1
  have hPos : 0<lowest S x := by
    rw [lowest_eq S x hx]
    exact (loadedPort S x hx).positive _
  have hp : RetardedPresentation Q M (MixedInverse.physicalInertia Q M) J :=
    ⟨hJ.mono fun _ h => (by positivity : 0≤4*δ).trans h,hRet⟩
  have hEq : N=J := retarded_presentation_unique Q M (MixedInverse.physicalInertia Q M) N J hN hp
  have hN0 : ∀ᵐ y ∂N, 0<y := by
    rw [hEq]
    exact hJ.mono (fun _ h => (by positivity : 0<4*δ).trans_le h)
  exact released_true_gap_of_clamped_gap Q M (4*lowest S x) hM hF (by positivity)
    ((actual_lowest_support S x a b δ hx hd hg).mono fun _ h => h.le) N hN hN0

#print axioms released_gap_interval_zero
#print axioms released_true_gap_of_clamped_gap
#print axioms actual_released_support_true_threshold

end
end SAQG.Release.ReleasedBelowFirstThreshold
