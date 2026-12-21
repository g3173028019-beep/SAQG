import Release.CompactPlaneWavePairing
import Release.CanonicalTransverseC4
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Distribution.Support

/-! §35, 9302–9325. The instantaneous radial Fourier profile cannot have
compact transverse support. Pair an actual Mathlib distribution with
a fixed compact cutoff plane wave; the cutoff is one near its support.
Only real C⁴ is needed, and the phase of the profile is unrestricted. -/
namespace SAQG.Release.NativeTransverseDistribution
open TopologicalSpace Set Filter MeasureTheory
open scoped Distributions CompactConvergenceCLM ContDiff Topology
open SAQG.Release.CompactPlaneWavePairing SAQG.Release.CanonicalTransverseC4
open SAQG.Release.ProfileThreshold SAQG.Release.CanonicalTransverseTail
noncomputable section
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def realPair (T : 𝓓'((⊤ : Opens E), ℂ)) : 𝓓((⊤ : Opens E),ℝ)→L[ℝ]ℂ :=
  (ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℂ
    {s : Set 𝓓((⊤ : Opens E),ℝ) | IsCompact s}).symm T

def complexPair (T : 𝓓'((⊤ : Opens E), ℂ)) (K : Compacts E) : 𝓓_{K}(E,ℂ)→L[ℝ]ℂ :=
  let J : 𝓓_{K}(E,ℝ)→L[ℝ]ℂ :=
    (realPair T).comp (TestFunction.ofSupportedInCLM ℝ (show (K:Set E) ⊆ (⊤:Opens E) by simp))
  (J.comp (ContDiffMapSupportedIn.postcompCLM Complex.reCLM)) +
    (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
      (J.comp (ContDiffMapSupportedIn.postcompCLM Complex.imCLM))

def planeGenerator (ℓ : E→L[ℝ]ℝ) : E→ℂ := fun x => -2*Real.pi*Complex.I*(ℓ x:ℂ)

theorem planeGenerator_smooth (ℓ : E→L[ℝ]ℝ) : ContDiff ℝ ∞ (planeGenerator ℓ) := by
  unfold planeGenerator
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ℓ.contDiff)

def nativeFourierLine (T : 𝓓'((⊤ : Opens E), ℂ)) {K : Compacts E}
    (w : 𝓓_{K}(E,ℝ)) (ℓ : E→L[ℝ]ℝ) (k : ℝ) : ℂ :=
  complexPair T K (waveTest (ContDiffMapSupportedIn.postcompCLM Complex.ofRealCLM w)
    (planeGenerator ℓ) (planeGenerator_smooth ℓ) k)

theorem nativeFourierLine_contDiff (T : 𝓓'((⊤ : Opens E), ℂ)) {K : Compacts E}
    (w : 𝓓_{K}(E,ℝ)) (ℓ : E→L[ℝ]ℝ) (n : ℕ) :
    ContDiff ℝ n (nativeFourierLine T w ℓ) :=
  pairing_wave_contDiff (complexPair T K) (planeGenerator ℓ) (planeGenerator_smooth ℓ) n _

/-- The usual compact-support criterion on native real test functions.
The equivalent open-neighborhood formulation keeps the support outside
the closed support of every test killed by T. -/
def DistributionSupportedIn (T : 𝓓'((⊤ : Opens E), ℂ)) (S : Set E) : Prop :=
  ∀ φ : 𝓓((⊤ : Opens E),ℝ), ∀ U : Set E, IsOpen U → S ⊆ U →
    EqOn φ 0 U → T φ=0

theorem supportedIn_iff_isVanishingOn (T : 𝓓'((⊤ : Opens E), ℂ)) (S : Set E) :
    DistributionSupportedIn T S ↔
      Distribution.IsVanishingOn (T : 𝓓((⊤ : Opens E),ℝ)→ℂ) Sᶜ := by
  constructor
  · intro h φ hφ
    refine h φ (tsupport φ)ᶜ isClosed_closure.isOpen_compl ?_ ?_
    · intro x hx ht
      exact hφ ht hx
    · intro x hx
      exact image_eq_zero_of_notMem_tsupport hx
  · intro h φ U hU hSU hzero
    have hc : tsupport φ ⊆ Uᶜ := by
      apply closure_minimal _ hU.isClosed_compl
      intro x hx ht
      exact hx (hzero ht)
    exact h φ (hc.trans (fun x hx ht=>hx (hSU ht)))

private theorem pair_congr_near_support {T : 𝓓'((⊤ : Opens E), ℂ)} {S U : Set E}
    (hs : DistributionSupportedIn T S) (ho : IsOpen U) (hSU : S⊆U)
    (φ ψ : 𝓓((⊤ : Opens E),ℝ)) (he : EqOn φ ψ U) : T φ=T ψ := by
  have hzero : EqOn (φ-ψ : 𝓓((⊤ : Opens E),ℝ)) 0 U := by
    intro x hx
    change φ x-ψ x=0
    exact sub_eq_zero.mpr (he hx)
  have h := hs (φ-ψ) U ho hSU hzero
  change realPair T (φ-ψ)=0 at h
  rw [map_sub,sub_eq_zero] at h
  exact h

private def projectionTest {K : Compacts E} (p : ℂ→L[ℝ]ℝ)
    (w : 𝓓_{K}(E,ℝ)) (ℓ : E→L[ℝ]ℝ) (k : ℝ) : 𝓓((⊤ : Opens E),ℝ) :=
  TestFunction.ofSupportedIn (show (K:Set E) ⊆ (⊤:Opens E) by simp)
    (ContDiffMapSupportedIn.postcompCLM p
      (waveTest (ContDiffMapSupportedIn.postcompCLM Complex.ofRealCLM w)
        (planeGenerator ℓ) (planeGenerator_smooth ℓ) k))

theorem nativeFourierLine_independent {T : 𝓓'((⊤ : Opens E), ℂ)} {S U₁ U₂ : Set E}
    (hs : DistributionSupportedIn T S) (ho₁ : IsOpen U₁) (ho₂ : IsOpen U₂)
    (hS₁ : S⊆U₁) (hS₂ : S⊆U₂) {K₁ K₂ : Compacts E}
    (w₁ : 𝓓_{K₁}(E,ℝ)) (w₂ : 𝓓_{K₂}(E,ℝ))
    (h₁ : EqOn w₁ 1 U₁) (h₂ : EqOn w₂ 1 U₂)
    (ℓ : E→L[ℝ]ℝ) (k : ℝ) :
    nativeFourierLine T w₁ ℓ k=nativeFourierLine T w₂ ℓ k := by
  have hj (p : ℂ→L[ℝ]ℝ) :
      T (projectionTest p w₁ ℓ k)=T (projectionTest p w₂ ℓ k) := by
    apply pair_congr_near_support hs (ho₁.inter ho₂) (fun x hx=>⟨hS₁ hx,hS₂ hx⟩)
    intro x hx
    change p ((w₁ x:ℂ)*Complex.exp ((k:ℂ)*planeGenerator ℓ x))=
        p ((w₂ x:ℂ)*Complex.exp ((k:ℂ)*planeGenerator ℓ x))
    have he : w₁ x=w₂ x := (h₁ hx.1).trans (h₂ hx.2).symm
    rw [he]
  change T (projectionTest Complex.reCLM w₁ ℓ k)+Complex.I*T (projectionTest Complex.imCLM w₁ ℓ k)=
    T (projectionTest Complex.reCLM w₂ ℓ k)+Complex.I*T (projectionTest Complex.imCLM w₂ ℓ k)
  rw [hj Complex.reCLM,hj Complex.imCLM]

theorem cutoff_exists [ProperSpace E] [HasContDiffBump E] (S : Set E) (hS : IsCompact S) :
    ∃ (K : Compacts E) (w : 𝓓_{K}(E,ℝ)) (U : Set E),
      IsOpen U ∧ S⊆U ∧ EqOn w 1 U := by
  obtain ⟨R,hR,hSR⟩ := hS.isBounded.subset_ball_lt 0 (0:E)
  let b : ContDiffBump (0:E) := ⟨R,R+1,hR,by linarith⟩
  let K : Compacts E := ⟨Metric.closedBall (0:E) b.rOut,isCompact_closedBall _ _⟩
  let w : 𝓓_{K}(E,ℝ) := ⟨b,b.contDiff,fun x hx => by
    change b x=0
    exact Function.notMem_support.1 (by rw [b.support_eq]; exact fun hin => hx (Metric.ball_subset_closedBall hin))⟩
  refine ⟨K,w,Metric.ball 0 R,Metric.isOpen_ball,hSR,?_⟩
  intro x hx
  exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)

theorem nativeFourierLine_no_canonical_profile (T : 𝓓'((⊤ : Opens E), ℂ))
    {K : Compacts E} (w : 𝓓_{K}(E,ℝ)) (ℓ : E→L[ℝ]ℝ)
    (g χ b F y : ℝ) (H : ℝ→ℝ)
    (hg : 0<g) (hχ : χ≠0) (hχ₀ : 0≤χ) (hb : 0<b) (hF : 0<F)
    (hy : 0<y) (hy' : y<1) (hH : Continuous H) (ha : AnalyticAt ℝ H b)
    (hHp : ∀ s≥0, 0<H s) (hI : IntegrableOn (weight b F H) (Ici 0))
    (hκ : 0<kineticMargin χ b F H) :
    ¬ (∀ k : ℝ, Complex.normSq (nativeFourierLine T w ℓ k)=
      (releaseProfile g χ b F H (k^2/(y*(1-y))))^2) := by
  intro hEq
  let r := Real.sqrt (b*(y*(1-y)))
  have hD : 0<y*(1-y) := mul_pos hy (sub_pos.mpr hy')
  have hr : 0<r := Real.sqrt_pos.2 (mul_pos hb hD)
  have hRb : r^2/(y*(1-y))=b := by
    dsimp [r]
    rw [Real.sq_sqrt (mul_pos hb hD).le,mul_div_cancel_right₀ _ hD.ne']
  exact (transverse_modulus_not_c4 _ g χ b F y r H hg hχ hχ₀ hb hF hy hy' hr hRb
    hH ha hHp hI hκ (Eventually.of_forall hEq)) (nativeFourierLine_contDiff T w ℓ 4).contDiffAt

open SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.ActualInverseMoments SAQG.Release.ActualIncomingProfiles

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The canonical profile on the actual matched finite-loaded spectrum,
not a separate analyticity assumption on an illustrative model. -/
theorem actual_no_compact_distribution [ProperSpace E] [HasContDiffBump E]
    (ℓ : E→L[ℝ]ℝ) (S : SpectralPort ι)
    (M x a b δ χ β y : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (hδ : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hχ : 0<χ) (hβ : 0<β)
    (hy : 0<y) (hy' : y<1) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let P := normalizedActualClamped Q
    let H := spacelikeH P
    let g := Real.sqrt (9/(960*Real.pi^2*F))
    0<kineticMargin χ β F H →
    ¬ ∃ (T : 𝓓'((⊤ : Opens E),ℂ)) (C : Set E),
      IsCompact C ∧ DistributionSupportedIn T C ∧
      ∀ (K : Compacts E) (w : 𝓓_{K}(E,ℝ)) (U : Set E),
        IsOpen U → C⊆U → EqOn w 1 U →
        ∀ k : ℝ, Complex.normSq (nativeFourierLine T w ℓ k)=
          (releaseProfile g χ β F H (k^2/(y*(1-y))))^2 := by
  intro Q F P H g hκ
  rintro ⟨T,C,hC,_,hB⟩
  obtain ⟨K,w,U,hU,hCU,hw⟩ := cutoff_exists C hC
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ
    hM hx ha hb hδ hg).1
  have hQ : Q.mu univ≠0 := by
    intro h0
    unfold F MixedInverse.physicalInertia at hF
    simp [Measure.real_def,h0] at hF
  have : IsFiniteMeasure Q.mu := Q.finite
  have : IsProbabilityMeasure P := normalized_actual_clamped_probability Q hQ
  have hP : ∀ᵐ t ∂P, Q.minGap≤t := Measure.ae_smul_measure Q.gap _
  have hH := actual_spacelikeH_continuous P Q.minGap Q.gap_pos hP
  have hI := weight_integrable β F H hβ.le hF hH.measurable
    (actual_profile_sq_integrable S M x a b δ hM hx ha hb hδ hg)
  exact nativeFourierLine_no_canonical_profile T w ℓ g χ β F y H
    (Real.sqrt_pos.2 (by positivity)) hχ.ne' hχ.le hβ hF hy hy' hH
    (actual_spacelikeH_analytic P Q.minGap β Q.gap_pos hβ hP)
    (fun s hs=>actual_spacelikeH_pos P Q.minGap s Q.gap_pos hs hP)
    hI hκ (hB K w U hU hCU hw)

#print axioms nativeFourierLine_contDiff
#print axioms cutoff_exists
#print axioms supportedIn_iff_isVanishingOn
#print axioms nativeFourierLine_independent
#print axioms nativeFourierLine_no_canonical_profile
#print axioms actual_no_compact_distribution
end
end SAQG.Release.NativeTransverseDistribution
