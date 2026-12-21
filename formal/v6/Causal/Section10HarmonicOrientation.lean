import Causal.Section10HarmonicStrip
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.OpenPos

/-! §10.4 sharp orientation and folded boost tests. These statements
consume actual exponential moments of the radial half-density and
Fourier-side a.e. support, and use true inversion. -/
open MeasureTheory Filter Set
open scoped FourierTransform Topology
namespace SAQG.Causal.Section10
set_option autoImplicit false
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

def PhysicalStripMoments (g : ℝ → H) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → Integrable (fun t => Real.exp (b*|t|)*‖g t‖)

omit [NormedSpace ℂ H] [CompleteSpace H] in
theorem integrable_of_physical_strip_moments (g : ℝ → H)
    (G : AEStronglyMeasurable g volume) (M : PhysicalStripMoments g) :
    Integrable g := by
  refine (M (1/2) (by norm_num) (by norm_num)).mono' G
    (Eventually.of_forall fun t => ?_)
  have C : 1 ≤ Real.exp ((1/2)*|t|) := Real.one_le_exp (by positivity)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right C (norm_nonneg (g t))

omit [CompleteSpace H] in
theorem actual_angular_wave_fourier_coordinates (g : ℝ → H) (x : ℝ) :
    𝓕 g x = portFourierContinuation g ((2*Real.pi*x:ℝ):ℂ) := by
  rw [Real.fourier_eq', portFourierContinuation]
  apply integral_congr_ae
  filter_upwards with t
  congr 1
  unfold portFourierKernel
  congr 1
  have I : inner ℝ t x = t*x := Real.inner_apply _ _
  rw [I]
  push_cast
  ring

theorem actual_physical_strip_real_continuous (g : ℝ → H)
    (G : AEStronglyMeasurable g volume) (M : PhysicalStripMoments g) :
    Continuous (fun x : ℝ => portFourierContinuation g (x:ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have R : (x:ℂ)∈genuineFourierStrip 1 := by simp [genuineFourierStrip]
  exact ((original_exponential_integrability_gives_full_strip g G M _ R).continuousAt).comp
    Complex.continuous_ofReal.continuousAt

theorem original_harmonic_window_forces_zero
    (g : ℝ → H) (G : Continuous g) (M : PhysicalStripMoments g)
    (a b : ℝ) (h : a<b) (E : ∀ x∈Ioo a b, portFourierContinuation g (x:ℂ)=0) :
    g = 0 := by
  have V := original_oriented_radial_fourier_no_window g G.aestronglyMeasurable M a b h E
  have Z : 𝓕 g = 0 := by
    funext x
    rw [actual_angular_wave_fourier_coordinates]
    exact V _
  have Q := G.fourierInv_fourier_eq (integrable_of_physical_strip_moments g
    G.aestronglyMeasurable M) (Z ▸ integrable_zero _ _ _)
  have N : 𝓕⁻ (0 : ℝ → H) = 0 := by
    funext x
    simp [Real.fourierInv_eq']
  rw [Z,N] at Q
  exact Q.symm

theorem original_sharp_positive_harmonic_orientation_impossible
    (g : ℝ → H) (G : Continuous g) (M : PhysicalStripMoments g)
    (E : (fun x : ℝ => portFourierContinuation g (x:ℂ)) =ᵐ[volume.restrict (Iio 0)] 0) :
    g = 0 := by
  have V := Measure.eqOn_open_of_ae_eq E isOpen_Iio
    (actual_physical_strip_real_continuous g G.aestronglyMeasurable M).continuousOn
    continuous_const.continuousOn
  exact original_harmonic_window_forces_zero g G M (-2) (-1) (by norm_num)
    (fun x hx => V (by have := hx.2; simp only [mem_Ioo,mem_Iio] at *; linarith))

def unfoldedRadialPhase (β : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((-Complex.I*((β:ℂ)/2))*z)

private theorem unfolded_analytic (β : ℝ) : AnalyticOnNhd ℂ (unfoldedRadialPhase β)
    (genuineFourierStrip 1) := by
  intro x _
  unfold unfoldedRadialPhase
  fun_prop

private theorem unfolded_neq_at_negative (β : ℝ) (hβ : β ≠ 0) :
    ∃ x : ℝ, x<0 ∧ unfoldedRadialPhase β ((|x|:ℝ):ℂ) ≠ unfoldedRadialPhase β (x:ℂ) := by
  let x := -Real.pi/|β|
  have X : x<0 := div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) (abs_pos.mpr hβ)
  refine ⟨x,X,?_⟩
  intro h
  rw [abs_of_neg X, unfoldedRadialPhase, unfoldedRadialPhase, Complex.ofReal_neg] at h
  have E := congrArg (fun z : ℂ => z * Complex.exp ((-Complex.I*((β:ℂ)/2))*(-(x:ℂ)))) h
  rw [← Complex.exp_add, ← Complex.exp_add] at E
  rw [show (-Complex.I*((β:ℂ)/2))*(x:ℂ) +
      (-Complex.I*((β:ℂ)/2))*(-(x:ℂ))=0 by ring, Complex.exp_zero] at E
  have K : (β*x:ℝ) = if 0<β then -Real.pi else Real.pi := by
    unfold x
    split_ifs with b
    · rw [abs_of_pos b]
      field_simp
    · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt b) hβ)]
      field_simp
  have L : (-Complex.I*((β:ℂ)/2))*(-(x:ℂ)) +
      (-Complex.I*((β:ℂ)/2))*(-(x:ℂ)) = ((β*x:ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [L,K] at E
  split_ifs at E
  · rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I] at E
    norm_num at E
  · rw [Complex.exp_pi_mul_I] at E
    norm_num at E

theorem original_folded_harmonic_boost_impossible
    (f g : ℝ → H) (F : Continuous f) (G : Continuous g)
    (Mf : PhysicalStripMoments f) (Mg : PhysicalStripMoments g)
    (β : ℝ) (hβ : β≠0)
    (E : (fun x : ℝ => portFourierContinuation g (x:ℂ)) =ᵐ[volume]
      fun x => unfoldedRadialPhase β ((|x|:ℝ):ℂ) • portFourierContinuation f (x:ℂ)) :
    f=0 := by
  have cf := actual_physical_strip_real_continuous f F.aestronglyMeasurable Mf
  have cg := actual_physical_strip_real_continuous g G.aestronglyMeasurable Mg
  have CU : Continuous (unfoldedRadialPhase β) := by unfold unfoldedRadialPhase; fun_prop
  have U : Continuous (fun x : ℝ =>
      unfoldedRadialPhase β ((|x|:ℝ):ℂ) • portFourierContinuation f (x:ℂ)) :=
    (CU.comp (Complex.continuous_ofReal.comp continuous_abs)).smul cf
  have e := Measure.eq_of_ae_eq E cg U
  have A := original_exponential_integrability_gives_full_strip g G.aestronglyMeasurable Mg
  have B := (unfolded_analytic β).smul
    (original_exponential_integrability_gives_full_strip f F.aestronglyMeasurable Mf)
  have Eq := original_strip_identity_from_real_window _ _ A B 1 2 (by norm_num)
    (fun x hx => by
      have hx' : 0<x := lt_trans zero_lt_one hx.1
      simpa only [abs_of_pos hx'] using congrFun e x)
  obtain ⟨x,hx,N⟩ := unfolded_neq_at_negative β hβ
  let S : Set ℝ := {k | unfoldedRadialPhase β ((|k|:ℝ):ℂ) ≠ unfoldedRadialPhase β (k:ℂ)}
  have hs : IsOpen S := isOpen_ne_fun (CU.comp (Complex.continuous_ofReal.comp continuous_abs))
    (CU.comp Complex.continuous_ofReal)
  obtain ⟨r,rp,R⟩ := Metric.mem_nhds_iff.1 (hs.mem_nhds N)
  apply original_harmonic_window_forces_zero f F Mf (x-r) (x+r) (by linarith)
  intro k K
  have J : k∈S := R (by
    rw [Metric.mem_ball, Real.dist_eq,abs_lt]
    exact ⟨by have := K.1; linarith,by have := K.2; linarith⟩)
  have Z := Eq (show (k:ℂ)∈genuineFourierStrip 1 by simp [genuineFourierStrip])
  have e' := congrFun e k
  rw [Z] at e'
  change unfoldedRadialPhase β (k:ℂ) • portFourierContinuation f (k:ℂ) =
    unfoldedRadialPhase β ((|k|:ℝ):ℂ) • portFourierContinuation f (k:ℂ) at e'
  exact (smul_eq_zero.mp (show
    (unfoldedRadialPhase β (k:ℂ)-unfoldedRadialPhase β ((|k|:ℝ):ℂ)) •
      portFourierContinuation f (k:ℂ)=0 by rw [sub_smul,e',sub_self])).resolve_left
    (sub_ne_zero.mpr (Ne.symm J))

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.integrable_of_physical_strip_moments
#print axioms SAQG.Causal.Section10.original_sharp_positive_harmonic_orientation_impossible
#print axioms SAQG.Causal.Section10.original_folded_harmonic_boost_impossible
