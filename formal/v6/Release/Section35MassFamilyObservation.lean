import Release.Section35UniformSlabEnergy
import Release.Section35ExternalScalarGreenLift

/-! Convert the exact mass-independent zero-data energy estimate and
the same-source mass difference equation to uniform boundedness and
strong measurability on the actual centre spectral measure. Only the
local geometric/analytic energy input of the external scalar Green
problem is separate. No first moment of centre mass is required. -/
namespace SAQG.Release.Section35
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

structure ZeroPastSlabComparison (T K B : ℝ) where
  energy : ℝ→ℝ
  rate : ℝ→ℝ
  zeroPast : energy 0=0
  continuousEnergy : ContinuousOn energy (Icc 0 T)
  derivativeEnergy : ∀ s∈Ico (0:ℝ) T,HasDerivWithinAt energy (rate s) (Ici s) s
  balanceUpper : ∀ s∈Ico (0:ℝ) T,rate s≤K*energy s+B

theorem original_slab_comparison_at_final {T K B : ℝ} (D : ZeroPastSlabComparison T K B)
    (hT : 0≤T) (hK : 0≤K) (hB : 0≤B) : D.energy T≤gronwallBound 0 K B T :=
  original_zero_past_slab_gronwall D.energy D.rate T K B hK hB
    D.zeroPast D.continuousEnergy D.derivativeEnergy D.balanceUpper T ⟨hT,le_rfl⟩

theorem original_mass_difference_gronwall_scales (K B T d : ℝ) :
    gronwallBound 0 K (d^2*B) T=d^2*gronwallBound 0 K B T := by
  by_cases H : K=0
  · subst K
    rw [gronwallBound_K0,gronwallBound_K0]
    ring
  · rw [gronwallBound_of_K_ne_0 H,gronwallBound_of_K_ne_0 H]
    ring

private theorem gronwall_zero_initial_nonneg (K B T : ℝ) (hK : 0≤K) (hB : 0≤B) (hT : 0≤T) :
    0≤gronwallBound 0 K B T := by
  have H := (gronwallBound_mono (by norm_num : (0:ℝ)≤0) hB hK) hT
  rwa [gronwallBound_x0] at H

variable {U : Type*} [NormedAddCommGroup U]

/-- A family of compact observers from one fixed source and its
difference equations. The forcing in the pair comparison is the
squared norm of (m−n) times the nth response, with a single envelope
Bdiff supplied by the ordinary compact energy estimate. -/
structure MassObservationEnergy (U : Type*) [NormedAddCommGroup U] (T K B Bdiff : ℝ) where
  response : ℝ→U
  single : ∀ (m : ℝ), 0≤m → ZeroPastSlabComparison T K B
  difference : ∀ (m : ℝ),0≤m → ∀ (n : ℝ),0≤n → ZeroPastSlabComparison T K ((m-n)^2*Bdiff)
  singleObserve : ∀ (m : ℝ) (hm : 0≤m),‖response m‖^2≤(single m hm).energy T
  differenceObserve : ∀ (m : ℝ) (hm : 0≤m) (n : ℝ) (hn : 0≤n),
    ‖response m-response n‖^2≤(difference m hm n hn).energy T

def MassObservationEnergy.extendedResponse {T K B Bdiff : ℝ}
    (D : MassObservationEnergy U T K B Bdiff) (m : ℝ) : U :=
  D.response (max m 0)

theorem original_mass_observation_uniform_and_lipschitz {T K B Bdiff : ℝ}
    (D : MassObservationEnergy U T K B Bdiff)
    (hT : 0≤T) (hK : 0≤K) (hB : 0≤B) (hBd : 0≤Bdiff) :
    let C := Real.sqrt (gronwallBound 0 K B T)
    let L := Real.sqrt (gronwallBound 0 K Bdiff T)
    (∀ m,‖D.extendedResponse m‖≤C) ∧
      (∀ m n,‖D.extendedResponse m-D.extendedResponse n‖≤L*|m-n|) := by
  intro C L
  have C0 : 0≤C := Real.sqrt_nonneg _
  have L0 : 0≤L := Real.sqrt_nonneg _
  have CB0 := gronwall_zero_initial_nonneg K B T hK hB hT
  have DB0 := gronwall_zero_initial_nonneg K Bdiff T hK hBd hT
  have single (m : ℝ) (hm : 0≤m) : ‖D.response m‖≤C := by
    apply (sq_le_sq₀ (norm_nonneg _) C0).mp
    unfold C
    rw [Real.sq_sqrt CB0]
    exact (D.singleObserve m hm).trans (original_slab_comparison_at_final (D.single m hm) hT hK hB)
  have d (m n : ℝ) (hm : 0≤m) (hn : 0≤n) :
      ‖D.response m-D.response n‖≤L*|m-n| := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L0 (abs_nonneg _))).mp
    unfold L
    rw [mul_pow,Real.sq_sqrt DB0,sq_abs,mul_comm (gronwallBound 0 K Bdiff T)]
    exact (D.differenceObserve m hm n hn).trans
      ((original_slab_comparison_at_final (D.difference m hm n hn) hT hK (by positivity)).trans_eq
        (original_mass_difference_gronwall_scales K Bdiff T (m-n)))
  refine ⟨fun m=>single _ (le_max_right _ _),?_⟩
  intro m n
  have H : |max m 0-max n 0|≤|m-n| := by
    simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (m-n))] using abs_max_sub_max_le_max m 0 n 0
  exact (d _ _ (le_max_right m 0) (le_max_right n 0)).trans (mul_le_mul_of_nonneg_left H L0)

theorem original_mass_observation_strongly_measurable {T K B Bdiff : ℝ}
    (D : MassObservationEnergy U T K B Bdiff)
    (hT : 0≤T) (hK : 0≤K) (hB : 0≤B) (hBd : 0≤Bdiff) :
    StronglyMeasurable D.extendedResponse := by
  let L := Real.sqrt (gronwallBound 0 K Bdiff T)
  have C : LipschitzWith ⟨L,Real.sqrt_nonneg _⟩ D.extendedResponse := by
    apply LipschitzWith.of_dist_le_mul
    intro m n
    change dist (D.extendedResponse m) (D.extendedResponse n)≤L*dist m n
    simpa only [dist_eq_norm,Real.norm_eq_abs] using
      (original_mass_observation_uniform_and_lipschitz D hT hK hB hBd).2 m n
  exact C.continuous.stronglyMeasurable

variable {X W : Type*} [TopologicalSpace X]
  [NormedSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The same supplied scalar weak and retarded equations feed the centre
lift. Its uniform norm and strong measurability fields are derived
from actual local energy comparisons, not newly hypothesised. -/
def energyControlledExternalScalarGreenReadout {T K B Bdiff : ℝ}
    (D : MassObservationEnergy U T K B Bdiff)
    (hT : 0≤T) (hK : 0≤K) (hB : 0≤B) (hBd : 0≤Bdiff)
    (wave mass : U→L[ℝ]W) (src : W) (eval : X→U→L[ℝ]ℝ)
    (J : Set X) (hJ : IsClosed J)
    (Green : ∀ m≥0,wave (D.response m)-m • mass (D.response m)=src)
    (Ret : ∀ m≥0,∀ x∉J,eval x (D.response m)=0) :
    ExternalScalarGreenReadout X U W where
  response := D.extendedResponse
  waveTest := wave
  massTest := mass
  sourceTest := src
  evaluation := eval
  closedCausalFuture := J
  closedFuture := hJ
  externalWeakGreen m hm := by simpa only [MassObservationEnergy.extendedResponse,max_eq_left hm] using Green m hm
  externalRetardedSupport m hm x hx := by
    simpa only [MassObservationEnergy.extendedResponse,max_eq_left hm] using Ret m hm x hx
  spectralMeasurable := original_mass_observation_strongly_measurable D hT hK hB hBd
  cap := Real.sqrt (gronwallBound 0 K B T)
  cap_nonnegative := Real.sqrt_nonneg _
  uniformMassBound m _ := (original_mass_observation_uniform_and_lipschitz D hT hK hB hBd).1 m

#print axioms original_slab_comparison_at_final
#print axioms original_mass_difference_gronwall_scales
#print axioms original_mass_observation_uniform_and_lipschitz
#print axioms original_mass_observation_strongly_measurable
#print axioms energyControlledExternalScalarGreenReadout
end
end SAQG.Release.Section35
