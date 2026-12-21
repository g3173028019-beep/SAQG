import Release.ConformalScalarKG
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual Lorentzian causal reachability in the conformal de Sitter
chart, not an identification of spatial support from mode phase.
The metric is positive a² times -(dη)²+‖dx‖². A chord achieves the
cone and a Bochner integral of any smooth causal velocity stays in it. -/
namespace SAQG.Release.ConformalScalarKG
open Set MeasureTheory
open scoped Interval
noncomputable section
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def conformalFutureTangent (η dt : ℝ) (dX : E) : Prop :=
  0≤dt ∧ (deSitterScale η)^2*(‖dX‖^2-dt^2)≤0

omit [NormedSpace ℝ E] in
theorem conformal_tangent_iff {η : ℝ} (hη : η<1) (dt : ℝ) (dX : E) :
    conformalFutureTangent η dt dX ↔ ‖dX‖≤dt := by
  have hp : 0<(deSitterScale η)^2 := pow_pos (deSitterScale_pos hη) 2
  constructor
  · rintro ⟨ht,hs⟩
    exact (sq_le_sq₀ (norm_nonneg _) ht).1
      (sub_nonpos.mp (nonpos_of_mul_nonpos_right hs hp))
  · intro h
    have ht := (norm_nonneg _).trans h
    exact ⟨ht,mul_nonpos_of_nonneg_of_nonpos hp.le
      (sub_nonpos.mpr ((sq_le_sq₀ (norm_nonneg _) ht).2 h))⟩

def conformalReach (a b : ℝ) (y x : E) : Prop :=
  ∃ τ : ℝ→ℝ, ∃ X : ℝ→E, ∃ dτ : ℝ→ℝ, ∃ V : ℝ→E,
    τ 0=a ∧ τ 1=b ∧ X 0=y ∧ X 1=x ∧
    ContinuousOn dτ (Icc 0 1) ∧ ContinuousOn V (Icc 0 1) ∧
    ∀ s∈Icc (0:ℝ) 1, τ s<1 ∧ HasDerivAt τ (dτ s) s ∧ HasDerivAt X (V s) s ∧
      conformalFutureTangent (τ s) (dτ s) (V s)

theorem conformal_reach_chord {a b : ℝ} {y x : E} (hb : b<1) (h : ‖x-y‖≤b-a) :
    conformalReach a b y x := by
  have hba : 0≤b-a := (norm_nonneg _).trans h
  let τ := fun s : ℝ => a+s*(b-a)
  let X := fun s : ℝ => y+s • (x-y)
  refine ⟨τ,X,(fun _=>b-a),(fun _=>x-y),by simp [τ],by simp [τ],
    by simp [X],by simp [X],continuousOn_const,continuousOn_const,?_⟩
  intro s hs
  have hτ : τ s<1 := by
    have hmul : s*(b-a) ≤ b-a := mul_le_of_le_one_left hba hs.2
    dsimp [τ]
    linarith
  have dT : HasDerivAt τ (b-a) s := by
    simpa [τ] using (((hasDerivAt_id s).mul_const (b-a)).const_add a)
  have dX : HasDerivAt X (x-y) s := by
    simpa [X] using (((hasDerivAt_id s).smul_const (x-y)).const_add y)
  exact ⟨hτ,dT,dX,(conformal_tangent_iff hτ _ _).2 h⟩

variable [CompleteSpace E]

theorem conformal_reach_bound {a b : ℝ} {y x : E} (h : conformalReach a b y x) :
    ‖x-y‖≤b-a := by
  obtain ⟨τ,X,dτ,V,e0,e1,f0,f1,hV₀,hV,hpath⟩ := h
  have hI : (0:ℝ)≤1 := zero_le_one
  have hVInt : IntervalIntegrable V volume 0 1 :=
    (show ContinuousOn V [[(0:ℝ),1]] by rwa [uIcc_of_le hI]).intervalIntegrable
  have hTInt : IntervalIntegrable dτ volume 0 1 :=
    (show ContinuousOn dτ [[(0:ℝ),1]] by rwa [uIcc_of_le hI]).intervalIntegrable
  have hX : (∫ s in 0..1,V s)=x-y := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => (hpath s (by simpa only [uIcc_of_le hI] using hs)).2.2.1) hVInt
    rwa [f0,f1] at H
  have hτ : (∫ s in 0..1,dτ s)=b-a := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => (hpath s (by simpa only [uIcc_of_le hI] using hs)).2.1) hTInt
    rwa [e0,e1] at H
  calc
    _ = ‖∫ s in 0..1,V s‖ := by rw [hX]
    _ ≤ ∫ s in 0..1,‖V s‖ := intervalIntegral.norm_integral_le_integral_norm hI
    _ ≤ ∫ s in 0..1,dτ s := intervalIntegral.integral_mono_on hI hVInt.norm hTInt (fun s hs =>
      (conformal_tangent_iff (hpath s hs).1 _ _).1 (hpath s hs).2.2.2)
    _ = _ := hτ

theorem conformal_reach_iff {a b : ℝ} {y x : E} (hb : b<1) :
    conformalReach a b y x ↔ ‖x-y‖≤b-a :=
  ⟨conformal_reach_bound,conformal_reach_chord hb⟩

#print axioms conformal_tangent_iff
#print axioms conformal_reach_iff
end
end SAQG.Release.ConformalScalarKG
