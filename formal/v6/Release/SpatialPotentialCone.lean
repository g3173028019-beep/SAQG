import Release.MinkowskiCausalVolterra
import Release.WeightedVolterraEstimate
import Mathlib.Analysis.Complex.Basic

/-! A bounded time-local potential cannot enlarge the causal cone of
a spherical Duhamel operator. The weighted supremum is taken only on the
genuine exterior, not on an asserted causal limiting series. -/
namespace SAQG.Release.SpatialPotentialCone
open MeasureTheory Metric Set MinkowskiCausalVolterra WeightedVolterra
open scoped Interval
noncomputable section
set_option maxHeartbeats 1300000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

def slice (μ : Measure (sphere (0:E) 1)) (u : ℝ→E→ℂ) (V : ℝ→ℝ)
    (t : ℝ) (x : E) (s : ℝ) : ℂ :=
  ((t-s)*V s : ℝ) • ∫ ω, u s (x-(t-s) • (ω:E)) ∂μ

def spatialDuhamel (μ : Measure (sphere (0:E) 1)) (u : ℝ→E→ℂ) (V : ℝ→ℝ)
    (t : ℝ) (x : E) : ℂ := ∫ s in 0..t, slice μ u V t x s

theorem exterior_of_duhamel (μ : Measure (sphere (0:E) 1)) [IsProbabilityMeasure μ]
    (u u₀ : ℝ→E→ℂ) (V : ℝ→ℝ) (S : Set E) (T B C : ℝ)
    (hT : 0≤T) (hB : 0≤B) (hC : 0≤C)
    (hV : ∀ s∈Icc 0 T, ‖V s‖≤B) (hu : ∀ s∈Icc 0 T, ∀ x, ‖u s x‖≤C)
    (hfree : ∀ t∈Icc 0 T, ∀ x, (t,x)∉future S → u₀ t x=0)
    (hEq : ∀ t∈Icc 0 T, ∀ x, u t x=u₀ t x-spatialDuhamel μ u V t x)
    {t : ℝ} (ht : t∈Icc 0 T) {x : E} (hx : (t,x)∉future S) : u t x=0 := by
  let M : ℝ := T*B+1
  have hM : 0<M := by dsimp [M]; positivity
  let A : Set ℝ := insert 0 {a | ∃ t∈Icc 0 T, ∃ x : E, (t,x)∉future S ∧
    a=Real.exp (-(2*M*t))*‖u t x‖}
  have hA0 : (0:ℝ)∈A := mem_insert _ _
  have hAb : BddAbove A := by
    refine ⟨C,?_⟩
    intro a ha
    rcases mem_insert_iff.1 ha with h | ⟨t,ht,x,_,rfl⟩
    · simpa only [h] using hC
    · have he : Real.exp (-(2*M*t))≤1 := Real.exp_le_one_iff.2 (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hM.le) ht.1))
      exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (hu t ht x)
  let D : ℝ := sSup A
  have hD0 : 0≤D := le_csSup hAb hA0
  have hin (t : ℝ) (ht : t∈Icc 0 T) (x : E) (hx : (t,x)∉future S) :
      Real.exp (-(2*M*t))*‖u t x‖≤D :=
    le_csSup hAb (mem_insert_of_mem _ ⟨t,ht,x,hx,rfl⟩)
  have hweighted (t : ℝ) (ht : t∈Icc 0 T) (x : E) (hx : (t,x)∉future S) :
      ‖u t x‖≤D*Real.exp (2*M*t) := by
    have h := mul_le_mul_of_nonneg_right (hin t ht x hx) (Real.exp_pos (2*M*t)).le
    have ee : Real.exp (-(2*M*t))*Real.exp (2*M*t)=1 := by
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    rwa [mul_comm (Real.exp (-(2*M*t))) _,mul_assoc,ee,mul_one] at h
  have hhalf (t : ℝ) (ht : t∈Icc 0 T) (x : E) (hx : (t,x)∉future S) :
      Real.exp (-(2*M*t))*‖u t x‖≤D/2 := by
    have hg (s : ℝ) (hs : s∈Ioc 0 t) : ‖slice μ u V t x s‖≤M*D*Real.exp (2*M*s) := by
      have hsT : s∈Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
      have hd : 0≤t-s := sub_nonneg.mpr hs.2
      have hb : t-s≤T := by linarith [hs.1,ht.2]
      have hloc (ω : sphere (0:E) 1) : (s,x-(t-s) • (ω:E))∉future S := by
        have H := shifted_outside_future hx hd ω
        rwa [show t-(t-s)=s by ring] at H
      have hnorm : ‖∫ ω, u s (x-(t-s) • (ω:E)) ∂μ‖≤D*Real.exp (2*M*s) := by
        have H := norm_integral_le_of_norm_le_const (μ := μ)
          (ae_of_all μ fun ω => hweighted s hsT _ (hloc ω))
        simpa using H
      rw [slice,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hd]
      have hv := hV s hsT
      rw [Real.norm_eq_abs] at hv
      have hcoeff : (t-s)*|V s|≤M := by
        calc
          _ ≤ T*B := mul_le_mul hb hv (abs_nonneg _) hT
          _ ≤ M := by dsimp [M]; linarith
      calc
        _ ≤ M*(D*Real.exp (2*M*s)) :=
          mul_le_mul hcoeff hnorm (norm_nonneg _) hM.le
        _ = _ := by ring
    have H := weighted_integral_half M D t hM hD0 ht.1 _ hg
    rw [hEq t ht x,hfree t ht x hx,zero_sub,norm_neg]
    simpa only [spatialDuhamel,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] using H
  have hzero : D=0 := by
    have hl : D≤D/2 := by
      apply csSup_le ⟨0,hA0⟩
      intro a ha
      rcases mem_insert_iff.1 ha with h | ⟨t,ht,x,hx,rfl⟩
      · rw [h]
        positivity
      · exact hhalf t ht x hx
    linarith
  have he := hweighted t ht x hx
  rw [hzero,zero_mul] at he
  exact norm_le_zero_iff.mp he

#print axioms exterior_of_duhamel
end
end SAQG.Release.SpatialPotentialCone
