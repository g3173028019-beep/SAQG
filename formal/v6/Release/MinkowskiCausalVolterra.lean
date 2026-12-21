import Release.RetardedDirectIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Spatial support of a spherical-mean retarded Volterra construction.
The geometric proof uses the exact sphere displacement and sum of
positive elapsed times. It is not inferred from the frequency phase.
The scalar Green identification and convergence estimates are separate. -/
namespace SAQG.Release.MinkowskiCausalVolterra
open MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

def future (S : Set E) : Set (ℝ × E) :=
  {tx | ∃ y∈S, ‖tx.2 - y‖ ≤ tx.1}

def sphericalVelocity (μ : Measure (sphere (0:E) 1)) (f : E→ℝ) (t : ℝ) (x : E) : ℝ :=
  if 0 ≤ t then t * ∫ ω, f (x-t • (ω:E)) ∂μ else 0

def causalStep (μ : Measure (sphere (0:E) 1)) (u : ℝ→E→ℝ) (t : ℝ) (x : E) : ℝ :=
  ∫ s in Icc (0:ℝ) t, s * ∫ ω, u (t-s) (x-s • (ω:E)) ∂μ

def iterate (μ : Measure (sphere (0:E) 1)) (f : E→ℝ) (massSq : ℝ) : ℕ → ℝ → E → ℝ
  | 0 => sphericalVelocity μ f
  | n+1 => fun t x => -massSq * causalStep μ (iterate μ f massSq n) t x

omit [MeasurableSpace E] in
theorem sphere_displacement (s : ℝ) (hs : 0≤s) (ω : sphere (0:E) 1) :
    ‖s • (ω:E)‖ = s := by
  have hω : ‖(ω:E)‖=1 := by
    rw [← dist_zero_right]
    exact ω.2
  simp [norm_smul, Real.norm_of_nonneg hs, hω]

omit [MeasurableSpace E] in
theorem shifted_outside_future {S : Set E} {t : ℝ} {x : E}
    (h : (t,x) ∉ future S) {s : ℝ} (hs : 0≤s) (ω : sphere (0:E) 1) :
    (t-s,x-s • (ω:E)) ∉ future S := by
  rintro ⟨y,hy,hxy⟩
  apply h
  refine ⟨y,hy,?_⟩
  have he : x-y = (x-s • (ω:E)-y)+s • (ω:E) := by abel
  change ‖x-y‖ ≤ t
  rw [he]
  exact (norm_add_le _ _).trans
    (by rw [sphere_displacement s hs ω]; change ‖x-s • (ω:E)-y‖≤t-s at hxy; linarith)

theorem sphericalVelocity_support (μ : Measure (sphere (0:E) 1)) (f : E→ℝ)
    (S : Set E) (hf : ∀ x ∉ S, f x=0) {t : ℝ} {x : E} (hx : (t,x)∉future S) :
    sphericalVelocity μ f t x=0 := by
  by_cases h : 0≤t
  · have hz (ω : sphere (0:E) 1) : f (x-t • (ω:E))=0 := by
      apply hf
      intro hw
      apply hx
      refine ⟨x-t • (ω:E),hw,?_⟩
      change ‖x-(x-t • (ω:E))‖≤t
      rw [show x-(x-t • (ω:E))=t • (ω:E) by abel,sphere_displacement t h ω]
    simp [sphericalVelocity,h,hz]
  · simp [sphericalVelocity,h]

theorem causalStep_support (μ : Measure (sphere (0:E) 1)) (u : ℝ→E→ℝ) (S : Set E)
    (hu : ∀ t x, (t,x)∉future S → u t x=0) {t : ℝ} {x : E} (hx : (t,x)∉future S) :
    causalStep μ u t x=0 := by
  unfold causalStep
  rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0:ℝ))]
  · simp
  · intro s hs
    have hz (ω : sphere (0:E) 1) : u (t-s) (x-s • (ω:E))=0 :=
      hu _ _ (shifted_outside_future hx hs.1 ω)
    simp [hz]

theorem iterate_support (μ : Measure (sphere (0:E) 1)) (f : E→ℝ) (massSq : ℝ)
    (S : Set E) (hf : ∀ x ∉ S, f x=0) (n : ℕ) {t : ℝ} {x : E}
    (hx : (t,x)∉future S) :
    iterate μ f massSq n t x=0 := by
  induction n generalizing t x with
  | zero => exact sphericalVelocity_support μ f S hf hx
  | succ n ih =>
    change -massSq * causalStep μ (iterate μ f massSq n) t x = 0
    rw [causalStep_support μ (iterate μ f massSq n) S (fun _ _ h => ih h) hx,mul_zero]

theorem series_support (μ : Measure (sphere (0:E) 1)) (f : E→ℝ) (massSq : ℝ)
    (S : Set E) (hf : ∀ x ∉ S, f x=0) {t : ℝ} {x : E}
    (hx : (t,x)∉future S) :
    ∑' n, iterate μ f massSq n t x=0 := by
  simp [iterate_support μ f massSq S hf _ hx]

#print axioms sphere_displacement
#print axioms sphericalVelocity_support
#print axioms causalStep_support
#print axioms iterate_support
#print axioms series_support
end
end SAQG.Release.MinkowskiCausalVolterra
