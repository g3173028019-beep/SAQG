import Dynamics.RingPhysicalTwistIntegrated
import Dynamics.RingWindingIntegratedRemainder
import Mathlib.Tactic

/-! The original measured image admits every finite even inverse-harmonic
expansion, bounded by its own first omitted unsigned proper-time moment. -/
noncomputable section
open MeasureTheory Set
namespace SAQG.Full.Dynamics

local instance : SFinite ringTime := by unfold ringTime; infer_instance

def ringResolvedTwistRatio (w : ℕ) (q : ℝ × ResolvedPair) : ℝ :=
  (q.1*(q.2.1.2-q.2.1.1)/(2*Real.pi*(w:ℝ)))^2

def ringResolvedTwistWeight (l : ℝ) (w : ℕ) (q : ℝ × ResolvedPair) : ℝ :=
  Real.exp (-q.1 * mixedWindingMass q.2.1.1 q.2.1.2 q.2.2) *
    Real.exp (-(w*l)^2/(4*q.1))

def ringResolvedTwistResponse (l : ℝ) (w : ℕ) (r : ℝ) (q : ℝ × ResolvedPair) : ℝ :=
  ringResolvedTwistWeight l w q *
    ((r*ringResolvedTwistRatio w q)/(1+r*ringResolvedTwistRatio w q))

theorem ring_resolved_actual_filter (w h : ℕ) (hw : 0 < w) (hh : 0 < h)
    (q : ℝ × ResolvedPair) :
    let D := q.1*(q.2.1.2-q.2.1.1)
    let N := 2*Real.pi*(w:ℝ)
    let r := ((h:ℝ)^2)⁻¹
    (r*ringResolvedTwistRatio w q)/(1+r*ringResolvedTwistRatio w q) =
      D^2/(D^2+(N*(h:ℝ))^2) := by
  let D := q.1*(q.2.1.2-q.2.1.1)
  let N : ℝ := 2*Real.pi*(w:ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hH : 0 < (h:ℝ) := by exact_mod_cast hh
  let r := ((h:ℝ)^2)⁻¹
  have hr : 0 < r := by unfold r; positivity
  change (r*(D/N)^2)/(1+r*(D/N)^2) = _
  have hden : 0 < 1+r*(D/N)^2 := by positivity
  have hden' : 0 < D^2+(N*(h:ℝ))^2 := by positivity
  unfold r at *
  field_simp [hN.ne',hH.ne',hden.ne',hden'.ne']
  <;> ring

theorem ring_resolved_actual_power (l : ℝ) (w k : ℕ) (q : ℝ×ResolvedPair) :
    ringResolvedTwistWeight l w q * (ringResolvedTwistRatio w q)^k =
      ringResolvedMoment l w k q := by
  unfold ringResolvedTwistWeight ringResolvedTwistRatio ringResolvedMoment
    ringPhysicalTwistMoment ringTrialWindingMoment
  rw [pow_mul]

theorem ring_resolved_actual_twist_finite_expansion (ν : Measure ResolvedPair) [IsFiniteMeasure ν]
    (l δ C : ℝ) (hδ : 0 < δ) (hl : 0 < l) (w n : ℕ) (hw : 0 < w)
    (r : ℝ) (hr : 0 ≤ r)
    (hν : ∀ᵐ q ∂ν, (q.2 ∈ Icc (0:ℝ) 1 ∧ δ ≤ q.1.1 ∧ δ ≤ q.1.2 ∧
      |q.1.2-q.1.1| ≤ C)) :
    |(∫ q,ringResolvedTwistResponse l w r q ∂(ringTime.prod ν)) -
      (∑ k ∈ Finset.range n, (-1:ℝ)^k*r^(k+1)*(∫ q,ringResolvedMoment l w (k+1) q ∂(ringTime.prod ν)))|
    ≤ r^(n+1)*(∫ q,ringResolvedMoment l w (n+1) q ∂(ringTime.prod ν)) := by
  have hm : Measurable (ringResolvedTwistRatio w) := by
    unfold ringResolvedTwistRatio
    fun_prop
  have hW : Measurable (ringResolvedTwistWeight l w) := by
    unfold ringResolvedTwistWeight mixedWindingMass
    fun_prop
  have hR : ∀ᵐ q ∂(ringTime.prod ν), 0 ≤ ringResolvedTwistRatio w q :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  have hI (k : ℕ) (_ : k ≤ n) :
      Integrable (fun q => ringResolvedTwistWeight l w q*(ringResolvedTwistRatio w q)^(k+1))
        (ringTime.prod ν) := by
    simp_rw [ring_resolved_actual_power]
    exact ring_resolved_moments_integrable ν l δ C hδ hl w (k+1) hw hν
  have H := ring_filter_moment_remainder (ringTime.prod ν) (ringResolvedTwistRatio w)
    (ringResolvedTwistWeight l w) r hr n hm hW hR hI
  have hn (q : ℝ × ResolvedPair) :
      ‖ringResolvedMoment l w (n+1) q‖ = ringResolvedMoment l w (n+1) q :=
    Real.norm_of_nonneg (ring_physical_twist_moment_nonneg _ _ _ _ _ _ _)
  simp_rw [ring_resolved_actual_power] at H
  simpa only [ringResolvedTwistResponse, hn] using H

#print axioms ring_resolved_actual_filter
#print axioms ring_resolved_actual_power
#print axioms ring_resolved_actual_twist_finite_expansion
end SAQG.Full.Dynamics
