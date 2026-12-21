import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-! Extending strong Cauchy convergence from a dense range under a
uniform contraction bound. Used after the actual scalar cutoff estimate
has been instantiated in the functional calculus. -/
namespace SAQG.Release.L2StrongCutoffLimit
open Filter Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem cauchy_of_dense_contractions (U : ℕ→H→L[ℂ]H)
    (hU : ∀ n, ‖U n‖≤1) {s : Set H} (hd : Dense s)
    (hC : ∀ x∈s, CauchySeq (fun n => U n x)) (x : H) :
    CauchySeq (fun n => U n x) := by
  refine Metric.cauchySeq_iff.2 ?_
  intro ε hε
  obtain ⟨y,hy,hs⟩ := Metric.dense_iff.1 hd x (ε/3) (by positivity)
  have hdxy : dist y x<ε/3 := hy
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.1 (hC y hs) (ε/3) (by positivity)
  refine ⟨N,fun m hm n hn=>?_⟩
  have hc (k : ℕ) (u v : H) : dist (U k u) (U k v) ≤ dist u v := by
    rw [dist_eq_norm,dist_eq_norm,←(U k).map_sub]
    exact ((U k).le_opNorm _).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hU k) (norm_nonneg (u-v)))
  have hTriangle := (dist_triangle (U m x) (U m y) (U n x)).trans
    (add_le_add_right (dist_triangle (U m y) (U n y) (U n x)) _)
  have h₁ := hc m x y
  rw [dist_comm x y] at h₁
  have h₂ := hc n y x
  linarith [hN m hm n hn]

theorem strong_limit_of_dense_contractions [CompleteSpace H] (U : ℕ→H→L[ℂ]H)
    (hU : ∀ n, ‖U n‖≤1) {s : Set H} (hd : Dense s)
    (hC : ∀ x∈s, CauchySeq (fun n => U n x)) :
    ∀ x, ∃ y, Tendsto (fun n => U n x) atTop (𝓝 y) :=
  fun x => cauchySeq_tendsto_of_complete (cauchy_of_dense_contractions U hU hd hC x)

#print axioms strong_limit_of_dense_contractions
end SAQG.Release.L2StrongCutoffLimit
