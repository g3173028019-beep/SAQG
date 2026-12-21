import Gravity.QuietAnalyticChart
import Quantum.CompactBody

/-! Exact first-jet composition for the original unperturbed/latitude
block chart, allowing the actual nonlinear meridian parameter curves
rather than falsely replacing the source curves by affine ones. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
noncomputable section
set_option maxHeartbeats 1100000
local instance (priority := 2500) quietLaunchBlockNormedAdd : NormedAddCommGroup M3 := Matrix.linftyOpNormedAddCommGroup
local instance (priority := 2500) quietLaunchBlockNormedSpace : NormedSpace ℝ M3 := Matrix.linftyOpNormedSpace

private abbrev ReferenceBlockInput := ℝ×ℝ×ℝ×ℝ
private def reference_compact_args (κ k : ℝ) (a : ReferenceBlockInput) : M3 :=
  referenceCompact κ k a.1 a.2.1 a.2.2.1 a.2.2.2 0

private theorem reference_compact_args_analytic (κ k : ℝ) (q : ReferenceBlockInput) :
    AnalyticAt ℝ (reference_compact_args κ k) q := by
  have hY : AnalyticAt ℝ (fun w : ReferenceBlockInput => w.1) q := analyticAt_fst
  have hZ : AnalyticAt ℝ (fun w : ReferenceBlockInput => w.2.1) q := analyticAt_fst.comp analyticAt_snd
  have hz : AnalyticAt ℝ (fun w : ReferenceBlockInput => w.2.2.1) q :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hθ : AnalyticAt ℝ (fun w : ReferenceBlockInput => w.2.2.2) q :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  have h := registered_compact_analytic κ k hY
    (analyticAt_const : AnalyticAt ℝ (fun _ : ReferenceBlockInput => (0:M3)) q)
    hZ hz hθ (analyticAt_const (v:=0))
  have he : reference_compact_args κ k=fun a =>
      movingRegisteredCompact κ k a.1 0 a.2.1 a.2.2.1 a.2.2.2 0 := by
    funext a
    simp [reference_compact_args,movingRegisteredCompact,referenceCompact]
  rw [he]
  exact h

theorem exact_nonlinear_block_first_jet_metric
    (κ k : ℝ) (hκ : 0<κ) (Y Z z Θ : ℝ→ℝ) (dy dZ dz dθ : ℝ)
    (hY : HasDerivAt Y dy 0) (hZ : HasDerivAt Z dZ 0)
    (hz : HasDerivAt z dz 0) (hθ : HasDerivAt Θ dθ 0) :
    let U (s : ℝ) := referenceCompact κ k (Y s) (Z s) (z s) (Θ s) 0
    normSq κ (referenceRotatedLeft κ k (Y 0) (Z 0) (z 0) (Θ 0) 0 (opVelocity U 0)) =
      (3*κ/2)*dy^2+dZ^2+κ*k^2*(1+Real.cos (Θ 0))*dz^2+(κ/2)*dθ^2 := by
  dsimp only
  let q : ReferenceBlockInput := (Y 0,Z 0,z 0,Θ 0)
  let v : ReferenceBlockInput := (dy,dZ,dz,dθ)
  let A (s : ℝ) : ReferenceBlockInput := (Y s,Z s,z s,Θ s)
  let L (s : ℝ) : ReferenceBlockInput :=
    (Y 0+dy*s,Z 0+dZ*s,z 0+dz*s,Θ 0+dθ*s)
  have hA : HasDerivAt A v 0 := hY.prodMk (hZ.prodMk (hz.prodMk hθ))
  have hL : HasDerivAt L v 0 := by
    have h (a b : ℝ) : HasDerivAt (fun s : ℝ => a+b*s) b 0 :=
      by simpa using ((hasDerivAt_id (0:ℝ)).const_mul b).const_add a
    exact (h (Y 0) dy).prodMk ((h (Z 0) dZ).prodMk ((h (z 0) dz).prodMk (h (Θ 0) dθ)))
  have hQ := (reference_compact_args_analytic κ k q).differentiableAt.hasFDerivAt
  have h1 := hQ.comp_hasDerivAt_of_eq 0 hA (rfl : q=A 0)
  have h2 := hQ.comp_hasDerivAt_of_eq 0 hL (by simp [q,L])
  have hE :
      opVelocity (fun s => referenceCompact κ k (Y s) (Z s) (z s) (Θ s) 0) 0=
        opVelocity (fun s => referenceCompact κ k (Y 0+dy*s) (Z 0+dZ*s) (z 0+dz*s) (Θ 0+dθ*s) (0+0*s)) 0 := by
    have hh : opVelocity (reference_compact_args κ k ∘ A) 0=
        opVelocity (reference_compact_args κ k ∘ L) 0 := h1.deriv.trans h2.deriv.symm
    have heA : reference_compact_args κ k ∘ A =
        fun s => referenceCompact κ k (Y s) (Z s) (z s) (Θ s) 0 := rfl
    have heL : reference_compact_args κ k ∘ L =
        fun s => referenceCompact κ k (Y 0+dy*s) (Z 0+dZ*s) (z 0+dz*s) (Θ 0+dθ*s) (0+0*s) := by
      funext s
      simp [reference_compact_args,L]
    rw [heA,heL] at hh
    exact hh
  rw [hE]
  have h := actual_combined_reference_line κ k (Y 0) (Z 0) (z 0) (Θ 0) 0 dy dZ dz dθ 0 hκ
  dsimp only at h
  simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] using h

#print axioms exact_nonlinear_block_first_jet_metric
end
end SAQG.Sections.Gravity.MaterialGramConnection

