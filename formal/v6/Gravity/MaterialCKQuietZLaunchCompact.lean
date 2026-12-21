
import Gravity.MaterialCKQuietZLaunchRing
import Gravity.MaterialCKReferenceOpenGate
import Gravity.MaterialCKParameterCircleTopology

/-! The original z Cauchy data, derived on a uniform compact fundamental
angle interval, and their exact physical affine return. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Matrix Filter Set Metric
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.MaterialInitialVelocity
open SAQG.Sections.Gravity.MaterialExterior

attribute [local irreducible] targetPair actualChartVelocity movingLaboratory movingU movingInv movingActualMark
set_option backward.isDefEq.respectTransparency true

theorem original_actual_quiet_z_source_rate_deck (ref : Reference) (hp : SourceRange ref)
    (n : ℕ) (hn : n≠0) (y δ : ℝ) :
    originalQuietZHarmonicCauchyRate ref n (y+2*Real.pi,δ)=
      registeredDeckRate (originalQuietZHarmonicCauchyRate ref n (y,δ)) := by
  let c := physicalQuietParams ref ref.η
  let j := chosenQuietCompletionJet y
  let jd := chosenQuietCompletionJet (y+2*Real.pi)
  let N := quietPhysicalSeed ref 2 y
  have R := (original_actual_quiet_z_completed_rank ref hp y).1
  have F := original_actual_quiet_z_source_field_and_mark ref hp y
  have FD := original_actual_quiet_z_source_field_and_mark ref hp (y+2*Real.pi)
  have je : jd=registeredCKLowerJet j := original_quiet_completion_fill_deck y
  have ne : quietPhysicalSeed ref 2 (y+2*Real.pi)=physicalDeckTangent N :=
    original_quiet_source_three_seeds_literal_deck ref 2 y
  change AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c) jd.point ∧
    AnalyticAt ℝ (movingActualMark c) (jd.point,jd.spatialRate 2) at FD
  rw [je] at FD
  have Dr : (offsetDecodedMatrix c j.point).det≠0 :=
    quiet_actual_decoder_nondegenerate c (materialRingPoint y) hp.κpos hp.k_ne hp.θpos hp.θπ
      (by simpa [cx,materialRingPoint,QuietMaterialReference.S] using (show 0<c.S0^2-c.d^2 from hp.radius)) F.1
  have Dd : (offsetDecodedMatrix c (registeredDeck j.point)).det≠0 := by
    have D := quiet_actual_decoder_nondegenerate c (materialRingPoint (y+2*Real.pi))
      hp.κpos hp.k_ne hp.θpos hp.θπ
      (by simpa [cx,materialRingPoint,QuietMaterialReference.S] using (show 0<c.S0^2-c.d^2 from hp.radius))
      (show AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c) jd.point from
        je.symm ▸ FD.1)
    change (offsetDecodedMatrix c jd.point).det≠0 at D
    rw [je] at D
    exact D
  have deck : DeckLowerAdmissibility c j :=
    (original_actual_three_stages_local_deck_admissibility c j F.1 FD.1 F.2 FD.2 Dr Dd).1
  unfold originalQuietZHarmonicCauchyRate
  change originalZLaunchVelocity c jd (quietPhysicalSeed ref 2 (y+2*Real.pi))
    (sourceZLaunch n δ (y+2*Real.pi)) (-(δ*Real.cos (n*(y+2*Real.pi)))) 1 =
    registeredDeckRate (originalZLaunchVelocity c j N (sourceZLaunch n δ y)
      (-(δ*Real.cos (n*y))) 1)
  rw [je,ne,←(original_actual_source_launch_derivatives n hn δ 0 0 0 (y+2*Real.pi)).1.deriv,
    ←(original_actual_source_launch_derivatives n hn δ 0 0 0 y).1.deriv]
  exact original_actual_z_source_launch_returns c j N n hn δ y 1 deck R

theorem original_quiet_z_harmonic_launch_uniform_fundamental (ref : Reference) (hp : SourceRange ref)
    (n : ℕ) (hn : n≠0) :
    ∃ r>0, ∀ y∈Icc (0:ℝ) (2*Real.pi), ∀ δ : ℝ, |δ|<r →
      let c := physicalQuietParams ref ref.η
      let j := chosenQuietCompletionJet y
      let u := originalQuietZHarmonicCauchyRate ref n (y,δ)
      AnalyticAt ℝ (originalQuietZHarmonicCauchyRate ref n) (y,δ) ∧
      targetPair c.κ (actualChartVelocity c j.point u) (actualChartVelocity c j.point u)=1 ∧
      zLaunchLinearRows c j u=![0,0,sourceZLaunch n δ y,-deriv (sourceZLaunch n δ) y] := by
  let R (a : ℝ×ℝ) : Prop :=
    let c := physicalQuietParams ref ref.η
    let j := chosenQuietCompletionJet a.1
    let u := originalQuietZHarmonicCauchyRate ref n a
    AnalyticAt ℝ (originalQuietZHarmonicCauchyRate ref n) a ∧
    targetPair c.κ (actualChartVelocity c j.point u) (actualChartVelocity c j.point u)=1 ∧
    zLaunchLinearRows c j u=![0,0,sourceZLaunch n a.2 a.1,-deriv (sourceZLaunch n a.2) a.1]
  let V := Prod.swap ⁻¹' interior {a | R a}
  have O : IsOpen V := isOpen_interior.preimage continuous_swap
  have H : ({0}:Set ℝ) ×ˢ Icc (0:ℝ) (2*Real.pi) ⊆ V := by
    rintro ⟨δ,y⟩ ⟨hδ,_⟩
    have E : δ=0 := hδ
    subst δ
    have j := original_actual_quiet_z_harmonic_preparation ref hp n hn y
    exact mem_interior_iff_mem_nhds.mpr (j.1.eventually_analyticAt.and j.2)
  obtain ⟨r,hr,h⟩ := ParameterCircle.uniform_open_gate_over_fundamental_circle O H
  refine ⟨r,hr,?_⟩
  intro y hy δ hδ
  have M : (δ,y)∈ball (0:ℝ) r ×ˢ Icc (0:ℝ) (2*Real.pi) :=
    ⟨by simpa only [mem_ball,Real.dist_0_eq_abs] using hδ,hy⟩
  exact interior_subset (h M)


theorem original_quiet_z_harmonic_rate_at_zero (ref : Reference) (hp : SourceRange ref)
    (n : ℕ) (y : ℝ) :
    originalQuietZHarmonicCauchyRate ref n (y,0)=(chosenQuietCompletionJet y).spatialRate 0 := by
  let c := physicalQuietParams ref ref.η
  let j := chosenQuietCompletionJet y
  let N := quietPhysicalSeed ref 2 y
  have rank := (original_actual_quiet_z_completed_rank ref hp y).1
  have B : targetPair c.κ (actualChartVelocity c j.point (j.spatialRate 0))
      (actualChartVelocity c j.point (j.spatialRate 0))=1 :=
    (original_quiet_z_launch_geometric_baseline ref hp y).1
  have Q := (original_z_launch_quiet_root_is_regular c j N rank).2.2
  rw [B] at Q
  change originalZLaunchVelocity c j N (sourceZLaunch n 0 y) (-(0 * Real.cos (n*y))) 1=j.spatialRate 0
  simpa only [sourceZLaunch,zero_mul,zero_div,neg_zero] using Q

#print axioms original_quiet_z_harmonic_rate_at_zero

#print axioms original_actual_quiet_z_source_rate_deck
#print axioms original_quiet_z_harmonic_launch_uniform_fundamental
end SAQG.Sections.Gravity.MaterialGramConnection

