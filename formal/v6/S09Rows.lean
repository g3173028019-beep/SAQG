import S09Gram
import Gravity.MaterialCKTemporalJoint

/-! The undriven static product. The two prescribed readings are their
quiet values. The registered harmonic increment is handled separately. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

open SAQG.Sections.Gravity.MaterialGramProjection
open SAQG.Quantum.MaterialRankClosure (Reference)
def quiet : CKForcing := ⟨0,fun _=>0,fun _ _=>0,fun _ _=>0,0,0,0⟩

theorem vanishes_zero : Vanishes (fun _ => 0) := ⟨rfl,hasDerivAt_const _ _⟩

theorem vanishes_sub (f g : ℝ → ℝ) (hf : Vanishes f) (hg : Vanishes g) :
    Vanishes (fun e => f e - g e) := by
  refine ⟨by change f 0 - g 0 = 0; rw [hf.1,hg.1,sub_zero], ?_⟩
  have H := hf.2.fun_sub hg.2
  rw [sub_zero] at H
  exact H

namespace Launch
variable {p : ChartParameters} (b : Launch p)
def u (e : ℝ) : FieldOffsets := b.speed e • Pi.single 2 1

theorem uOff (e : ℝ) : offsetDirection (b.u e) = b.speed e • width := by
  change offsetInclusion (b.speed e • Pi.single 2 1) = _
  rw [map_smul]
  rfl

theorem decodes (e : ℝ) : actualChartVelocity p b.q (offsetDirection (b.u e)) = b.candidate e := by
  change vel p b.q (offsetDirection (b.u e)) = _
  rw [uOff,map_smul,width_vel p b.a0 b.norm b.x b.hF]
  rfl

theorem timePair :
    Vanishes (fun e => targetPair p.κ (b.candidate e) (b.V e)) := by
  have A := b.speedDeriv.smul_const (N p b.q)
  have c : HasDerivAt b.candidate ((-(2 * Real.sinh p.η * b.a)) • N p b.q) 0 := A
  have z : targetPair p.κ (N p b.q) (b.V 0) = 0 := by
    rw [V,b.v0,targetPair_symm,(arc_velocity p b.q b.phase T).1,time_no_width]
  constructor
  · dsimp only
    rw [candidate,pairL,z,mul_zero]
  · have D := pair_deriv p.κ c b.vDeriv
    rw [pairL,z,mul_zero,zero_add,show b.candidate 0 = b.speed 0 • N p b.q from rfl,
      pairL,targetPair_symm,(arc_velocity p b.q b.phase b.d).1,b.dW,mul_zero] at D
    exact D

theorem lowerGram (k : Fin (4+6)) :
    Vanishes (fun e => lowerGramRight p (b.jet e) quiet k -
      lowerGramLeft p (b.jet e) (b.candidate e) k) := by
  induction k using Fin.addCases (m:=4) (n:=6) with
  | left i =>
    simp only [lowerGramRight,lowerGramLeft,Fin.addCases_left]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero,quiet,zero_div]
      exact vanishes_sub _ _ vanishes_zero b.timePair
    | succ i =>
      have h (e : ℝ) : targetPair p.κ (b.candidate e) (b.S i) = 0 := by
        rw [candidate,pairL,targetPair_symm,S,(arc_velocity p b.q b.phase _).1,b.noWidth,mul_zero]
      change Vanishes (fun e => 0 - targetPair p.κ (b.candidate e) (b.S i))
      simp only [h,sub_zero]; exact vanishes_zero
  | right i =>
    simp only [lowerGramRight,lowerGramLeft,Fin.addCases_right,quiet,zero_add,sub_zero]
    exact b.gram (threeSpatialPairs i).1 (threeSpatialPairs i).2

theorem all_rows (W : Tangent) (hw : targetPair p.κ (N p b.q) W=0)
    (hD : (offsetDecodedMatrix p b.q).det ≠ 0) (k : Fin 13) :
    Vanishes (fun e => analyticCKRHS p (b.jet e) quiet k -
      (analyticCKMatrix p (b.jet e) W *ᵥ b.u e) k) := by
  have E (e : ℝ) (i : Fin 13) :
      (analyticCKMatrix p (b.jet e) W *ᵥ b.u e) i =
      Fin.addCases (m:=10) (n:=3) (lowerGramLeft p (b.jet e) (b.candidate e))
        ![covectorP (movingActualMark p) (b.q,b.s 2) (offsetDirection (b.u e)),
          localJetQ (movingActualMark p) (b.jet e).angular (offsetDirection (b.u e)),
          targetPair p.κ (b.candidate e) W] i := by
    rw [← actual_CK_matrix_represents_readout,LinearMap.toMatrix'_mulVec,actual_CK_map_entries]
    rw [← b.decodes]
    rfl
  simp_rw [E]
  induction k using Fin.addCases (m:=10) (n:=3) with
  | left i =>
    simp only [analyticCKRHS,Fin.addCases_left]
    exact b.lowerGram i
  | right i =>
    simp only [analyticCKRHS,Fin.addCases_right,quiet,b.uOff,map_smul,widthP p b.a0 b.norm,
      widthQ p b.a0 b.norm,smul_zero]
    have h (e : ℝ) : targetPair p.κ (b.candidate e) W=0 := by
      rw [candidate,pairL,hw,mul_zero]
    fin_cases i
    · exact vanishes_sub _ _ vanishes_zero vanishes_zero
    · have H := actual_remainder_first_jet p b.a0 b.norm b.x b.hF hD b.phase
        (b.s 2) b.d (b.dm 2) (b.quietSpace 2) b.dW (b.dmW 2) b.v0 (b.m0 2) b.dv (b.dmi 2)
      exact vanishes_sub _ _ (vanishes_sub _ _ (show Vanishes (fun _ => -(0:ℝ)) by
        rw [neg_zero]; exact vanishes_zero) H) vanishes_zero
    · change Vanishes (fun e => 0 - targetPair p.κ (b.candidate e) W)
      simp only [h,sub_zero]; exact vanishes_zero

#print axioms all_rows
end Launch
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
