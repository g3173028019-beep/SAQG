import Gravity.MaterialLiteralFShiftRates
import Gravity.MaterialLiteralBlockFirstJet

/-! Pullback of the true compact first-jet norm through the exact
nonlinear f-shift microgeometry family. -/
open Matrix Set
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1300000

private theorem f_shift_norm_trace_cycle (κ : ℝ) (A B : M3) :
    normSq κ (A*B)=normSq κ (B*A) := by
  unfold normSq pair
  rw [show (A*B)*(A*B)=A*(B*(A*B)) by simp [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm A (B*(A*B))]
  congr 2
  simp only [Matrix.mul_assoc]

private theorem literal_f_shift_inv_components (p : ChartParameters) (q : FShiftJet) :
    let j := fShiftCompactCoordinates p q
    movingInv p (literalFShiftPoint p q)=
      GInv (p.k*j.2.2) p.θ (p.k*j.2.2)*E (T0 p.κ) (-j.2.1)*P0Inverse q.y := by
  dsimp only
  let Q := literalFShiftPoint p q
  have hO : offOffset Q=0 := by simp [Q,literalFShiftPoint,literalFShiftOffsets,offOffset]
  have hc : centralSource p Q+Q.2 9=(fShiftCompactCoordinates p q).2.1 := by
    simp [Q,literalFShiftPoint,literalFShiftOffsets,centralSource,cx,fShiftCompactCoordinates]
    ring
  have hz : axialSource p Q+Q.2 10=(fShiftCompactCoordinates p q).2.2 := by
    simp [Q,literalFShiftPoint,literalFShiftOffsets,axialSource,cx,cz,fShiftCompactCoordinates]
    ring
  change movingInv p Q=_
  unfold movingInv
  rw [hO,hc,hz]
  simp [movingCompactInv,Q,literalFShiftPoint,literalFShiftOffsets,cy,Matrix.mul_assoc,E]

theorem actual_literal_f_shift_compact_norm (p : ChartParameters) (q v : FShiftJet)
    (R : ℝ) (hκ : 0<p.κ) (hd : p.d≠0) (hR : 0<R) (hq : q.x∈Ioo (-R) R)
    (hB : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2)
    (hF : AnalyticAt ℝ (movingU p) (literalFShiftPoint p q)) :
    let k := fShiftCompactRates p q v
    normSq p.κ (lieRate (movingU p) (movingInv p) (literalFShiftPoint p v)
      (literalFShiftPoint p q)) =
      (3*p.κ/2)*k.1^2+k.2.1^2+p.κ*p.k^2*(1+Real.cos p.θ)*k.2.2^2 := by
  dsimp only
  let j := fShiftCompactCoordinates p q
  let k := fShiftCompactRates p q v
  let Q := literalFShiftPoint p q
  let V := literalFShiftPoint p v
  let w (s : ℝ) := fShiftCompactCoordinates p (fShiftLine q v s)
  let L (s : ℝ) := referenceCompact p.κ p.k (w s).1 (w s).2.1 (w s).2.2 p.θ 0
  have H := physical_f_shift_compact_first_rates p q v R hd hR hq hB
  have H' : HasDerivAt w k 0 := H
  have h1 : HasDerivAt (fun s => (w s).1) k.1 0 := by simpa using H'.hasFDerivAt.fst.hasDerivAt
  have h2 : HasDerivAt (fun s => (w s).2.1) k.2.1 0 := by simpa using H'.hasFDerivAt.snd.fst.hasDerivAt
  have h3 : HasDerivAt (fun s => (w s).2.2) k.2.2 0 := by simpa using H'.hasFDerivAt.snd.snd.hasDerivAt
  have hM := exact_nonlinear_block_first_jet_metric p.κ p.k hκ (fun s => (w s).1)
    (fun s => (w s).2.1) (fun s => (w s).2.2) (fun _ => p.θ)
    k.1 k.2.1 k.2.2 0 h1 h2 h3 (hasDerivAt_const 0 p.θ)
  have h0 : w 0=j := by simp [w,j,fShiftLine]
  dsimp only at hM
  have hM' : normSq p.κ (referenceRotatedLeft p.κ p.k j.1 j.2.1 j.2.2 p.θ 0 (opVelocity L 0))=
      (3*p.κ/2)*k.1^2+k.2.1^2+p.κ*p.k^2*(1+Real.cos p.θ)*k.2.2^2 := by
    change normSq p.κ (referenceRotatedLeft p.κ p.k (w 0).1 (w 0).2.1 (w 0).2.2 p.θ 0
      (opVelocity L 0))=_ at hM
    rw [h0] at hM
    simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] using hM
  have hpath : (fun s => movingU p (straight Q V s))=L := by
    funext s
    rw [← literal_f_shift_line_is_affine p q v]
    exact (exact_literal_f_shift p (fShiftLine q v s).t (fShiftLine q v s).x
      (fShiftLine q v s).z (fShiftLine q v s).y (fShiftLine q v s).h).2
  have hp := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv Q V) (by simp [straight,Q])
  have hh : opVelocity (fun s => movingU p (straight Q V s)) 0=fderiv ℝ (movingU p) Q V := hp.deriv
  rw [hpath] at hh
  have hI := literal_f_shift_inv_components p q
  dsimp only at hI
  change normSq p.κ (movingInv p Q*fderiv ℝ (movingU p) Q V)=_
  rw [←hh,hI]
  have hP : j.1=q.y := rfl
  have hE : normSq p.κ
      (GInv (p.k*j.2.2) p.θ (p.k*j.2.2)*E (T0 p.κ) (-j.2.1)*P0Inverse q.y*opVelocity L 0)=
    normSq p.κ (referenceRotatedLeft p.κ p.k j.1 j.2.1 j.2.2 p.θ 0 (opVelocity L 0)) := by
    rw [referenceRotatedLeft,hP]
    simp only [add_zero,sub_zero]
    have hC := f_shift_norm_trace_cycle p.κ (GInv (p.k*j.2.2) p.θ (p.k*j.2.2))
      (E (T0 p.κ) (-j.2.1)*P0Inverse q.y*opVelocity L 0)
    simpa only [Matrix.mul_assoc] using hC
  rw [hE]
  exact hM'

#print axioms actual_literal_f_shift_compact_norm
end
end SAQG.Sections.Gravity.MaterialGramConnection

