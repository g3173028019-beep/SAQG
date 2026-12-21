import Gravity.MaterialLiteralFShiftCompact

/-! Exact actual latitude-path compact metric. The varying registered
latitude is in the physical offset11; all other coordinates are the
genuine nonlinear quiet source curves. -/
open Matrix Set
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1350000

def latitudeZero (q : FShiftJet) : FShiftJet := ⟨q.t,q.x,q.z,q.y,0⟩
def latitudePoint (p : ChartParameters) (q : FShiftJet) : MovingInput :=
  ((q.t,q.x,q.z,q.y),literalLatitudeOffsets q.h)

theorem latitude_line_is_affine (p : ChartParameters) (q v : FShiftJet) (s : ℝ) :
    latitudePoint p (fShiftLine q v s)=straight (latitudePoint p q) (latitudePoint p v) s := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [latitudePoint,literalLatitudeOffsets,fShiftLine,straight]

private theorem literal_zero_f_shift (p : ChartParameters) : literalFShiftOffsets p 0=0 := by
  funext i
  fin_cases i <;> simp [literalFShiftOffsets]

theorem latitude_actual_reference_operator (p : ChartParameters) (q : FShiftJet) :
    let j := fShiftCompactCoordinates p (latitudeZero q)
    movingU p (latitudePoint p q)=referenceCompact p.κ p.k j.1 j.2.1 j.2.2 (p.θ+q.h) 0 := by
  dsimp only
  change movingU p ((q.t,q.x,q.z,q.y),literalLatitudeOffsets q.h)=_
  rw [(exact_literal_latitude_shift p (q.t,q.x,q.z,q.y) q.h).2,
    ←literal_zero_f_shift {p with θ := p.θ+q.h}]
  have h := (exact_literal_f_shift {p with θ := p.θ+q.h} q.t q.x q.z q.y 0).2
  simpa [literalFShiftCompact,fShiftCompactCoordinates,latitudeZero] using h

private theorem latitude_inverse_same (p : ChartParameters) (q : FShiftJet) :
    movingInv p (latitudePoint p q)=
      movingInv {p with θ := p.θ+q.h} (literalFShiftPoint {p with θ := p.θ+q.h} (latitudeZero q)) := by
  let r := {p with θ := p.θ+q.h}
  let Q := latitudePoint p q
  let V := literalFShiftPoint r (latitudeZero q)
  have h : movingU p Q=movingU r V := by
    change movingU p ((q.t,q.x,q.z,q.y),literalLatitudeOffsets q.h)=
      movingU r ((q.t,q.x,q.z,q.y),literalFShiftOffsets r 0)
    rw [literal_zero_f_shift]
    exact (exact_literal_latitude_shift p (q.t,q.x,q.z,q.y) q.h).2
  have hL := moving_actual_inverse p Q
  have hR := mul_eq_one_comm.mp (moving_actual_inverse r V)
  calc
    movingInv p Q=movingInv p Q*1 := (Matrix.mul_one _).symm
    _=movingInv p Q*(movingU r V*movingInv r V) := by rw [hR]
    _=movingInv p Q*(movingU p Q*movingInv r V) := by rw [h]
    _=movingInv r V := by rw [←Matrix.mul_assoc,hL,Matrix.one_mul]

private theorem latitude_true_inverse (p : ChartParameters) (q : FShiftJet) :
    let j := fShiftCompactCoordinates p (latitudeZero q)
    movingInv p (latitudePoint p q)=
      GInv (p.k*j.2.2) (p.θ+q.h) (p.k*j.2.2)*E (T0 p.κ) (-j.2.1)*P0Inverse j.1 := by
  rw [latitude_inverse_same]
  let Q := literalFShiftPoint {p with θ := p.θ+q.h} (latitudeZero q)
  let j := fShiftCompactCoordinates p (latitudeZero q)
  have h0 : offOffset Q=0 := by simp [Q,literalFShiftPoint,literal_zero_f_shift,latitudeZero,offOffset]
  change movingInv {p with θ := p.θ+q.h} Q=_
  unfold movingInv
  rw [h0]
  simp [movingCompactInv,Q,fShiftCompactCoordinates,literalFShiftPoint,literal_zero_f_shift,
    latitudeZero,cy,cx,cz,centralSource,axialSource,Matrix.mul_assoc,E]

private theorem norm_cycle (κ : ℝ) (A B : M3) : normSq κ (A*B)=normSq κ (B*A) := by
  unfold normSq pair
  rw [show (A*B)*(A*B)=A*(B*(A*B)) by simp [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm A (B*(A*B))]
  congr 2
  simp only [Matrix.mul_assoc]

theorem latitude_actual_compact_norm
    (p : ChartParameters) (q v : FShiftJet) (R : ℝ)
    (hκ : 0<p.κ) (hd : p.d≠0) (hR : 0<R) (hq : q.x∈Ioo (-R) R)
    (hB : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2)
    (hF : AnalyticAt ℝ (movingU p) (latitudePoint p q)) :
    let k := fShiftCompactRates p (latitudeZero q) (latitudeZero v)
    normSq p.κ (lieRate (movingU p) (movingInv p) (latitudePoint p v) (latitudePoint p q))=
      (3*p.κ/2)*k.1^2+k.2.1^2+p.κ*p.k^2*(1+Real.cos (p.θ+q.h))*k.2.2^2+(p.κ/2)*v.h^2 := by
  dsimp only
  let j := fShiftCompactCoordinates p (latitudeZero q)
  let k := fShiftCompactRates p (latitudeZero q) (latitudeZero v)
  let Q := latitudePoint p q
  let V := latitudePoint p v
  let W (s : ℝ) := fShiftCompactCoordinates p (fShiftLine (latitudeZero q) (latitudeZero v) s)
  let Θ (s : ℝ) := p.θ+(fShiftLine q v s).h
  let L (s : ℝ) := referenceCompact p.κ p.k (W s).1 (W s).2.1 (W s).2.2 (Θ s) 0
  have hW : HasDerivAt W k 0 :=
    physical_f_shift_compact_first_rates p (latitudeZero q) (latitudeZero v) R hd hR hq hB
  have h1 : HasDerivAt (fun s => (W s).1) k.1 0 := by simpa using hW.hasFDerivAt.fst.hasDerivAt
  have h2 : HasDerivAt (fun s => (W s).2.1) k.2.1 0 := by simpa using hW.hasFDerivAt.snd.fst.hasDerivAt
  have h3 : HasDerivAt (fun s => (W s).2.2) k.2.2 0 := by simpa using hW.hasFDerivAt.snd.snd.hasDerivAt
  have hΘ : HasDerivAt Θ v.h 0 := (quiet_native_affine_rate q.h v.h).const_add p.θ
  have hw0 : W 0=j := by simp [W,j,fShiftLine,latitudeZero]
  have hΘ0 : Θ 0=p.θ+q.h := by simp [Θ,fShiftLine]
  have hM := exact_nonlinear_block_first_jet_metric p.κ p.k hκ
    (fun s => (W s).1) (fun s => (W s).2.1) (fun s => (W s).2.2) Θ k.1 k.2.1 k.2.2 v.h
    h1 h2 h3 hΘ
  dsimp only at hM
  change normSq p.κ (referenceRotatedLeft p.κ p.k (W 0).1 (W 0).2.1 (W 0).2.2
    (Θ 0) 0 (opVelocity L 0))=_ at hM
  rw [hw0,hΘ0] at hM
  have hpath : (fun s => movingU p (straight Q V s))=L := by
    funext s
    rw [←latitude_line_is_affine p q v,latitude_actual_reference_operator]
    have he : latitudeZero (fShiftLine q v s)=fShiftLine (latitudeZero q) (latitudeZero v) s := by
      simp [latitudeZero,fShiftLine]
    dsimp only [L,W,Θ]
    rw [he]
  have hdU := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv Q V) (by simp [Q,straight])
  have hD : opVelocity (fun s => movingU p (straight Q V s)) 0=fderiv ℝ (movingU p) Q V := hdU.deriv
  rw [hpath] at hD
  change normSq p.κ (movingInv p Q*fderiv ℝ (movingU p) Q V)=_
  have hI := latitude_true_inverse p q
  dsimp only at hI
  rw [←hD,hI]
  have hE : normSq p.κ
      (GInv (p.k*j.2.2) (p.θ+q.h) (p.k*j.2.2)*E (T0 p.κ) (-j.2.1)*P0Inverse j.1*opVelocity L 0)=
    normSq p.κ (referenceRotatedLeft p.κ p.k j.1 j.2.1 j.2.2 (p.θ+q.h) 0 (opVelocity L 0)) := by
    unfold referenceRotatedLeft
    simp only [add_zero,sub_zero]
    have h := norm_cycle p.κ (GInv (p.k*j.2.2) (p.θ+q.h) (p.k*j.2.2))
      (E (T0 p.κ) (-j.2.1)*P0Inverse j.1*opVelocity L 0)
    simpa only [Matrix.mul_assoc] using h
  rw [hE]
  exact hM

#print axioms latitude_actual_reference_operator
#print axioms latitude_actual_compact_norm
end
end SAQG.Sections.Gravity.MaterialGramConnection

