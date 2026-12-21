import Foundation.CutFaceSewing
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order

/-! Pointwise independent diagonal connection tests at a finite
junction. The tested source is derived from the previously checked
local face density; any endpoint contribution is an explicitly
supplied covector, not silently inferred from common-cut data.
The test enforces a finite local source equation, not its propagation. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ComplexConjugate ComplexOrder
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def su3SourceSpace : Submodule ℝ Mat3 where
  carrier := { Q | star Q = -Q ∧ Q.trace = 0 }
  zero_mem' := by simp
  add_mem' {P Q} hP hQ := by
    change (star P = -P ∧ P.trace = 0) at hP
    change (star Q = -Q ∧ Q.trace = 0) at hQ
    change star (P+Q) = -(P+Q) ∧ (P+Q).trace = 0
    simp [star_add,Matrix.trace_add,hP.1,hP.2,hQ.1,hQ.2] <;> abel
  smul_mem' c Q hQ := by
    change (star Q = -Q ∧ Q.trace = 0) at hQ
    change star (c • Q) = -(c • Q) ∧ (c • Q).trace = 0
    simp [star_smul,Matrix.trace_smul,hQ.1,hQ.2]

theorem su3SourceSpace_ad (U : SmoothSU3 E) (x : E) {Q : Mat3} (hQ : Q ∈ su3SourceSpace) :
    vectorAd U x Q ∈ su3SourceSpace := by
  change star Q = -Q ∧ Q.trace = 0 at hQ
  change star (vectorAd U x Q) = - vectorAd U x Q ∧ (vectorAd U x Q).trace = 0
  rw [vectorAd_star,hQ.1,vectorAd_neg,vectorAd_trace,hQ.2]
  exact ⟨rfl,rfl⟩

theorem current_mem_su3SourceSpace (U : SmoothSU3 E) (x a : E) :
    current U x a ∈ su3SourceSpace := ⟨current_skewHermitian U x a,current_trace_zero U x a⟩

theorem connection_mem_su3SourceSpace (A : SpecialUnitaryConnection E) (x a : E) :
    A.chart x a ∈ su3SourceSpace := ⟨A.skew x a,A.traceless x a⟩

theorem covariantCurrent_mem_su3SourceSpace (U : SmoothSU3 E) (A : SpecialUnitaryConnection E) (x a : E) :
    covariantCurrent A.chart U x a ∈ su3SourceSpace := by
  rw [covariantCurrent_split]
  have h : invField U x * A.chart x a * U.field x =
      vectorAd (inverseGauge U) x (A.chart x a) := by
    unfold vectorAd
    rw [inverseGauge_invField]
    rfl
  rw [h]
  exact su3SourceSpace.sub_mem
    (su3SourceSpace.add_mem (current_mem_su3SourceSpace U x a)
      (su3SourceSpace_ad (inverseGauge U) x (connection_mem_su3SourceSpace A x a)))
    (connection_mem_su3SourceSpace A x a)

theorem compensatorConnectionCurrent_mem_su3SourceSpace (U : SmoothSU3 E)
    (A : SpecialUnitaryConnection E) (x a : E) :
    compensatorConnectionCurrent U A.chart x a ∈ su3SourceSpace := by
  rw [compensatorConnectionCurrent_covariant_sum]
  exact su3SourceSpace.add_mem (covariantCurrent_mem_su3SourceSpace U A x a)
    (su3SourceSpace_ad U x (covariantCurrent_mem_su3SourceSpace U A x a))

theorem cutTracePair_self_zero_of_su3 {Q : Mat3} (hQ : Q ∈ su3SourceSpace)
    (h : cutTracePair Q Q = 0) : Q = 0 := by
  have hs : star Q = -Q := hQ.1
  let z := Matrix.trace (star Q * Q)
  have hre : z.re = 0 := by
    change (Matrix.trace (star Q * Q)).re = 0
    rw [hs,neg_mul,Matrix.trace_neg,Complex.neg_re]
    exact h
  have him : z.im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star (Matrix.trace (star Q * Q)) = Matrix.trace (star Q * Q)
    rw [← Matrix.trace_conjTranspose,← Matrix.star_eq_conjTranspose,star_mul,star_star]
  have hz : z = 0 := Complex.ext hre him
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz

noncomputable def kineticFaceCharge (U : SmoothSU3 E) (A : ChartConnection E) (c : Sym2 ℝ)
    (a b x : E) : Mat3 :=
  compactKineticConnectionSource U x c (covariantCurrent A U x a) (covariantCurrent A U x b)

noncomputable def localFaceCharge (U : SmoothSU3 E) (A : ChartConnection E)
    (c : Sym2 ℝ) (w : ℝ) (a b x : E) : Mat3 :=
  kineticFaceCharge U A c a b x + (3*w) • compensatorConnectionCurrent U A x b

theorem kineticFaceCharge_mem_su3SourceSpace (U : SmoothSU3 E) (A : SpecialUnitaryConnection E)
    (c : Sym2 ℝ) (a b x : E) : kineticFaceCharge U A.chart c a b x ∈ su3SourceSpace := by
  have hP : compactKineticMomentum c (covariantCurrent A.chart U x a)
      (covariantCurrent A.chart U x b) ∈ su3SourceSpace :=
    su3SourceSpace.add_mem
      (su3SourceSpace.smul_mem _ (covariantCurrent_mem_su3SourceSpace U A x a))
      (su3SourceSpace.smul_mem _ (covariantCurrent_mem_su3SourceSpace U A x b))
  exact su3SourceSpace.sub_mem (su3SourceSpace_ad U x hP) hP

theorem localFaceCharge_mem_su3SourceSpace (U : SmoothSU3 E) (A : SpecialUnitaryConnection E)
    (c : Sym2 ℝ) (w : ℝ) (a b x : E) : localFaceCharge U A.chart c w a b x ∈ su3SourceSpace :=
  su3SourceSpace.add_mem (kineticFaceCharge_mem_su3SourceSpace U A c a b x)
    (su3SourceSpace.smul_mem _ (compensatorConnectionCurrent_mem_su3SourceSpace U A x b))

theorem localFaceCharge_hasDerivAt (U : SmoothSU3 E) (A H : ChartConnection E)
    (c : Sym2 ℝ) (w : ℝ) (a b x : E) (hs : H x b = 0) :
    HasDerivAt (fun s : ℝ => localFaceConnectionDensity U (affineConnection A H s) c w a b x)
      (cutTracePair (localFaceCharge U A c w a b x) (H x a)) 0 :=
  localFace_timeConnection_source U A H c w a b x hs

/-- An owner at the local junction: a true su(3)-valued connection
and an independent time test functional hitting t and annihilating s.
The signed WZ coefficient w is distinct from its kinetic metric c. -/
structure DiagonalCutOwner where
  field : SmoothSU3 Space3
  connection : SpecialUnitaryConnection Space3
  kineticCoefficients : Sym2 ℝ
  orientedWZ : ℝ
  tDir : Space3
  sDir : Space3
  x : Space3
  timeTest : Space3 →ₗ[ℝ] ℝ
  timeTest_t : timeTest tDir = 1
  timeTest_s : timeTest sDir = 0

noncomputable def DiagonalCutOwner.testConnection (D : DiagonalCutOwner) (H : Mat3) :
    ChartConnection Space3 := fun _ v => D.timeTest v • H

/-- Every test Lie-algebra element gives an actual admissible
affine connection, rather than a change leaving the allowed field
space. The selected temporal and spatial derivatives are independent. -/
theorem DiagonalCutOwner.testConnection_affine_admissible (D : DiagonalCutOwner)
    (H : Mat3) (hH : H ∈ su3SourceSpace) (s : ℝ) :
    ∃ C : SpecialUnitaryConnection Space3,
      C.chart = affineConnection D.connection.chart (D.testConnection H) s := by
  have hQ (x a : Space3) :
      D.connection.atPoint x a + s • (D.timeTest a • H) ∈ su3SourceSpace :=
    su3SourceSpace.add_mem (connection_mem_su3SourceSpace D.connection x a)
      (su3SourceSpace.smul_mem s (su3SourceSpace.smul_mem (D.timeTest a) hH))
  let C : SpecialUnitaryConnection Space3 :=
    { atPoint := fun x => D.connection.atPoint x + s • D.timeTest.smulRight H
      skew := fun x a => (hQ x a).1
      traceless := fun x a => (hQ x a).2 }
  exact ⟨C,rfl⟩

noncomputable def DiagonalCutOwner.source (D : DiagonalCutOwner) : Mat3 :=
  localFaceCharge D.field D.connection.chart D.kineticCoefficients D.orientedWZ D.tDir D.sDir D.x

noncomputable def DiagonalCutOwner.density (D : DiagonalCutOwner) (H : Mat3) (s : ℝ) : ℝ :=
  localFaceConnectionDensity D.field (affineConnection D.connection.chart (D.testConnection H) s)
    D.kineticCoefficients D.orientedWZ D.tDir D.sDir D.x

theorem DiagonalCutOwner.source_mem (D : DiagonalCutOwner) : D.source ∈ su3SourceSpace :=
  localFaceCharge_mem_su3SourceSpace D.field D.connection D.kineticCoefficients D.orientedWZ D.tDir D.sDir D.x

theorem DiagonalCutOwner.independent_variation (D : DiagonalCutOwner) (H : Mat3) :
    HasDerivAt (D.density H) (cutTracePair D.source H) 0 := by
  have hs : D.testConnection H D.x D.sDir = 0 := by simp [DiagonalCutOwner.testConnection,D.timeTest_s]
  have ht : D.testConnection H D.x D.tDir = H := by simp [DiagonalCutOwner.testConnection,D.timeTest_t]
  have h := localFaceCharge_hasDerivAt D.field D.connection.chart (D.testConnection H)
    D.kineticCoefficients D.orientedWZ D.tDir D.sDir D.x hs
  rw [ht] at h
  exact h

/-- A finite-window local density, with any additional occupied-end
source supplied separately as an independently paired covector. -/
noncomputable def finiteDiagonalDensity {ι : Type*} [Fintype ι]
    (D : ι → DiagonalCutOwner) (weight : ι → ℝ) (endSource H : Mat3) (s : ℝ) : ℝ :=
  (∑ i, weight i * (D i).density H s) + s * cutTracePair endSource H

noncomputable def finiteDiagonalSource {ι : Type*} [Fintype ι]
    (D : ι → DiagonalCutOwner) (weight : ι → ℝ) (endSource : Mat3) : Mat3 :=
  (∑ i, weight i • (D i).source) + endSource

theorem finiteDiagonalSource_mem {ι : Type*} [Fintype ι]
    (D : ι → DiagonalCutOwner) (weight : ι → ℝ) (endSource : Mat3) (he : endSource ∈ su3SourceSpace) :
    finiteDiagonalSource D weight endSource ∈ su3SourceSpace :=
  su3SourceSpace.add_mem (su3SourceSpace.sum_mem (fun i _ =>
    su3SourceSpace.smul_mem (weight i) (D i).source_mem)) he

theorem cutTracePair_sum {ι : Type*} (s : Finset ι) (f : ι → Mat3) (H : Mat3) :
    cutTracePair (∑ i ∈ s, f i) H = ∑ i ∈ s, cutTracePair (f i) H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cutTracePair]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,cutTracePair_add_left,ih]

theorem finiteDiagonal_variation {ι : Type*} [Fintype ι]
    (D : ι → DiagonalCutOwner) (weight : ι → ℝ) (endSource H : Mat3) :
    HasDerivAt (finiteDiagonalDensity D weight endSource H)
      (cutTracePair (finiteDiagonalSource D weight endSource) H) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => ∑ i, weight i * (D i).density H s)
      (∑ i, weight i * cutTracePair (D i).source H) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ((D i).independent_variation H).const_mul (weight i))
  have h2 : HasDerivAt (fun s : ℝ => s * cutTracePair endSource H) (cutTracePair endSource H) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (cutTracePair endSource H))
  unfold finiteDiagonalDensity finiteDiagonalSource
  rw [cutTracePair_add_left,cutTracePair_sum]
  simp only [cutTracePair_smul_left]
  exact h1.add h2

/-- The diagonal equation is *derived* from stationarity under all
admissible independent su(3) time-connection tests. In particular it
is not installed as a proof field in the owner/cut data. -/
theorem finiteDiagonal_gauss_iff {ι : Type*} [Fintype ι]
    (D : ι → DiagonalCutOwner) (weight : ι → ℝ) (endSource : Mat3) (he : endSource ∈ su3SourceSpace) :
    (∀ H : Mat3, H ∈ su3SourceSpace → HasDerivAt (finiteDiagonalDensity D weight endSource H) 0 0) ↔
      finiteDiagonalSource D weight endSource = 0 := by
  constructor
  · intro h
    let Q := finiteDiagonalSource D weight endSource
    have hQ : Q ∈ su3SourceSpace := finiteDiagonalSource_mem D weight endSource he
    have hh : cutTracePair Q Q = 0 := (finiteDiagonal_variation D weight endSource Q).unique (h Q hQ)
    exact cutTracePair_self_zero_of_su3 hQ hh
  · intro heq H _
    simpa [heq,cutTracePair] using finiteDiagonal_variation D weight endSource H

end SAQG.Foundation.WessZumino
