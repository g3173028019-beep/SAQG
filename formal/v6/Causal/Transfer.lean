import Causal.AngularRows
import Causal.Chronology
/-! §10, boundary:fb, boundary:dressing, boundary:matching and §12.7,
wedge:experiment / wedge:echo. Finite algebra and exact phase action. -/
namespace SAQG.Causal

structure FrameTransport (V : Type u) where
  atFrame : V → V
  unframe : V → V
  unframe_atFrame : ∀ v, unframe (atFrame v) = v
  atFrame_unframe : ∀ v, atFrame (unframe v) = v

def framedStep {V : Type u} (a b : FrameTransport V) (U : V → V) : V → V :=
  b.atFrame ∘ U ∘ a.unframe

theorem framed_step_composes {V : Type u} (a b c : FrameTransport V) (U₁ U₂ : V → V) :
    framedStep b c U₂ ∘ framedStep a b U₁ = framedStep a c (U₂ ∘ U₁) := by
  funext v
  simp [framedStep, Function.comp_apply, b.unframe_atFrame]

theorem framed_step_recovers {V : Type u} (a b : FrameTransport V) (U : V → V) :
    b.unframe ∘ framedStep a b U ∘ a.atFrame = U := by
  funext v
  simp [framedStep, Function.comp_apply, a.unframe_atFrame, b.unframe_atFrame]

theorem frame_family_unique {L : Type v} {V : Type u} (base : L) (D : L → FrameTransport V)
    (T : L → V → V) (U : V→V)
    (identityAtBase : T base = framedStep (D base) (D base) U)
    (covariance : ∀ x y v, (D x).unframe (T x ((D x).atFrame v)) =
      (D y).unframe (T y ((D y).atFrame v))) :
    T = fun x => framedStep (D x) (D x) U := by
  funext x v
  have q := covariance x base ((D x).unframe v)
  rw [identityAtBase] at q
  have q' := congrArg (D x).atFrame q
  simpa [framedStep, Function.comp_apply, FrameTransport.atFrame_unframe,
    FrameTransport.unframe_atFrame] using q'

open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
    [Std.IsLinearOrder K] [OrderedRing K]

/-- Charge calibration is conditional on independent area registration. -/
def registeredArea (a F ħ A : K) : K := (4*a*F/ħ)*A
def frameCalibration (a ħ : K) : K := ħ/(4*a)

theorem registration_iff (a F ħ A : K) (hħ : ħ ≠ 0) (hA : A ≠ 0) :
    registeredArea a F ħ A = A ↔ 4*a*F = ħ := by
  have h := Field.inv_mul_cancel hħ
  have ha := Field.mul_inv_cancel hA
  unfold registeredArea
  rw [Field.div_eq_mul_inv]
  constructor
  · intro e
    have e' := congrArg (· * A⁻¹ * ħ) e
    grind
  · intro e
    rw [e]
    grind

theorem frame_measurements_agree (a F ħ A : K) (ha : 0<a) (hħ : 0<ħ) (hA : A ≠ 0) :
    registeredArea a F ħ A = A ↔ frameCalibration a ħ = F := by
  rw [registration_iff a F ħ A (Preorder.ne_of_gt hħ) hA]
  unfold frameCalibration
  rw [Field.div_eq_mul_inv]
  have hp := OrderedRing.mul_pos (by grind : (0:K)<4) ha
  have hc := Field.mul_inv_cancel (Preorder.ne_of_gt hp)
  constructor
  · intro h
    have e := congrArg (· * (4*a)⁻¹) h
    grind
  · intro h
    rw [← h]
    grind

/-- Phase exponent of the matrix element between areas A and A' after
boundary:dressing. The difference arises from out phase and dual in phase. -/
def areaTransferPhase (F ħ ell A A' : K) : K := (2*ell*(2*F*A'))/ħ - (2*ell*(2*F*A))/ħ

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem area_transfer_phase_formula (F ħ ell A A' : K) :
    areaTransferPhase F ħ ell A A' = 4*ell*F*(A'-A)/ħ := by
  simp only [areaTransferPhase, Field.div_eq_mul_inv]
  grind

section Drives
/-- Phase-explicit Weyl operators acting on scalar functions of a clock
coordinate and an accumulated character coordinate. This real translation
representation does not assume a self-adjoint Schrödinger generator. -/
structure WeylOp (K : Type) where
  qCoeff : K
  pShift : K
  center : K

def WeylOp.act (w : WeylOp K) (q z : K) : K × K :=
  (q+w.pShift, z+w.qCoeff*q+w.qCoeff*w.pShift/2+w.center)

def WeylOp.compose (early late : WeylOp K) : WeylOp K :=
  ⟨late.qCoeff+early.qCoeff,late.pShift+early.pShift,
    late.center+early.center+(early.qCoeff*late.pShift-late.qCoeff*early.pShift)/2⟩

def WeylOp.onFun {V : Type u} (w : WeylOp K) (f : K → K → V) (q z : K) : V :=
  f (w.act q z).1 (w.act q z).2

/-- With the latest operation on the left, its coordinate shift enters the
earlier operator evaluated inside it. This fixes the cocycle sign. -/
theorem weyl_composition {V : Type u} (early late : WeylOp K) (f : K → K → V) :
    late.onFun (early.onFun f) = (early.compose late).onFun f := by
  funext q z
  unfold WeylOp.onFun WeylOp.act WeylOp.compose
  congr 1
  · grind
  · simp only [Field.div_eq_mul_inv]
    have h : (2:K)⁻¹*2=1 := Field.inv_mul_cancel (by grind)
    grind

def impulsive (I t : K) : WeylOp K := ⟨I,I*t,0⟩

/-- Eq. wedge:echo prior to application of the phase character exp(i·/ℏ).
For all initial wavefunctions, the coordinate returns, with phase −I²t. -/
theorem balanced_three_impulses {V : Type u} (I t : K) (f : K → K → V) :
    (impulsive I (2*t)).onFun ((impulsive (-2*I) t).onFun ((impulsive I 0).onFun f)) =
    fun q z => f q (z-I^2*t) := by
  rw [weyl_composition, weyl_composition]
  funext q z
  unfold impulsive WeylOp.onFun WeylOp.compose WeylOp.act
  congr 1
  · grind
  · simp only [Field.div_eq_mul_inv]
    have h : (2:K)⁻¹*2=1 := Field.inv_mul_cancel (by grind)
    grind

/-- Resolved affine Heisenberg propagation over an already computed interval.
The finite action gives Q'=Q+τP and holds P constant. -/
def shift (τ : K) (q p : K) : K × K := (q+τ*p,p)

def kick (I : K) (q p : K) : K × K := (q,p+I)

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem source_readout (I τ q p : K) :
    (shift τ q (kick I q p).2).1 - (shift τ q p).1 = I*τ := by
  simp [shift,kick]; grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem commuting_source_residual (IA IB t : K) :
    -((IA+IB)^2)*t- (-(IA^2)*t) - (-(IB^2)*t) = -2*t*IA*IB := by grind

end Drives

#print axioms framed_step_composes
#print axioms frame_family_unique
#print axioms frame_measurements_agree
#print axioms area_transfer_phase_formula
#print axioms weyl_composition
#print axioms balanced_three_impulses
#print axioms source_readout
#print axioms commuting_source_residual
end SAQG.Causal
