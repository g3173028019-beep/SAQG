import Gravity.MaterialQuietNativeFrame
import Gravity.MaterialCKPhysicalDeckRows
import Quantum.MaterialCauchyGeometry

/-! §9 line 2589: the original normalized R0 is a genuine oriented
antiperiodic off-block middle-frame vector, while its compensating
coordinate readings are periodic. The native E3 is not replaced by a
constant or an arbitrary assumed analytic completion vector. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix
open scoped Matrix Matrix.Norms.Operator ComplexConjugate
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic
open SAQG.Quantum.MaterialPhaseBounds
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.MaterialTwelveRows (Vector meridianVector slipVector phaseVector slip_transport SourceRange)
open SAQG.Sections.Gravity.QuietMaterialReference

def quietRefAt (p : Reference) (y : ℝ) : Reference := {p with y := y}

theorem original_quiet_ring_ref_range (p : Reference) (hp : SourceRange p) (y : ℝ) :
    SourceRange (quietRefAt p y) := by
  exact ⟨hp.dpos,hp.radius,hp.κpos,hp.k_ne,hp.θpos,hp.θπ,hp.apos,hp.bpos,hp.mix,
    hp.compact_axial,hp.compact_radius⟩

private theorem phase_half_turn (y : ℝ) : phase (y+2*Real.pi)=-phase y := by
  unfold phase
  rw [show ((((y+2*Real.pi)/2:ℝ):ℂ)*Complex.I)=
    (((y/2:ℝ):ℂ)*Complex.I)+(Real.pi:ℂ)*Complex.I by push_cast; ring,
    Complex.exp_add,Complex.exp_pi_mul_I,mul_neg,mul_one]

private theorem phase_neg_half_turn (y : ℝ) : phase (-(y+2*Real.pi))=-phase (-y) := by
  have h := phase_half_turn (-(y+2*Real.pi))
  rw [show -(y+2*Real.pi)+2*Real.pi= -y by ring] at h
  rw [h,neg_neg]

private theorem ju_return (y : ℝ) : ju (y+2*Real.pi)=-ju y := by
  rw [ju,phase_half_turn,mul_neg,ju]

private theorem jv_return (y : ℝ) : jv (y+2*Real.pi)=-jv y := by
  rw [jv,phase_neg_half_turn,mul_neg,jv]

private theorem off_both_neg (u v : ℂ) : off (-u) (-v)=-off u v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [off]

theorem original_quiet_compact_J_antiperiod (y : ℝ) : J (y+2*Real.pi)=-J y := by
  rw [actual_J_spinor,ju_return,jv_return,off_both_neg,←actual_J_spinor]

private theorem W_return (y : ℝ) : W (y+2*Real.pi)=-W y := by
  unfold W
  rw [ju_return,jv_return,off_both_neg]

private theorem Zaxis_return (y : ℝ) : Zaxis (y+2*Real.pi)=-Zaxis y := by
  unfold Zaxis Rz
  rw [ju_return,jv_return,mul_neg,mul_neg,off_both_neg]

private theorem bracket_neg_arg (A B : M3) : bracket A (-B)=-bracket A B := by
  simp only [bracket,Matrix.mul_neg,Matrix.neg_mul,neg_sub]
  abel

private theorem pair_double_neg (κ : ℝ) (A B : M3) : pair κ (-A) (-B)=pair κ A B := by
  unfold pair
  rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg]

private theorem zW_return (p : Reference) (y : ℝ) :
    zW (quietRefAt p (y+2*Real.pi))=zW (quietRefAt p y) := by
  change pair p.κ (bracket (Kz p.k p.θ) (J (y+2*Real.pi))) (W (y+2*Real.pi))=
    pair p.κ (bracket (Kz p.k p.θ) (J y)) (W y)
  rw [original_quiet_compact_J_antiperiod,W_return,bracket_neg_arg,pair_double_neg]

private theorem zZ_return (p : Reference) (y : ℝ) :
    zZ (quietRefAt p (y+2*Real.pi))=zZ (quietRefAt p y) := by
  change pair p.κ (bracket (Kz p.k p.θ) (J (y+2*Real.pi))) (Zaxis (y+2*Real.pi))=
    pair p.κ (bracket (Kz p.k p.θ) (J y)) (Zaxis y)
  rw [original_quiet_compact_J_antiperiod,Zaxis_return,bracket_neg_arg,pair_double_neg]

private theorem raw_R0_return (p : Reference) (y : ℝ) :
    rawR0 (quietRefAt p (y+2*Real.pi))= -rawR0 (quietRefAt p y) := by
  change zZ (quietRefAt p (y+2*Real.pi)) • W (y+2*Real.pi)-
      zW (quietRefAt p (y+2*Real.pi)) • Zaxis (y+2*Real.pi)=
    -(zZ (quietRefAt p y) • W y-zW (quietRefAt p y) • Zaxis y)
  rw [zZ_return,zW_return,W_return,Zaxis_return,smul_neg,smul_neg,neg_sub]
  abel

theorem original_oriented_R0_returns_antiperiodically (p : Reference) (y : ℝ) :
    R0 (quietRefAt p (y+2*Real.pi))= -R0 (quietRefAt p y) := by
  unfold R0
  change (1/Real.sqrt (normSq p.κ (rawR0 (quietRefAt p (y+2*Real.pi))))) •
      rawR0 (quietRefAt p (y+2*Real.pi))=
    -((1/Real.sqrt (normSq p.κ (rawR0 (quietRefAt p y)))) • rawR0 (quietRefAt p y))
  rw [raw_R0_return,normSq,pair_double_neg,←normSq,smul_neg]

private theorem opVel_J_eq (y : ℝ) : opVelocity J y=bracket t3 (J y) :=
  (actual_J_angular_derivative y).deriv

theorem original_actual_R0_compensation_periodic (p : Reference) :
    Function.Periodic (fun y=>originA (quietRefAt p y)) (2*Real.pi) := by
  intro y
  change pair p.κ (opVelocity J (y+2*Real.pi)) (R0 (quietRefAt p (y+2*Real.pi)))=
    pair p.κ (opVelocity J y) (R0 (quietRefAt p y))
  rw [opVel_J_eq,opVel_J_eq,original_quiet_compact_J_antiperiod,bracket_neg_arg,
    original_oriented_R0_returns_antiperiodically,pair_double_neg]

#print axioms original_quiet_ring_ref_range
#print axioms original_quiet_compact_J_antiperiod
#print axioms original_oriented_R0_returns_antiperiodically
#print axioms original_actual_R0_compensation_periodic
end SAQG.Sections.Gravity.MaterialGramConnection
