import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic
import Causal.Transfer
/-! §12, source lines 3977–4055 (pin 45f0de4). Character realization of the
existing Weyl action, all reduced L² wave packets, and the phase matrix
left on two coherent controls. Finite, conserved diagonal controls;
no transducer, recoil or microscopic gate implementation is presumed. -/
namespace SAQG.Causal.Section12
open Complex MeasureTheory Filter
open scoped Topology Matrix
noncomputable section
abbrev Wave12 := Lp (α := ℝ) ℂ 2

def chi (ℏ z : ℝ) : ℂ := Complex.exp ((z/ℏ:ℝ) * Complex.I)
theorem chi_add (ℏ x y : ℝ) : chi ℏ (x+y)=chi ℏ x*chi ℏ y := by
  simp only [chi,add_div,Complex.ofReal_add,add_mul,Complex.exp_add]
@[simp] theorem chi_norm (ℏ z : ℝ) : ‖chi ℏ z‖=1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem chi_zero (ℏ : ℝ) : chi ℏ 0=1 := by simp [chi]

/-- Exactly the five factors applied to the separate measured length increments
on the repeated-bit subspace. This identity of diagonal entries extends linearly
to arbitrary superpositions of its logical labels. -/
def localStar (ℏ I p : ℝ) (m : LinkData ℝ) (bit : Link → Bool) : ℂ :=
  let gate (i : Link) (a : ℝ) := if bit i then chi ℏ (a*m i) else 1
  gate .E₁ (-2*I/(3*p))*gate .E₂ (-2*I/(3*p))*gate .E₃ (-2*I/(3*p))*
    gate .U (I/p)*gate .V (I/p)

theorem local_star_on_repeated_bit (ℏ I p : ℝ) (m : LinkData ℝ) (j : Bool) :
    localStar ℏ I p m (fun _ => j) = if j then chi ℏ (I*physicalQ p m) else 1 := by
  cases j
  · simp [localStar]
  · simp only [localStar,ite_true]
    simp only [← chi_add]
    congr 1
    unfold physicalQ gaugeInvariant poleSum equatorSum
    by_cases h : p=0
    · simp [h]
    · field_simp;ring

theorem star_impulse_kills_displacements (ℏ I p : ℝ) (z : DisplacementCovector ℝ) (j : Bool) :
    localStar ℏ I p (tipDifferential p z) (fun _ => j) = 1 := by
  rw [local_star_on_repeated_bit]
  simp [physicalQ,q_removes_tip]

/-- Schrödinger representation of the archived phase-explicit Weyl action. -/
def opPhase (w : WeylOp ℝ) (q : ℝ) := w.qCoeff*q + w.qCoeff*w.pShift/2+w.center

def onWave (ℏ : ℝ) (w : WeylOp ℝ) (ψ : ℝ→ℂ) (q : ℝ) : ℂ :=
  chi ℏ (opPhase w q)*ψ (q+w.pShift)

theorem character_intertwines (ℏ : ℝ) (w : WeylOp ℝ) (ψ : ℝ→ℂ) :
    w.onFun (fun q z : ℝ => chi ℏ z*ψ q) = fun q z => chi ℏ z*onWave ℏ w ψ q := by
  funext q z
  unfold WeylOp.onFun WeylOp.act onWave opPhase
  simp only
  rw [show z+w.qCoeff*q+w.qCoeff*w.pShift/2+w.center =
      z+(w.qCoeff*q+w.qCoeff*w.pShift/2+w.center) by ring,chi_add,mul_assoc]

theorem return_on_representatives (ℏ I t : ℝ) (ψ : ℝ→ℂ) :
    onWave ℏ (impulsive I (2*t)) (onWave ℏ (impulsive (-2*I) t) (onWave ℏ (impulsive I 0) ψ)) =
      fun q => chi ℏ (-I^2*t)*ψ q := by
  have h := balanced_three_impulses I t (fun q z : ℝ => chi ℏ z*ψ q)
  rw [character_intertwines,character_intertwines,character_intertwines] at h
  funext q
  simpa using congrFun (congrFun h q) 0

private theorem wave_mem (ℏ : ℝ) (w : WeylOp ℝ) (ψ : Wave12) :
    MemLp (onWave ℏ w ψ) 2 := by
  have A := (Lp.memLp ψ).comp_measurePreserving (measurePreserving_add_right volume w.pShift)
  have M : Measurable (fun q => chi ℏ (opPhase w q)) := by unfold chi opPhase; fun_prop
  exact (memLp_congr_norm (M.aestronglyMeasurable.mul A.aestronglyMeasurable)
       A.aestronglyMeasurable (Eventually.of_forall (fun q => by simp [onWave]))).2 A

def hilbertImpulse (ℏ : ℝ) (w : WeylOp ℝ) (ψ : Wave12) : Wave12 :=
  (wave_mem ℏ w ψ).toLp _
theorem hilbertImpulse_ae (ℏ : ℝ) (w : WeylOp ℝ) (ψ : Wave12) :
    ⇑(hilbertImpulse ℏ w ψ) =ᵐ[volume] onWave ℏ w ψ := (wave_mem _ _ _).coeFn_toLp

theorem hilbertImpulse_norm (ℏ : ℝ) (w : WeylOp ℝ) (ψ : Wave12) :
    ‖hilbertImpulse ℏ w ψ‖=‖ψ‖ := by
  have A := measurePreserving_add_right (volume : Measure ℝ) w.pShift
  rw [← Lp.norm_compMeasurePreserving ψ A]
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [hilbertImpulse_ae ℏ w ψ,Lp.coeFn_compMeasurePreserving ψ A] with q h g
  rw [h,g]; simp [onWave]

/-- Equality of actual operators on every canonical L² state; there is no
localization or Gaussian hypothesis. -/
theorem three_impulse_hilbert_echo (ℏ I t : ℝ) (ψ : Wave12) :
    hilbertImpulse ℏ (impulsive I (2*t))
      (hilbertImpulse ℏ (impulsive (-2*I) t) (hilbertImpulse ℏ (impulsive I 0) ψ)) =
        chi ℏ (-I^2*t) • ψ := by
  let a := impulsive I 0
  let b := impulsive (-2*I) t
  let c := impulsive I (2*t)
  let P := hilbertImpulse ℏ a ψ
  let Q := hilbertImpulse ℏ b P
  have A := (measurePreserving_add_right (volume : Measure ℝ) c.pShift).quasiMeasurePreserving
  have B := (measurePreserving_add_right (volume : Measure ℝ) b.pShift).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [hilbertImpulse_ae ℏ c Q, A.ae (hilbertImpulse_ae ℏ b P),
    A.ae (B.ae (hilbertImpulse_ae ℏ a ψ)), Lp.coeFn_smul (chi ℏ (-I^2*t)) ψ] with q h1 h2 h3 h4
  rw [h4]
  change (hilbertImpulse ℏ c Q) q=chi ℏ (-I^2*t)*ψ q
  calc
    _ = onWave ℏ c (onWave ℏ b (onWave ℏ a ψ)) q := by
      rw [h1];unfold onWave;rw [h2];unfold onWave;rw [h3];rfl
    _ = _ := congrFun (return_on_representatives ℏ I t ψ) q

/-- Removing the individually measurable quadratic phases, realized as
multiplication by their inverse unit characters, leaves precisely the cross term. -/
theorem two_source_character (ℏ A B t : ℝ) :
    chi ℏ (-((A+B)^2)*t)*chi ℏ (A^2*t)*chi ℏ (B^2*t)=chi ℏ (-2*t*A*B) := by
  rw [← chi_add,← chi_add]
  congr 1;ring

def controlledOutput (ℏ t A B : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => chi ℏ (-2*t*(if i=1 then A else 0)*(if j=1 then B else 0))/2

theorem binary_output_norm (ℏ t A B : ℝ) :
    ∑ i, ∑ j, ‖controlledOutput ℏ t A B i j‖^2=1 := by
  simp [Fin.sum_univ_two,controlledOutput]
  <;> norm_num

private theorem phase_chord (k : ℝ) :
    ‖Complex.exp ((-2*(k:ℂ))*Complex.I)-1‖=2*|Real.sin k| := by
  have diff : (Complex.exp (-(k:ℂ)*Complex.I)-Complex.exp ((k:ℂ)*Complex.I))*
        Complex.exp (-(k:ℂ)*Complex.I) = Complex.exp ((-2*(k:ℂ))*Complex.I)-1 := by
    rw [sub_mul,← Complex.exp_add,← Complex.exp_add]
    simp only [show -(k:ℂ)*Complex.I+ -(k:ℂ)*Complex.I=(-2*(k:ℂ))*Complex.I by ring,
      show (k:ℂ)*Complex.I+ -(k:ℂ)*Complex.I=0 by ring,Complex.exp_zero]
  have T := congrArg norm (Complex.two_sin (k:ℂ))
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_sin,Complex.norm_real,Real.norm_eq_abs] at T
  rw [← diff,norm_mul,show (-(k:ℂ)*Complex.I)=(((-k:ℝ):ℂ)*Complex.I) by push_cast <;> rfl,
    Complex.norm_exp_ofReal_mul_I,mul_one,Complex.ofReal_neg,← T]
  norm_num

theorem two_control_determinant (ℏ t A B : ℝ) :
    ‖(controlledOutput ℏ t A B).det‖=|Real.sin (t*A*B/ℏ)|/2 := by
  let k := t*A*B/ℏ
  have eq : (controlledOutput ℏ t A B).det=(Complex.exp ((-2*(k:ℂ))*Complex.I)-1)/4 := by
    rw [Matrix.det_fin_two]
    norm_num [controlledOutput,chi]
    unfold k
    push_cast
    ring_nf
  rw [eq,norm_div,phase_chord]
  change 2*|Real.sin k|/‖(4:ℂ)‖=|Real.sin k|/2
  norm_num; ring

theorem separable_pure_determinant (u v : Fin 2 → ℂ) :
    (Matrix.of (fun i j => u i*v j)).det = 0 := by
  rw [Matrix.det_fin_two];simp only [Matrix.of_apply];ring

#print axioms local_star_on_repeated_bit
#print axioms star_impulse_kills_displacements
#print axioms character_intertwines
#print axioms return_on_representatives
#print axioms hilbertImpulse_norm
#print axioms three_impulse_hilbert_echo
#print axioms two_source_character
#print axioms binary_output_norm
#print axioms two_control_determinant
#print axioms separable_pure_determinant
end
end SAQG.Causal.Section12
