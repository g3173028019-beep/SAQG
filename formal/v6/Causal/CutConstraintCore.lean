import Causal.FiniteStep
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! TeX 3663–3677 on the genuine five-leg displacement chart.
The differentiability requirements are along the four displacement
fibers; no differentiability or square-integrability in the gauge
volume is imposed on a representative of a physical L² oscillation.
The phase is allowed to be any real smooth cut phase. Identifying
one phase from all adjacent anchored action blocks is a separate Ward
theorem, not an assumption used in the operator-domain construction. -/
namespace SAQG.Causal
open ContinuousLinearMap
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 320000

abbrev TipDirections := Fin 4 → ℝ
abbrev ConstraintWave := TipDirections → ℝ → ℂ
abbrev ConstraintPhase := TipDirections → ℝ → ℝ

def cutTipCovector (z : TipDirections) : DisplacementCovector ℝ :=
  ⟨z 0,z 1,z 2,z 3⟩

def constraintLegCoordinates (p : ℝ) (z : TipDirections) (q : ℝ) : LinkData ℝ :=
  fun i => tipDifferential p (cutTipCovector z) i + if i=Link.V then p*q else 0

theorem constraint_chart_physical_read {p : ℝ} (hp : p≠0) (z : TipDirections) (q : ℝ) :
    physicalQ p (constraintLegCoordinates p z q)=q := by
  simp [physicalQ,constraintLegCoordinates,gaugeInvariant,poleSum,equatorSum,tipDifferential]
  field_simp [hp]
  ring

theorem constraint_chart_tip_read {p : ℝ} (hp : p≠0) (z : TipDirections) (q : ℝ) :
    readCovector p (constraintLegCoordinates p z q)=cutTipCovector z := by
  have R : readCovector p (constraintLegCoordinates p z q)=readCovector p (tipDifferential p (cutTipCovector z)) := by
    simp [readCovector,equatorSum,constraintLegCoordinates]
  exact R.trans (tip_rows_left_inverse p hp (cutTipCovector z))

def constraintAxis (i : Fin 4) : TipDirections := fun j => if j=i then 1 else 0

private theorem constraint_axis_expansion (z : TipDirections) :
    (∑ i : Fin 4, z i • constraintAxis i)=z := by
  ext i
  simp [constraintAxis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

def displacementD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 4) (f : TipDirections → ℝ → E) (z : TipDirections) (q : ℝ) : E :=
  fderiv ℝ (fun u => f u q) z (constraintAxis i)

def displacementMomentum (ħ : ℝ) (i : Fin 4) (f : ConstraintWave) : ConstraintWave :=
  fun z q => (-Complex.I * (ħ:ℂ))*displacementD i f z q

def constraintPhaseUnit (ħ : ℝ) (G : ConstraintPhase) (z : TipDirections) (q : ℝ) : ℂ :=
  Complex.exp (Complex.I * (G z q:ℂ)/(ħ:ℂ))

def constraintDress (ħ : ℝ) (G : ConstraintPhase) (f : ConstraintWave) : ConstraintWave :=
  fun z q => constraintPhaseUnit ħ G z q * f z q

def tipConstraint (ħ : ℝ) (G : ConstraintPhase) (i : Fin 4)
    (f : ConstraintWave) : ConstraintWave :=
  fun z q => displacementMomentum ħ i f z q-((displacementD (E:=ℝ) i G z q:ℝ):ℂ)*f z q

theorem constraintDress_neg (ħ : ℝ) (G : ConstraintPhase) (f : ConstraintWave) :
    constraintDress ħ (-G) (constraintDress ħ G f)=f := by
  funext z q
  unfold constraintDress constraintPhaseUnit
  simp only [Pi.neg_apply,Complex.ofReal_neg,mul_neg,neg_div]
  rw [← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

theorem displacement_dress_smooth {n : ℕ∞ω} {ħ : ℝ} {G : ConstraintPhase}
    {f : ConstraintWave} {q : ℝ}
    (g : ContDiff ℝ n (fun z => G z q)) (h : ContDiff ℝ n (fun z => f z q)) :
    ContDiff ℝ n (fun z => constraintDress ħ G f z q) := by
  have C := Complex.ofRealCLM.contDiff.comp g
  unfold constraintDress constraintPhaseUnit
  change ContDiff ℝ n (fun z => Complex.exp (Complex.I * ((Complex.ofRealCLM) ∘
    (fun z => G z q)) z/(ħ:ℂ))*f z q)
  fun_prop

private theorem tipConstraint_conjugates_at {ħ : ℝ} (H : ħ≠0) {G : ConstraintPhase}
    {f : ConstraintWave} {z : TipDirections} {q : ℝ}
    (g : DifferentiableAt ℝ (fun u => G u q) z) (h : DifferentiableAt ℝ (fun u => f u q) z)
    (i : Fin 4) :
    tipConstraint ħ G i (constraintDress ħ G f) z q=
      constraintDress ħ G (displacementMomentum ħ i f) z q := by
  have d := Complex.ofRealCLM.hasFDerivAt.comp z g.hasFDerivAt
  have D := (((d.const_mul Complex.I).mul_const (ħ:ℂ)⁻¹).cexp.mul h.hasFDerivAt).fderiv
  have F := congrArg (fun R : TipDirections →L[ℝ] ℂ => R (constraintAxis i)) D
  change fderiv ℝ (fun u => Complex.exp (Complex.I*(G u q:ℂ)*(ħ:ℂ)⁻¹)*f u q) z (constraintAxis i)=_ at F
  let J := Complex.exp (Complex.I*(G z q:ℂ)*(ħ:ℂ)⁻¹)
  have FF : fderiv ℝ (fun u => Complex.exp (Complex.I*(G u q:ℂ)*(ħ:ℂ)⁻¹)*f u q)
      z (constraintAxis i) =
      J * fderiv ℝ (fun u => f u q) z (constraintAxis i) +
        f z q * (J * ((ħ:ℂ)⁻¹ * (Complex.I *
          ((fderiv ℝ (fun u => G u q) z (constraintAxis i):ℝ):ℂ)))) := by
    simpa only [J,Function.comp_apply,Complex.ofRealCLM_apply,add_apply,
      smul_apply,comp_apply,smul_eq_mul] using F
  have K : (ħ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr H
  unfold tipConstraint displacementMomentum displacementD constraintDress constraintPhaseUnit
  change (-Complex.I*(ħ:ℂ))*fderiv ℝ
      (fun u => Complex.exp (Complex.I*(G u q:ℂ)/(ħ:ℂ))*f u q) z (constraintAxis i)
      - ((fderiv ℝ (fun u => G u q) z (constraintAxis i):ℝ):ℂ)*
        (Complex.exp (Complex.I*(G z q:ℂ)/(ħ:ℂ))*f z q)=_
  simp only [div_eq_mul_inv]
  rw [FF]
  change (-Complex.I*(ħ:ℂ))*_ - _*(J*f z q) = J*_
  field_simp [K]
  ring_nf
  simp [Complex.I_sq]

theorem four_tip_constraints_conjugate {ħ : ℝ} (H : ħ≠0) {G : ConstraintPhase} {f : ConstraintWave}
    (g : ∀ q, Differentiable ℝ (fun z => G z q))
    (h : ∀ q, Differentiable ℝ (fun z => f z q)) (i : Fin 4) :
    tipConstraint ħ G i (constraintDress ħ G f)=constraintDress ħ G (displacementMomentum ħ i f) := by
  funext z q
  exact tipConstraint_conjugates_at H (g q z) (h q z) i

private theorem momentum_fiber_smooth {ħ : ℝ} {f : ConstraintWave} {q : ℝ}
    (h : ContDiff ℝ 2 (fun z => f z q)) (i : Fin 4) :
    ContDiff ℝ 1 (fun z => displacementMomentum ħ i f z q) := by
  have D := h.fderiv_right (m:=1) (by norm_num)
  have L := D.clm_apply (contDiff_const (c:=constraintAxis i))
  unfold displacementMomentum displacementD
  fun_prop

private theorem displacement_momenta_commute (ħ : ℝ) {f : ConstraintWave}
    (h : ∀ q, ContDiff ℝ 2 (fun z => f z q)) (i j : Fin 4) :
    displacementMomentum ħ i (displacementMomentum ħ j f)=
    displacementMomentum ħ j (displacementMomentum ħ i f) := by
  funext z q
  let κ : ℂ := -Complex.I*(ħ:ℂ)
  have hd := (h q).fderiv_right (m:=1) (by norm_num)
  have dd := hd.differentiable (by norm_num : (1:ℕ∞ω)≠0) z
  have raw (l m : Fin 4) :
      displacementMomentum ħ l (displacementMomentum ħ m f) z q =
        κ*(κ*((fderiv ℝ (fderiv ℝ (fun u => f u q)) z (constraintAxis l)) (constraintAxis m))) := by
    have R := ((dd.hasFDerivAt.clm_apply (hasFDerivAt_const (constraintAxis m) z)).const_mul κ).fderiv
    have K := congrArg (fun P : TipDirections→L[ℝ]ℂ => P (constraintAxis l)) R
    unfold displacementMomentum displacementD
    change κ*(fderiv ℝ (fun u => κ*fderiv ℝ (fun t => f t q) u (constraintAxis m)) z (constraintAxis l))=_
    rw [K]
    simp
  rw [raw,raw]
  have S := ((h q).contDiffAt (x:=z)).isSymmSndFDerivAt (by norm_num) (constraintAxis i) (constraintAxis j)
  rw [S]

theorem four_tip_constraints_commute_on_smooth_core {ħ : ℝ} (H : ħ≠0)
    {G : ConstraintPhase} {f : ConstraintWave}
    (g : ∀ q, ContDiff ℝ 2 (fun z => G z q))
    (h : ∀ q, ContDiff ℝ 2 (fun z => f z q)) (i j : Fin 4) :
    tipConstraint ħ G i (tipConstraint ħ G j f)=tipConstraint ħ G j (tipConstraint ħ G i f) := by
  let u := constraintDress ħ (-G) f
  have hu : ∀ q, ContDiff ℝ 2 (fun z => u z q) :=
    fun q => displacement_dress_smooth (g q).neg (h q)
  have U : constraintDress ħ G u=f := by
    simpa [u] using constraintDress_neg ħ (-G) f
  have Gd : ∀ q, Differentiable ℝ (fun z => G z q) := fun q => (g q).differentiable (by norm_num)
  have ud : ∀ q, Differentiable ℝ (fun z => u z q) := fun q => (hu q).differentiable (by norm_num)
  have hd (i : Fin 4) : ∀ q, Differentiable ℝ (fun z => displacementMomentum ħ i u z q) :=
    fun q => (momentum_fiber_smooth (hu q) i).differentiable (by norm_num)
  rw [← U, four_tip_constraints_conjugate H Gd ud j, four_tip_constraints_conjugate H Gd ud i,
    four_tip_constraints_conjugate H Gd (hd j) i, four_tip_constraints_conjugate H Gd (hd i) j,
    displacement_momenta_commute ħ hu]

theorem four_tip_constraints_joint_kernel {ħ : ℝ} (H : ħ≠0)
    {G : ConstraintPhase} {f : ConstraintWave}
    (g : ∀ q, ContDiff ℝ 1 (fun z => G z q))
    (h : ∀ q, ContDiff ℝ 1 (fun z => f z q)) :
    (∀ i z q, tipConstraint ħ G i f z q=0) ↔
      ∃ ψ : ℝ→ℂ, f=constraintDress ħ G (fun _ q => ψ q) := by
  have Gd : ∀ q, Differentiable ℝ (fun z => G z q) := fun q => (g q).differentiable (by norm_num)
  constructor
  · intro A
    let u := constraintDress ħ (-G) f
    have hu : ∀ q, Differentiable ℝ (fun z => u z q) := fun q =>
      (displacement_dress_smooth (g q).neg (h q)).differentiable (by norm_num)
    have U : constraintDress ħ G u=f := by
      simpa [u] using constraintDress_neg ħ (-G) f
    have D (i : Fin 4) (z : TipDirections) (q : ℝ) :
        fderiv ℝ (fun t => u t q) z (constraintAxis i)=0 := by
      have B := A i z q
      rw [← U, four_tip_constraints_conjugate H Gd hu i] at B
      have E : constraintPhaseUnit ħ G z q≠0 := Complex.exp_ne_zero _
      have K : (-Complex.I*(ħ:ℂ))≠0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr H)
      unfold constraintDress displacementMomentum displacementD at B
      exact (mul_eq_zero.mp ((mul_eq_zero.mp B).resolve_left E)).resolve_left K
    have DD (z : TipDirections) (q : ℝ) : fderiv ℝ (fun t => u t q) z=0 := by
      ext t
      conv_lhs => rw [← constraint_axis_expansion t]
      simp only [map_sum,map_smul,D,smul_zero,Finset.sum_const_zero,zero_apply]
    have P (q : ℝ) : (fun z => u z q)=(fun _ => u 0 q) := by
      apply eq_of_fderiv_eq (hu q) (differentiable_const (u 0 q)) _ (0:TipDirections) rfl
      intro z
      simp only [DD,fderiv_const_apply]
    refine ⟨fun q => u 0 q,U.symm.trans ?_⟩
    apply congrArg (constraintDress ħ G)
    funext z q
    exact congrFun (P q) z
  · rintro ⟨ψ,rfl⟩ i z q
    rw [four_tip_constraints_conjugate H Gd (fun q => differentiable_const (ψ q)) i]
    simp [constraintDress,displacementMomentum,displacementD]

#print axioms constraint_chart_physical_read
#print axioms constraint_chart_tip_read
#print axioms four_tip_constraints_commute_on_smooth_core
#print axioms four_tip_constraints_joint_kernel
end
end SAQG.Causal
