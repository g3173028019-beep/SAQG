import Dynamics.DressedMotionFirstJet
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The source §18.08 square-root, sign and Gram controls transport the
actual zero-signed-load jet by the same commutator as the body. Analytic
controls, not a selected moving basis of poles, supply differentiability. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum Filter
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker Topology
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => (ι×Copy)

def mountCommutator {A : Type*} [NonUnitalNonAssocRing A] (K X : A) := K*X-X*K

private theorem mount_comm_product {A : Type*} [Ring A] (K X Y : A) :
    mountCommutator K X*Y+X*mountCommutator K Y=mountCommutator K (X*Y) := by
  unfold mountCommutator
  noncomm_ring

private theorem mount_hasDeriv_product {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (K : A) {f g : ℝ→A}
    (hf : HasDerivAt f (mountCommutator K (f 0)) 0)
    (hg : HasDerivAt g (mountCommutator K (g 0)) 0) :
    HasDerivAt (fun t => f t*g t) (mountCommutator K (f 0*g 0)) 0 := by
  rw [←mount_comm_product]
  exact hf.fun_mul hg

private theorem mount_comm_right_cancel (X Y A : Matrix ι ι ℝ)
    (hp : IsUnit A) (h : X*A=Y*A) : X=Y := by
  have hp' := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp hp)
  simpa only [Matrix.mul_assoc,hp',Matrix.mul_one] using
    congrArg (fun V : Matrix ι ι ℝ=>V*A⁻¹) h

private theorem mount_comm_left_cancel (X Y A : Matrix ι ι ℝ)
    (hp : IsUnit A) (h : A*X=A*Y) : X=Y := by
  have hp' := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det _).mp hp)
  simpa only [←Matrix.mul_assoc,hp',Matrix.one_mul] using
    congrArg (fun V : Matrix ι ι ℝ=>A⁻¹*V) h

private theorem mount_hasDeriv_positive_square_root (K : Matrix ι ι ℝ)
    (A B : ℝ→Matrix ι ι ℝ) (hp : (B 0).PosDef)
    (hB : DifferentiableAt ℝ B 0) (h : ∀ t, B t*B t=A t)
    (hA : HasDerivAt A (mountCommutator K (A 0)) 0) :
    HasDerivAt B (mountCommutator K (B 0)) 0 := by
  have hd := hB.hasDerivAt
  have hd₂ : HasDerivAt A (deriv B 0*B 0+B 0*deriv B 0) 0 := by
    convert hd.mul hd using 1
    exact funext fun t => (h t).symm
  have he := hd₂.unique hA
  rw [←h 0,←mount_comm_product K (B 0) (B 0)] at he
  have he' : deriv B 0=mountCommutator K (B 0) := by
    apply matrixSquareSylvester_injective (B 0) hp
    simp only [matrixSquareSylvester_apply]
    simpa only [add_comm] using he
  rwa [←he']

private theorem mount_hasDeriv_sign_quotient (K : Matrix ι ι ℝ)
    (D B Q : ℝ→Matrix ι ι ℝ) (hp : IsUnit (B 0)) (hQ : DifferentiableAt ℝ Q 0)
    (h : ∀ t, Q t*B t=D t)
    (hD : HasDerivAt D (mountCommutator K (D 0)) 0)
    (hB : HasDerivAt B (mountCommutator K (B 0)) 0) :
    HasDerivAt Q (mountCommutator K (Q 0)) 0 := by
  have hd := hQ.hasDerivAt
  have hd₂ : HasDerivAt D (deriv Q 0*B 0+Q 0*mountCommutator K (B 0)) 0 := by
    convert hd.mul hB using 1
    exact funext fun t => (h t).symm
  have he := hd₂.unique hD
  rw [←h 0,←mount_comm_product K (Q 0) (B 0)] at he
  have he' : deriv Q 0=mountCommutator K (Q 0) :=
    mount_comm_right_cancel _ _ _ hp (add_right_cancel he)
  rwa [←he']

private theorem mount_hasDeriv_inverse (K : Matrix ι ι ℝ)
    (A : ℝ→Matrix ι ι ℝ) (hA : AnalyticAt ℝ A 0) (hp : ∀ t, IsUnit (A t))
    (hd : HasDerivAt A (mountCommutator K (A 0)) 0) :
    HasDerivAt (fun t => (A t)⁻¹) (mountCommutator K (A 0)⁻¹) 0 := by
  let C := fun t => (A t)⁻¹
  have hI : AnalyticAt ℝ (Ring.inverse : Matrix ι ι ℝ→Matrix ι ι ℝ) (A 0) := by
    simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜:=ℝ) (hp 0).unit)
  have hc : AnalyticAt ℝ C 0 := by
    simpa only [C,Function.comp_def,Matrix.nonsing_inv_eq_ringInverse] using hI.comp hA
  have he (t : ℝ) : A t*C t=1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hp t))
  have hz : HasDerivAt (fun t => A t*C t) 0 0 := by
    simp only [he]
    exact hasDerivAt_const 0 _
  have hD := hd.mul hc.differentiableAt.hasDerivAt
  have hcompare : mountCommutator K (A 0)*C 0+A 0*deriv C 0=
      mountCommutator K (A 0)*C 0+A 0*mountCommutator K (C 0) := by
    rw [hD.unique hz,mount_comm_product,he]
    simp [mountCommutator]
  have hsol : deriv C 0=mountCommutator K (C 0) :=
    mount_comm_left_cancel _ _ _ (hp 0) (add_left_cancel hcompare)
  rw [←show C 0=(A 0)⁻¹ from rfl,←hsol]
  exact hc.differentiableAt.hasDerivAt

private theorem mount_comm_smul (K X : Matrix ι ι ℝ) (p : ℝ) :
    p • mountCommutator K X=mountCommutator K (p • X) := by
  simp only [mountCommutator,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

private theorem mount_hasDeriv_gram (S : SpectralPort ι) (K : Matrix M M ℝ)
    (B : ℝ→Matrix M M ℝ) (hB : AnalyticAt ℝ B 0) (hp : ∀ t, (B t).PosDef)
    (hd : HasDerivAt B (mountCommutator K (B 0)) 0) :
    HasDerivAt (fun t=>actualDressedOctetGram S (B t))
      (mountCommutator K (actualDressedOctetGram S (B 0))) 0 := by
  let A := fun i t => B t+S.mass i • (1:Matrix M M ℝ)
  let f := fun i t => S.p i • (A i t)⁻¹
  have hfi (i : ι) : HasDerivAt (f i) (mountCommutator K (f i 0)) 0 := by
    have hA : AnalyticAt ℝ (A i) 0 := hB.add analyticAt_const
    have hI (t : ℝ) : IsUnit (A i t) :=
      ((hp t).add_posSemidef (Matrix.PosSemidef.one.smul (S.positive i).le)).isUnit
    have hz : mountCommutator K (A i 0)=mountCommutator K (B 0) := by
      simp only [A,mountCommutator,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_one,Matrix.one_mul,add_sub_add_right_eq_sub]
    have hAi : HasDerivAt (A i) (mountCommutator K (A i 0)) 0 := by
      rw [hz]
      exact hd.add_const _
    change HasDerivAt (fun t=>S.p i • (A i t)⁻¹)
      (mountCommutator K (S.p i • (A i 0)⁻¹)) 0
    rw [←mount_comm_smul]
    exact HasDerivAt.fun_const_smul (S.p i) (mount_hasDeriv_inverse K (A i) hA hI hAi)
  have hS : HasDerivAt (fun t => ∑ i, f i t) (mountCommutator K (∑ i, f i 0)) 0 := by
    have hs := HasDerivAt.fun_sum (u := (Finset.univ:Finset ι)) (fun i _ => hfi i)
    simpa only [mountCommutator,Matrix.mul_sum,Matrix.sum_mul,Finset.sum_sub_distrib] using hs
  change HasDerivAt (fun t => (2:ℝ) • (B t*∑ i, f i t))
    (mountCommutator K ((2:ℝ) • (B 0*∑ i, f i 0))) 0
  rw [←mount_comm_smul]
  exact HasDerivAt.fun_const_smul (2:ℝ) (mount_hasDeriv_product K hd hS)

theorem actual_loaded_controls_zero_motion (S : SpectralPort ι) (x a b : ℝ) :
    let K := actualSignedMountMotion S x a b
    let B := fun t => actualDressedOctetMagnitude S (t*x) (t*a) (t*b)
    let Q := fun t => actualDressedOctetSign S (t*x) (t*a) (t*b)
    let R := fun t => actualDressedOctetGramRoot S (t*x) (t*a) (t*b)
    HasDerivAt B (mountCommutator K (B 0)) 0 ∧
    HasDerivAt Q (mountCommutator K (Q 0)) 0 ∧
    HasDerivAt R (mountCommutator K (R 0)) 0 := by
  intro K B Q R
  let D := fun t => tensorMass (diagonal S.mass) S.column (t*x) (t*a) (t*b)
  let D₀ := (diagonal S.mass) ⊗ₖ (G0:Matrix Copy Copy ℝ)
  have h0 : D 0=D₀ := by
    simp only [D,D₀,zero_mul,tensorMass]
    have hz : Gr (0:ℝ) 0 0=0 := by
      ext i j
      rcases i with i|i <;> rcases j with j|j <;>
        fin_cases i <;> fin_cases j <;> simp [Gr,qblock]
    rw [hz,Matrix.kronecker_zero,add_zero]
  have hd : HasDerivAt D (mountCommutator K (D 0)) 0 := by
    rw [h0]
    exact actual_signed_mount_body_zero_jet S x a b
  obtain ⟨hb,hq,hr⟩ := actual_octet_controls_analytic_in_signed_settings S
    (fun t:ℝ=>t*x) (fun t:ℝ=>t*a) (fun t:ℝ=>t*b) 0
    (analyticAt_id.mul analyticAt_const) (analyticAt_id.mul analyticAt_const)
    (analyticAt_id.mul analyticAt_const)
  have hC (t : ℝ) : (B t).PosDef ∧ B t*B t=D t*D t ∧ Q t*B t=D t ∧
      (R t).PosDef ∧ R t*R t=actualDressedOctetGram S (B t) :=
    actual_dressed_octet_positive_controls S (t*x) (t*a) (t*b)
  have hD₂ : HasDerivAt (fun t => D t*D t) (mountCommutator K (D 0*D 0)) 0 :=
    mount_hasDeriv_product K hd hd
  have hB : HasDerivAt B (mountCommutator K (B 0)) 0 :=
    mount_hasDeriv_positive_square_root K _ B (hC 0).1 hb.differentiableAt
      (fun t => (hC t).2.1) hD₂
  have hQ : HasDerivAt Q (mountCommutator K (Q 0)) 0 :=
    mount_hasDeriv_sign_quotient K D B Q (hC 0).1.isUnit hq.differentiableAt
      (fun t => (hC t).2.2.1) hd hB
  have hR : HasDerivAt R (mountCommutator K (R 0)) 0 :=
    mount_hasDeriv_positive_square_root K _ R (hC 0).2.2.2.1 hr.differentiableAt
      (fun t => (hC t).2.2.2.2) (mount_hasDeriv_gram S K B hb (fun t => (hC t).1) hB)
  exact ⟨hB,hQ,hR⟩

#print axioms actual_loaded_controls_zero_motion
end SAQG.Full.Dynamics
