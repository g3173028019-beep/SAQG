import Dynamics.DressedControlSystem
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The actual finite static residual energy on a straight control variation
has a strictly positive second derivative at the source equilibrium in
each nonzero direction. This does not add momenta or assign a dynamical
spectrum to the comparators. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 1450000
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ]

def dressedControlLine (C δ : DressedControlState ι κ ν) (t : ℝ) :
    DressedControlState ι κ ν :=
  ⟨C.B+t • δ.B,C.S+t • δ.S,C.X+t • δ.X,C.R+t • δ.R,C.V+t • δ.V⟩

def dressedControlResidual (H : Matrix ι ι ℝ) (D : Matrix κ κ ℝ)
    (EL : Matrix (ι×κ) κ ℝ) (E : Matrix κ ν ℝ) (J : Matrix ν ν ℝ)
    (C : DressedControlState ι κ ν) : DressedControlState ι κ ν :=
  ⟨C.B*C.B-D*D, C.S*C.B-D,
    loadedPairImpedance H C.B*C.X-((1:Matrix ι ι ℝ) ⊗ₖ C.B)*EL,
    C.R*C.R-(2:ℝ) • (ELᵀ*C.X), (2:ℝ) • C.V-C.R*(E+C.S*E*J)⟩

def dressedControlLinear (H : Matrix ι ι ℝ) (EL : Matrix (ι×κ) κ ℝ)
    (E : Matrix κ ν ℝ) (J : Matrix ν ν ℝ) (C δ : DressedControlState ι κ ν) :
    DressedControlState ι κ ν :=
  ⟨C.B*δ.B+δ.B*C.B,δ.S*C.B+C.S*δ.B,
   loadedPairImpedance H C.B*δ.X+((1:Matrix ι ι ℝ) ⊗ₖ δ.B)*(C.X-EL),
   C.R*δ.R+δ.R*C.R-(2:ℝ) • (ELᵀ*δ.X),
   (2:ℝ) • δ.V-δ.R*(E+C.S*E*J)-C.R*(δ.S*E*J)⟩

def dressedControlQuadratic (E : Matrix κ ν ℝ) (J : Matrix ν ν ℝ)
    (δ : DressedControlState ι κ ν) : DressedControlState ι κ ν :=
  ⟨δ.B*δ.B,δ.S*δ.B,((1:Matrix ι ι ℝ) ⊗ₖ δ.B)*δ.X,
    δ.R*δ.R,-(δ.R*(δ.S*E*J))⟩

abbrev DressedControlEntry (ι κ ν : Type*) :=
  (κ×κ) ⊕ (κ×κ) ⊕ ((ι×κ)×κ) ⊕ (κ×κ) ⊕ (κ×ν)

def dressedControlEntry (C : DressedControlState ι κ ν) : DressedControlEntry ι κ ν → ℝ
  | .inl (i,j) => C.B i j
  | .inr (.inl (i,j)) => C.S i j
  | .inr (.inr (.inl (i,j))) => C.X i j
  | .inr (.inr (.inr (.inl (i,j)))) => C.R i j
  | .inr (.inr (.inr (.inr (i,j)))) => C.V i j

theorem dressed_residual_line_is_exact_quadratic
    (H : Matrix ι ι ℝ) (D : Matrix κ κ ℝ) (EL : Matrix (ι×κ) κ ℝ)
    (E : Matrix κ ν ℝ) (J : Matrix ν ν ℝ) (C δ : DressedControlState ι κ ν)
    (h : DressedControlEquations H D EL E J C) (t : ℝ) (i : DressedControlEntry ι κ ν) :
    dressedControlEntry (dressedControlResidual H D EL E J (dressedControlLine C δ t)) i=
      t*dressedControlEntry (dressedControlLinear H EL E J C δ) i+
        t^2*dressedControlEntry (dressedControlQuadratic E J δ) i := by
  have hb : (C.B+t • δ.B)*(C.B+t • δ.B)-D*D=
      t • (C.B*δ.B+δ.B*C.B)+t^2 • (δ.B*δ.B) := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      h.bodySquare,pow_two,smul_add]
    abel
  have hs : (C.S+t • δ.S)*(C.B+t • δ.B)-D=
      t • (δ.S*C.B+C.S*δ.B)+t^2 • (δ.S*δ.B) := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      h.signBody,pow_two,smul_add]
    abel
  have hx : loadedPairImpedance H (C.B+t • δ.B)*(C.X+t • δ.X)-
      ((1:Matrix ι ι ℝ) ⊗ₖ (C.B+t • δ.B))*EL =
      t • (loadedPairImpedance H C.B*δ.X+((1:Matrix ι ι ℝ) ⊗ₖ δ.B)*(C.X-EL))+
        t^2 • (((1:Matrix ι ι ℝ) ⊗ₖ δ.B)*δ.X) := by
    rw [show loadedPairImpedance H (C.B+t • δ.B)=
        loadedPairImpedance H C.B+t • ((1:Matrix ι ι ℝ) ⊗ₖ δ.B) by
      simp [loadedPairImpedance,Matrix.kronecker_add,Matrix.kronecker_smul,add_assoc]]
    simp only [Matrix.kronecker_add,Matrix.kronecker_smul,Matrix.add_mul,Matrix.mul_add,
      Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,smul_smul,h.pairSolve,pow_two,smul_add,smul_sub]
    abel
  have hr : (C.R+t • δ.R)*(C.R+t • δ.R)-(2:ℝ) • (ELᵀ*(C.X+t • δ.X))=
      t • (C.R*δ.R+δ.R*C.R-(2:ℝ) • (ELᵀ*δ.X))+t^2 • (δ.R*δ.R) := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      h.gramSquare,pow_two,smul_add,smul_sub]
    rw [mul_comm (2:ℝ) t]
    abel
  have hv : (2:ℝ) • (C.V+t • δ.V)-
      (C.R+t • δ.R)*(E+(C.S+t • δ.S)*E*J)=
      t • ((2:ℝ) • δ.V-δ.R*(E+C.S*E*J)-C.R*(δ.S*E*J))+
        t^2 • (-(δ.R*(δ.S*E*J))) := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      h.read,pow_two,smul_add,smul_sub,smul_neg]
    rw [mul_comm (2:ℝ) t]
    abel
  rcases i with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · simpa [dressedControlEntry,dressedControlResidual,dressedControlLinear,dressedControlQuadratic,
      dressedControlLine,mul_add] using congrArg (fun A : Matrix κ κ ℝ => A i j) hb
  · simpa [dressedControlEntry,dressedControlResidual,dressedControlLinear,dressedControlQuadratic,
      dressedControlLine,mul_add] using congrArg (fun A : Matrix κ κ ℝ => A i j) hs
  · simpa [dressedControlEntry,dressedControlResidual,dressedControlLinear,dressedControlQuadratic,
      dressedControlLine,mul_add] using congrArg (fun A : Matrix (ι×κ) κ ℝ => A i j) hx
  · simpa [dressedControlEntry,dressedControlResidual,dressedControlLinear,dressedControlQuadratic,
      dressedControlLine] using congrArg (fun A : Matrix κ κ ℝ => A i j) hr
  · simpa [dressedControlEntry,dressedControlResidual,dressedControlLinear,dressedControlQuadratic,
      dressedControlLine] using congrArg (fun A : Matrix κ ν ℝ => A i j) hv

def actualStaticDressedEnergy
    (H : Matrix ι ι ℝ) (D : Matrix κ κ ℝ) (EL : Matrix (ι×κ) κ ℝ)
    (E : Matrix κ ν ℝ) (J : Matrix ν ν ℝ) (C : DressedControlState ι κ ν)
    (w : DressedControlEntry ι κ ν→ℝ) : ℝ :=
  ∑ i, w i*(dressedControlEntry (dressedControlResidual H D EL E J C) i)^2

private theorem derivative_squared_control_line {q : Type*} [Fintype q]
    (w L Q : q→ℝ) :
    HasDerivAt (deriv (fun t : ℝ => ∑ i, w i*(t*L i+t^2*Q i)^2))
      (∑ i, 2*w i*(L i)^2) 0 := by
  let u := fun (i : q) (t : ℝ) => t*L i+t^2*Q i
  let v := fun (i : q) (t : ℝ) => L i+2*t*Q i
  have hU (i : q) (t : ℝ) : HasDerivAt (u i) (v i t) t := by
    have hId : HasDerivAt (fun y : ℝ => y) 1 t := hasDerivAt_id t
    have hL : HasDerivAt (fun y : ℝ => y*L i) (L i) t := by
      simpa only [one_mul] using hId.mul_const (L i)
    have hQ : HasDerivAt (fun y : ℝ => y^2*Q i) (2*t*Q i) t := by
      convert (hId.pow 2).mul_const (Q i) using 1 <;> norm_num
    exact hL.add hQ
  have hg : deriv (fun t : ℝ => ∑ i, w i*(u i t)^2)=
      fun t => ∑ i, w i*(2*u i t*v i t) := by
    funext t
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro i _
    simpa [mul_assoc] using ((hU i t).pow 2).const_mul (w i)
  change HasDerivAt (deriv (fun t : ℝ => ∑ i, w i*(u i t)^2)) _ 0
  rw [hg]
  apply HasDerivAt.fun_sum
  intro i _
  have hV : HasDerivAt (v i) (2*Q i) 0 := by
    have hId : HasDerivAt (fun y : ℝ => y) 1 0 := hasDerivAt_id 0
    have h0 : HasDerivAt (fun y : ℝ => L i+(2*y)*Q i) (2*Q i) 0 := by
      simpa only [id,mul_one] using
        ((hId.const_mul 2).mul_const (Q i)).const_add (L i)
    exact h0
  convert (((hU i 0).const_mul 2).mul hV).const_mul (w i) using 1
  simp only [u,v,zero_mul,zero_pow (by decide : (2:ℕ)≠0),zero_add,add_zero]
  ring

theorem actual_static_dressed_restoring_stiffness
    (H : Matrix ι ι ℝ) (D : Matrix κ κ ℝ) (EL : Matrix (ι×κ) κ ℝ)
    (E : Matrix κ ν ℝ) (J : Matrix ν ν ℝ) (C δ : DressedControlState ι κ ν)
    (hH : H.PosDef) (h : DressedControlEquations H D EL E J C)
    (w : DressedControlEntry ι κ ν→ℝ) (hw : ∀ i, 0<w i)
    (hδ : ¬(δ.B=0 ∧ δ.S=0 ∧ δ.X=0 ∧ δ.R=0 ∧ δ.V=0)) :
    let energy := fun t => actualStaticDressedEnergy H D EL E J (dressedControlLine C δ t) w
    deriv (deriv energy) 0=
      (∑ i, 2*w i*(dressedControlEntry (dressedControlLinear H EL E J C δ) i)^2) ∧
    0<deriv (deriv energy) 0 := by
  intro energy
  let L := dressedControlEntry (dressedControlLinear H EL E J C δ)
  let Q := dressedControlEntry (dressedControlQuadratic E J δ)
  have hE : energy=(fun t => ∑ i, w i*(t*L i+t^2*Q i)^2) := by
    funext t
    unfold energy actualStaticDressedEnergy
    simp only [dressed_residual_line_is_exact_quadratic H D EL E J C δ h,L,Q]
  have he := (derivative_squared_control_line w L Q).deriv
  change deriv (deriv energy) 0=∑ i, 2*w i*(L i)^2 ∧ 0<deriv (deriv energy) 0
  rw [hE,he]
  constructor
  · rfl
  · have hn : ∃ i, L i≠0 := by
      by_contra! hall
      have hj : DressedControlHomogeneous H EL E J C δ :=
        ⟨by ext i j; exact hall (.inl (i,j)),
         by ext i j; exact hall (.inr (.inl (i,j))),
         by ext i j; exact hall (.inr (.inr (.inl (i,j)))),
         by ext i j; exact hall (.inr (.inr (.inr (.inl (i,j))))),
         by ext i j; exact hall (.inr (.inr (.inr (.inr (i,j)))))⟩
      exact hδ (actual_dressed_controls_jacobian_no_kernel H hH EL E J C δ h.bodyPositive h.rootPositive hj)
    obtain ⟨i,hi⟩ := hn
    exact Finset.sum_pos' (fun j _ => mul_nonneg
      (mul_nonneg (by norm_num) (hw j).le) (sq_nonneg (L j)))
      ⟨i,Finset.mem_univ i,mul_pos (mul_pos (by norm_num) (hw i)) (sq_pos_of_ne_zero hi)⟩

#print axioms dressed_residual_line_is_exact_quadratic
#print axioms actual_static_dressed_restoring_stiffness
end SAQG.Full.Dynamics
