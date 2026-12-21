import Quantum.CompactEuler

/-! Actual combined quiet compact matrix path U and its real logarithmic
velocity, not just the sum of independent candidate quadratic rates. -/
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Quantum.CompactReference
noncomputable section
set_option maxHeartbeats 3500000

def referenceCompact (κ k y Z z θ chi : ℝ) : M3 :=
  P0 y * E (T0 κ) Z * G (k*z+chi) θ (k*z-chi)

def referenceRotatedLeft (κ k y Z z θ chi : ℝ) (dU : M3) : M3 :=
  E (T0 κ) (-Z)*P0Inverse y*dU*GInv (k*z+chi) θ (k*z-chi)

private theorem exponential_affine_h (X : M3) (a b : ℝ) :
    HasDerivAt (fun t => E X (a+b*t)) (b • (E X a*X)) 0 := by
  have he : (fun t : ℝ => E X (a+b*t)) = fun t => E X a * E (b • X) t := by
    funext t
    rw [E_add]
    have harg : E X (b*t) = E (b • X) t := by
      unfold E
      rw [smul_smul,mul_comm b t]
    rw [harg]
  rw [he]
  have H := (E_derivative (b • X) 0).const_mul (E X a)
  rw [E_zero,Matrix.one_mul,Matrix.mul_smul] at H
  exact H

private theorem E_diagonal_central_off (κ Z y : ℝ) : Off (Ad (T0 κ) (J y) (-Z)) := by
  unfold Ad T0
  rw [E_diagonal, E_diagonal]
  intro i j h
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, actual_J_off y i j h]

private theorem body_norm (κ k y Z z θ chi dy dZ dz dθ dchi : ℝ) (_hκ : 0<κ) :
    normSq κ (dy • Ad (T0 κ) (J y) (-Z)+dZ • T0 κ+
      EulerRight (k*z+chi) θ (k*dz+dchi) dθ (k*dz-dchi)) =
      normSq κ (compactCurrent κ k y z θ chi dy dZ dz dθ dchi) := by
  let X := Ad (T0 κ) (J y) (-Z)
  let V := EulerRight (k*z+chi) θ (k*dz+dchi) dθ (k*dz-dchi)
  have hXV : pair κ X V = 0 := by
    unfold pair
    rw [trace_block_off X V (E_diagonal_central_off κ Z y) (EulerRight_block _ _ _ _ _)]
    simp
  have hX0 : pair κ X (T0 κ) = 0 := by
    unfold pair
    rw [trace_block_off X (T0 κ) (E_diagonal_central_off κ Z y) (T0_block κ)]
    simp
  have hVX := (pair_symm κ V X).trans hXV
  have h0X := (pair_symm κ (T0 κ) X).trans hX0
  have hJV := actual_J_block_orthogonal κ y V (EulerRight_block _ _ _ _ _)
  have hJ0 := actual_J_block_orthogonal κ y (T0 κ) (T0_block κ)
  have hVJ := (pair_symm κ V (J y)).trans hJV
  have h0J := (pair_symm κ (T0 κ) (J y)).trans hJ0
  have hXX : pair κ X X = pair κ (J y) (J y) := pair_Ad κ (T0 κ) (J y) (J y) (-Z)
  change normSq κ (dy • X+dZ • T0 κ+V)=normSq κ (dy • J y+dZ • T0 κ+V)
  unfold normSq
  simp only [pair_add_left,pair_add_right,pair_smul_left,pair_smul_right,
    hXV,hVX,hX0,h0X,hJV,hVJ,hJ0,h0J,hXX,mul_zero,zero_add,add_zero]

private theorem rotate_body_product (A B C Ai Bi Ci dA dB dC : M3)
    (hA : Ai*A=1) (hB : Bi*B=1) (hC : C*Ci=1) :
    Bi*Ai*((dA*B+A*dB)*C+(A*B)*dC)*Ci =
      Bi*(Ai*dA)*B+Bi*dB+dC*Ci := by
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  have ht (X : M3) : Ai*(A*X)=X := by rw [← Matrix.mul_assoc,hA,Matrix.one_mul]
  have hq (X : M3) : Bi*(B*X)=X := by rw [← Matrix.mul_assoc,hB,Matrix.one_mul]
  simp only [hC,Matrix.mul_one,ht,hq]


/-- Exact rotated logarithmic current of the actual three-factor reference U. -/
theorem actual_reference_rotated_current (κ k y Z z θ chi dy dZ dz dθ dchi : ℝ) :
    let U := fun s : ℝ =>
      referenceCompact κ k (y+dy*s) (Z+dZ*s) (z+dz*s) (θ+dθ*s) (chi+dchi*s)
    referenceRotatedLeft κ k y Z z θ chi (opVelocity U 0) =
      dy • Ad (T0 κ) (J y) (-Z)+dZ • T0 κ+
        EulerRight (k*z+chi) θ (k*dz+dchi) dθ (k*dz-dchi) := by
  dsimp only
  let pg := fun s : ℝ => P0 (y+dy*s)
  let pc := fun s : ℝ => E (T0 κ) (Z+dZ*s)
  let g := fun s : ℝ => G ((k*z+chi)+(k*dz+dchi)*s) (θ+dθ*s) ((k*z-chi)+(k*dz-dchi)*s)
  let vP := E Q y*A*E t3 (-y)
  let dx := (dZ • (E (T0 κ) Z*T0 κ))
  have harg : HasDerivAt (fun s : ℝ => y+dy*s) dy 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul dy).const_add y
  have harg0 : (fun s : ℝ => y+dy*s) 0=y := by simp
  have hpg := (actual_path_derivative y).scomp_of_eq 0 harg harg0.symm
  have hpc : HasDerivAt pc dx 0 := exponential_affine_h _ Z dZ
  have hg : DifferentiableAt ℝ g 0 := by
    have hv := ((exponential_affine_h t3 (k*z+chi) (k*dz+dchi)).fun_mul
      (exponential_affine_h t2 θ dθ)).fun_mul
      (exponential_affine_h t3 (k*z-chi) (k*dz-dchi))
    exact hv.differentiableAt
  have hu :
      (fun s : ℝ =>
        referenceCompact κ k (y+dy*s) (Z+dZ*s) (z+dz*s) (θ+dθ*s) (chi+dchi*s))
        = fun s => pg s*pc s*g s := by
    funext s
    unfold referenceCompact pg pc g
    congr 2 <;> ring
  rw [hu]
  have hD := ((hpg.fun_mul hpc).fun_mul hg.hasDerivAt).deriv
  change opVelocity (fun i : ℝ => pg i*pc i*g i) 0 =
    (dy • vP*pc 0+pg 0*dx)*g 0+(pg 0*pc 0)*opVelocity g 0 at hD
  rw [hD]
  unfold referenceRotatedLeft
  have hpg0 : pg 0=P0 y := by simp [pg]
  have hpc0 : pc 0=E (T0 κ) Z := by simp [pc]
  have hg0 : g 0=G (k*z+chi) θ (k*z-chi) := by simp [g]
  rw [hpg0,hpc0,hg0]
  rw [rotate_body_product _ _ _ _ _ _ _ _ _ (actual_inverse y).1 (E_cancel' _ _)
    (G_inverse _ _ _)]
  have hp : P0Inverse y*vP=J y := by
    unfold vP
    rw [← (actual_path_derivative y).deriv]
    exact actual_left_current y
  have hE : E (T0 κ) (-Z)*dx=dZ • T0 κ := by
    unfold dx
    rw [Matrix.mul_smul,← Matrix.mul_assoc,E_cancel',Matrix.one_mul]
  rw [Matrix.mul_smul,hp,hE]
  have e : E (T0 κ) (-Z)*(dy • J y)*E (T0 κ) Z = dy • Ad (T0 κ) (J y) (-Z) := by
    unfold Ad
    rw [neg_neg, Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  have eg : opVelocity g 0 * GInv (k*z+chi) θ (k*z-chi) =
      EulerRight (k*z+chi) θ (k*dz+dchi) dθ (k*dz-dchi) :=
    actual_Euler_current (k*z+chi) θ (k*z-chi) (k*dz+dchi) dθ (k*dz-dchi)
  rw [eg]

theorem actual_combined_reference_line (κ k y Z z θ chi dy dZ dz dθ dchi : ℝ) (hκ : 0<κ) :
    let U := fun s : ℝ =>
      referenceCompact κ k (y+dy*s) (Z+dZ*s) (z+dz*s) (θ+dθ*s) (chi+dchi*s)
    normSq κ (referenceRotatedLeft κ k y Z z θ chi (opVelocity U 0)) =
      (3*κ/2)*dy^2+dZ^2+κ*k^2*(1+Real.cos θ)*dz^2+(κ/2)*dθ^2+κ*(1-Real.cos θ)*dchi^2 := by
  dsimp only
  rw [actual_reference_rotated_current, body_norm _ _ _ _ _ _ _ _ _ _ _ _ hκ]
  exact compact_line_element _ _ _ _ _ _ _ _ _ _ _ hκ

#print axioms actual_reference_rotated_current
#print axioms actual_combined_reference_line

end
end SAQG.Quantum.CompactReference
