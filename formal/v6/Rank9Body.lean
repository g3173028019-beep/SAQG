import Rank9Base
/-! Axial body current and its genuine acceleration, in the original chart. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.Quiet9
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (nativeNormalBasis SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 2500
attribute [local irreducible] movingLaboratory movingU movingInv


def rot (θ : ℝ) (X : M3) : M3 := GInv 0 θ 0*X*G 0 θ 0

theorem rot_add (θ : ℝ) (X Y : M3) : rot θ (X+Y) = rot θ X + rot θ Y := by
  simp [rot,Matrix.mul_add,Matrix.add_mul]

theorem rot_smul (θ t : ℝ) (X : M3) : rot θ (t • X) = t • rot θ X := by
  simp [rot]

theorem rot_bracket (θ : ℝ) (X Y : M3) :
    bracket (rot θ X) (rot θ Y) = rot θ (bracket X Y) := by
  simp only [bracket,rot,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (G 0 θ 0) (GInv 0 θ 0),G_inverse,Matrix.one_mul,
    ← Matrix.mul_assoc (G 0 θ 0) (GInv 0 θ 0),G_inverse,Matrix.one_mul]

theorem centre (κ θ α : ℝ) :
    Commute (T0 κ) (G α θ α) := by
  have h3 : Commute (T0 κ) t3 := by
    change T0 κ*t3 = t3*T0 κ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T0,t3,mul_comm]
  have h2 : Commute (T0 κ) t2 := by
    change T0 κ*t2 = t2*T0 κ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T0,t2,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
  exact (((h3.smul_right α).exp_right).mul_right ((h2.smul_right θ).exp_right)).mul_right
    ((h3.smul_right α).exp_right)

theorem rot_T0 (κ θ : ℝ) : rot θ (T0 κ) = T0 κ := by
  rw [rot,Matrix.mul_assoc,(centre κ θ 0).eq,← Matrix.mul_assoc,
    mul_eq_one_comm.mp (G_inverse 0 θ 0), Matrix.one_mul]

theorem rot_t2 (θ : ℝ) : rot θ t2 = t2 := by
  simpa [rot,GInv,G,E_zero,Ad] using Ad_self t2 (-θ)

def axialBody (k θ z : ℝ) : M3 :=
  k • (Ad t3 (Ad t2 t3 (-θ)) (-(k*z))+t3)

theorem axialBody_zero (k θ : ℝ) : axialBody k θ 0 = rot θ (Kz k θ) := by
  simp only [axialBody,rot,Kz,EulerRight,EulerCore,Ad,G,GInv,mul_zero,neg_zero,E_zero,
    Matrix.one_mul,Matrix.mul_one,zero_smul,add_zero,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,smul_add,Matrix.mul_assoc]
  rw [E_cancel',Matrix.mul_one,← Matrix.mul_assoc (E t2 (-θ)) (E t2 θ), E_cancel', Matrix.one_mul,neg_neg]

private theorem comm_t1_t3 : bracket t1 t3 = t2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bracket,t1,t2,t3,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.vecMul_diagonal] <;>
    ring_nf <;> norm_num [Complex.I_sq]

private theorem body_rot_deriv (X : M3) :
    HasDerivAt (fun s : ℝ => Ad t3 X (-s)) (bracket X t3) 0 := by
  have l := (E_derivative t3 0).scomp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).fun_neg) (by simp)
  have d := (l.mul_const X).fun_mul (E_derivative t3 0)
  simp only [Function.comp_def,E_zero,Matrix.one_mul,Matrix.mul_one,neg_smul,one_smul,
    Matrix.neg_mul] at d
  simpa only [Ad,neg_neg,neg_zero,E_zero,Matrix.one_mul,bracket,sub_eq_add_neg,add_comm] using! d

theorem axialBody_deriv (k θ : ℝ) :
    HasDerivAt (axialBody k θ) (rot θ ((k^2*Real.sin θ) • t2)) 0 := by
  have dd := (body_rot_deriv (Ad t2 t3 (-θ))).scomp_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).const_mul k) (by simp)
  have d := (dd.add_const t3).const_smul k
  have e : bracket (Ad t2 t3 (-θ)) t3 = Real.sin θ • t2 := by
    rw [t2_conjugates_t3,Real.cos_neg,Real.sin_neg,neg_smul,sub_neg_eq_add,bracket_add,
      bracket_smul,bracket_smul,comm_t1_t3,show bracket t3 t3=0 by simp [bracket],smul_zero,zero_add]
  rw [e] at d
  simpa only [axialBody,Function.comp_def,mul_one,rot_smul,rot_t2,smul_smul,← mul_assoc,
    pow_two,Pi.smul_def] using! d

end
end SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

