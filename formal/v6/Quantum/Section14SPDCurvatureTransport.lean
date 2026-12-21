import Quantum.Section14InvariantMetrics

/-! §14's actual SPD connection and curvature commute with the
verified affine congruence, including the chart derivative. This
uses the actual inverse-dependent connection, not a posited
curvature-preserving tangent map. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix NormedSpace
namespace SAQG.Quantum

noncomputable def section14RealCongr (G X : Section14RealMatrix) : Section14RealMatrix := G*X*Gᵀ

theorem section14SPDChristoffel_congruence (G Q X Y : Section14RealMatrix)
    (hG : IsUnit G.det) :
    section14SPDChristoffel (section14RealCongr G Q) (section14RealCongr G X) (section14RealCongr G Y) =
      section14RealCongr G (section14SPDChristoffel Q X Y) := by
  let T := Gᵀ
  have hG' : G⁻¹*G=1 := Matrix.nonsing_inv_mul _ hG
  have hT : IsUnit T.det := by simpa [T,Matrix.det_transpose] using hG
  have hT' : T*T⁻¹=1 := Matrix.mul_nonsing_inv _ hT
  have hProd (Z W : Section14RealMatrix) :
      (G*Z*T)*(T⁻¹*(Q⁻¹*G⁻¹))*(G*W*T) = G*(Z*Q⁻¹*W)*T := by
    calc
      _ = G*Z*(T*T⁻¹)*Q⁻¹*(G⁻¹*G)*W*T := by noncomm_ring
      _ = _ := by rw [hT',hG',mul_one,mul_one]; noncomm_ring
  unfold section14RealCongr section14SPDChristoffel
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  change (-1/2:ℝ) • ((G*X*T)*(T⁻¹*(Q⁻¹*G⁻¹))*(G*Y*T)+
     (G*Y*T)*(T⁻¹*(Q⁻¹*G⁻¹))*(G*X*T)) = _
  rw [hProd X Y,hProd Y X]
  simp only [T,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul]

theorem section14SPDChristoffel_congruence_deriv (G W X Y : Section14RealMatrix)
    (hG : IsUnit G.det) :
    deriv (fun t : ℝ => section14SPDChristoffel (section14RealCongr G (exp (t • W)))
      (section14RealCongr G X) (section14RealCongr G Y)) 0 =
      section14RealCongr G (deriv (fun t : ℝ => section14SPDChristoffel (exp (t • W)) X Y) 0) := by
  have hh := section14SPDChristoffel_identity_rate W X Y
  have hEq : (fun t : ℝ => section14SPDChristoffel (section14RealCongr G (exp (t • W)))
      (section14RealCongr G X) (section14RealCongr G Y)) =
      (fun t : ℝ => G*section14SPDChristoffel (exp (t • W)) X Y*Gᵀ) := by
    funext t
    exact section14SPDChristoffel_congruence G _ X Y hG
  rw [hEq,((hh.const_mul G).mul_const Gᵀ).deriv,hh.deriv] <;> rfl

noncomputable def section14SPDOrbitCurvature (G X Y Z : Section14RealMatrix) :
    Section14RealMatrix :=
  let g := section14RealCongr G
  let Q := g 1
  deriv (fun t : ℝ => section14SPDChristoffel (g (exp (t • X))) (g Y) (g Z)) 0 -
    deriv (fun t : ℝ => section14SPDChristoffel (g (exp (t • Y))) (g X) (g Z)) 0+
    section14SPDChristoffel Q (g X) (section14SPDChristoffel Q (g Y) (g Z)) -
    section14SPDChristoffel Q (g Y) (section14SPDChristoffel Q (g X) (g Z))

theorem section14SPDOrbitCurvature_transport (G X Y Z : Section14RealMatrix)
    (hG : IsUnit G.det) :
    section14SPDOrbitCurvature G X Y Z = section14RealCongr G (section14SPDCurvatureIdentity X Y Z) := by
  unfold section14SPDOrbitCurvature
  dsimp only
  rw [section14SPDChristoffel_congruence_deriv G X Y Z hG,
    section14SPDChristoffel_congruence_deriv G Y X Z hG,
    section14SPDChristoffel_congruence G 1 Y Z hG,
    section14SPDChristoffel_congruence G 1 X Z hG,
    section14SPDChristoffel_congruence G 1 X (section14SPDChristoffel 1 Y Z) hG,
    section14SPDChristoffel_congruence G 1 Y (section14SPDChristoffel 1 X Z) hG]
  simp only [section14SPDCurvatureIdentity,section14RealCongr,mul_sub,sub_mul,mul_add,add_mul]

theorem section14SPDOrbitCurvature_actual_contraction (G X Y : Section14RealMatrix)
    (hG : IsUnit G.det) (hX : Xᵀ=X) (hY : Yᵀ=Y) :
    section14SPDMetric (section14RealCongr G 1) (section14SPDOrbitCurvature G X Y Y)
      (section14RealCongr G X) = -section14FrobSq (section14Comm X Y)/4 := by
  rw [section14SPDOrbitCurvature_transport G X Y Y hG]
  calc
    _ = section14SPDMetric 1 (section14SPDCurvatureIdentity X Y Y) X :=
      section14SPDMetric_congruence G 1 _ _ hG
    _ = _ := section14SPD_actual_pointwise_curvature X Y hX hY

#print axioms section14SPDChristoffel_congruence
#print axioms section14SPDChristoffel_congruence_deriv
#print axioms section14SPDOrbitCurvature_transport
#print axioms section14SPDOrbitCurvature_actual_contraction
end SAQG.Quantum
