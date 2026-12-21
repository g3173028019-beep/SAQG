import Foundation.WessZuminoDuffyIntegral

/-! The real Cartan density transforms by the full signed determinant,
not just the special triangular Duffy Jacobian. Its alternating map
is assembled from the literal matrix current and trace identities. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Function Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem cartan_add_right_wz (A B C C' : Mat3) :
    cartan A B (C+C') = cartan A B C + cartan A B C' := by
  rw [cartan_swap_right,cartan_add_mid,neg_add_rev,add_comm,
    ← cartan_swap_right A B C,← cartan_swap_right A B C']

theorem wzCartan_linearFrame (A B C : Mat3) (L : Matrix (Fin 3) (Fin 3) ℝ) :
    cartan (L 0 0 • A+L 1 0 • B+L 2 0 • C)
      (L 0 1 • A+L 1 1 • B+L 2 1 • C)
      (L 0 2 • A+L 1 2 • B+L 2 2 • C) = L.det • cartan A B C := by
  have hBCA := (cartan_cycle A B C).symm
  have hCAB : cartan C A B = cartan A B C := (cartan_cycle C A B)
  have hACB : cartan A C B = -cartan A B C := cartan_swap_right A C B
  have hBAC : cartan B A C = -cartan A B C := (cartan_cycle B A C).trans hACB
  have hCBA : cartan C B A = -cartan A B C := (cartan_cycle C B A).trans
    ((cartan_cycle B A C).trans hACB)
  simp only [cartan_add_left,cartan_add_mid,cartan_add_right_wz,cartan_smul_real_left,
    cartan_smul_real_mid,cartan_smul_real_right,cartan_dup_right,cartan_dup_outer,cartan_dup_left,
    hBCA,hCAB,hACB,hBAC,hCBA,smul_zero,zero_add,add_zero,Matrix.det_fin_three,Complex.real_smul]
  push_cast
  ring

theorem wzActualCartan_real_on_jacobian (U : SmoothSU3 Space3)
    (L : Space3 →L[ℝ] Space3) (p : Space3) :
    (cubeDensity U (L (spaceBasis 0)) (L (spaceBasis 1)) (L (spaceBasis 2)) p).re =
      L.det * (cubeDensity U (spaceBasis 0) (spaceBasis 1) (spaceBasis 2) p).re := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => L (spaceBasis j) i
  have hdet : L.det = M.det := by
    change L.toLinearMap.det = M.det
    rw [← LinearMap.det_toMatrix']
    congr 1
  have hE (v : Space3) : v =
      v 0 • spaceBasis 0 + v 1 • spaceBasis 1 + v 2 • spaceBasis 2 := by
    funext i
    fin_cases i <;> norm_num [spaceBasis,Pi.single_apply,Pi.add_apply,Pi.smul_apply]
  have hL (j : Fin 3) : current U p (L (spaceBasis j)) =
      M 0 j • current U p (spaceBasis 0) + M 1 j • current U p (spaceBasis 1) +
        M 2 j • current U p (spaceBasis 2) := by
    conv_lhs => rw [hE (L (spaceBasis j))]
    simp [M,wzCurrent_tangent_add,wzCurrent_tangent_smul]
  rw [hdet]
  simp only [cubeDensity,traceWedgeCube_eq,hL,wzCartan_linearFrame,Complex.mul_re,Complex.re_ofNat,
    Complex.im_ofNat,zero_mul,sub_zero,Complex.smul_re,smul_eq_mul]
  ring

end SAQG.Foundation.WessZumino
