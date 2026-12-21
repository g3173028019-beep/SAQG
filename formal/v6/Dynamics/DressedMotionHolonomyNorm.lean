import Dynamics.DressedMotionBerryOrigin
import Dynamics.DressedMotionJointLoss

/-! Exact norm of the infinitesimal oriented-rectangle generator in the
physical copy space. This does not assert existence of any isolated band
or of finite-time adiabatic following. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
open Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator Topology
namespace SAQG.Full.Dynamics

local notation "R" => MountedSignedCoordinate
local notation "K" => Matrix Copy Copy ℝ

def mountedSignedGamma (r : R) : K := Gr (r 0) (r 1) (r 2)

private theorem mounted_gamma_add (X Y : R) :
    mountedSignedGamma (X+Y)=mountedSignedGamma X+mountedSignedGamma Y := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;> simp [mountedSignedGamma,Gr,qblock,PiLp.add_apply] <;> ring

private theorem mounted_gamma_symm (X : R) : (mountedSignedGamma X)ᵀ=mountedSignedGamma X := by
  simp [mountedSignedGamma,Gr,Matrix.fromBlocks_transpose]

private theorem mounted_gamma_sq (X : R) :
    mountedSignedGamma X*mountedSignedGamma X=‖X‖^2 • (1:K) := by
  rw [actual_signed_coordinate_norm_sq]
  simpa only [mountedSignedGamma,pow_two] using Gr_sq (X 0) (X 1) (X 2)

theorem mounted_orthogonal_axis_gamma_commutator (X Y : R)
    (hX : ‖X‖^2=1) (hY : ‖Y‖^2=1) (hXY : ‖X+Y‖^2=2) :
    mountedSignedGamma X*mountedSignedGamma Y-mountedSignedGamma Y*mountedSignedGamma X=
    (2:ℝ) • (mountedSignedGamma X*mountedSignedGamma Y) := by
  let A := mountedSignedGamma X
  let B := mountedSignedGamma Y
  have hA : A*A=1 := by simpa only [A,hX,one_smul] using mounted_gamma_sq X
  have hB : B*B=1 := by simpa only [B,hY,one_smul] using mounted_gamma_sq Y
  have hc : (A+B)*(A+B)=(2:ℝ) • (1:K) := by
    simpa only [mounted_gamma_add,hXY,A,B] using mounted_gamma_sq (X+Y)
  have hZ : A*B+B*A=0 := by
    calc
      _ = (A+B)*(A+B)-A*A-B*B := by noncomm_ring
      _ = _ := by rw [hc,hA,hB,two_smul]; abel
  have hC : B*A=-(A*B) := eq_neg_of_add_eq_zero_right hZ
  change A*B-B*A=(2:ℝ) • (A*B)
  rw [hC,sub_neg_eq_add,two_smul]

private theorem mounted_unit_gamma_product_norm (X Y : R)
    (hX : ‖X‖^2=1) (hY : ‖Y‖^2=1) :
    ‖mountedSignedGamma X*mountedSignedGamma Y‖=1 := by
  let A := mountedSignedGamma X
  let B := mountedSignedGamma Y
  have hA : A*A=1 := by simpa only [A,hX,one_smul] using mounted_gamma_sq X
  have hB : B*B=1 := by simpa only [B,hY,one_smul] using mounted_gamma_sq Y
  have htA : Aᵀ=A := mounted_gamma_symm X
  have htB : Bᵀ=B := mounted_gamma_symm Y
  have hP : star (A*B)*(A*B)=1 := by
    rw [←transpose_star_real,Matrix.transpose_mul,htB,htA]
    change B*A*(A*B)=1
    calc
      _ = B*(A*A)*B := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA,Matrix.mul_one,hB]
  have hn := CStarRing.norm_star_mul_self (x := A*B)
  rw [hP,norm_one] at hn
  change ‖A*B‖=1
  nlinarith [norm_nonneg (A*B)]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem actual_mounted_rectangle_generator_norm (S : SpectralPort ι) (X Y : R)
    (hX : ‖X‖^2=1) (hY : ‖Y‖^2=1) (hXY : ‖X+Y‖^2=2) (a b : ℝ) :
    ‖(a*b) • mountedBerryCurvature (actualSignedMountedPort S) 0 X Y‖=
      2*actualMountTransverseVariance S*|a*b| := by
  have hv : 0≤actualMountTransverseVariance S := by
    rw [actual_dressed_transverse_variance_exact]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [actual_signed_mounted_berry_curvature_origin]
  change ‖(a*b) • (actualMountTransverseVariance S •
    (mountedSignedGamma X*mountedSignedGamma Y-mountedSignedGamma Y*mountedSignedGamma X))‖=_
  rw [mounted_orthogonal_axis_gamma_commutator X Y hX hY hXY]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),
    mounted_unit_gamma_product_norm X Y hX hY,mul_one]
  ring

theorem constant_mounted_frame_curvature_zero
    {E n k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (V : Matrix n k ℝ) (p X Y : E) :
    mountedBerryCurvature (fun _ : E => V) p X Y=0 := by
  have hA (Y : E) : (fun q : E => mountedBerryOneForm (fun _ : E => V) q Y)=
      (fun _ => (0:Matrix k k ℝ)) := by
    funext q
    simp [mountedBerryOneForm]
  unfold mountedBerryCurvature
  rw [hA X,hA Y]
  have hx : mountedBerryOneForm (fun _ : E => V) p X=0 := congrFun (hA X) p
  have hy : mountedBerryOneForm (fun _ : E => V) p Y=0 := congrFun (hA Y) p
  simp [hx,hy]

#print axioms mounted_orthogonal_axis_gamma_commutator
#print axioms actual_mounted_rectangle_generator_norm
#print axioms constant_mounted_frame_curvature_zero
end SAQG.Full.Dynamics
