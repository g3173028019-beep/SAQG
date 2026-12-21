import Gravity.MaterialNashTorusFourierDeriv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The original SAQG §9 compact angular generator, actual SU(3)
return matrix, and smooth seam trivialization on the auxiliary torus.
No replacement with a genuinely periodic physical compact field. -/
noncomputable section
open Function UnitAddTorus NormedSpace
open scoped Matrix Matrix.Norms.Operator Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1400000

abbrev SeamMat := Matrix (Fin 3) (Fin 3) ℂ
def physicalSeamT3 : SeamMat := Matrix.diagonal ![Complex.I/2,-Complex.I/2,0]
def physicalSeamWs : SeamMat := Matrix.diagonal ![-1,-1,1]
def physicalAngularPath (y : ℝ) : SeamMat := NormedSpace.exp (y • physicalSeamT3)

theorem original_angular_path_add (y z : ℝ) :
    physicalAngularPath (y+z)=physicalAngularPath y*physicalAngularPath z := by
  unfold physicalAngularPath
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl physicalSeamT3).smul_left y).smul_right z)

@[simp] theorem original_angular_path_zero : physicalAngularPath 0=1 := by
  simp [physicalAngularPath]

theorem original_angular_path_inverse (y : ℝ) :
    physicalAngularPath (-y)*physicalAngularPath y=1 ∧
      physicalAngularPath y*physicalAngularPath (-y)=1 := by
  constructor
  · rw [←original_angular_path_add,neg_add_cancel,original_angular_path_zero]
  · rw [←original_angular_path_add,add_neg_cancel,original_angular_path_zero]

theorem original_angular_path_smooth : ContDiff ℝ ∞ physicalAngularPath := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  exact ((NormedSpace.exp_analytic (𝕂:=ℝ) (y • physicalSeamT3)).contDiffAt).comp y
    (contDiff_id.smul contDiff_const).contDiffAt

theorem original_angular_path_actual_endpoint :
    physicalAngularPath (2*Real.pi)=physicalSeamWs := by
  have E : (2*Real.pi) • physicalSeamT3 = Matrix.diagonal
      ![(Real.pi:ℂ)*Complex.I,-((Real.pi:ℂ)*Complex.I),0] := by
    unfold physicalSeamT3
    rw [←Matrix.diagonal_smul]
    congr 1
    funext i
    fin_cases i <;> simp [Algebra.smul_def] <;> ring
  unfold physicalAngularPath physicalSeamWs
  rw [E,Matrix.exp_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [←Complex.exp_eq_exp_ℂ,Complex.exp_pi_mul_I,Complex.exp_neg_pi_mul_I]

theorem original_physical_seam_involution : physicalSeamWs*physicalSeamWs=1 := by
  unfold physicalSeamWs
  rw [Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

theorem original_angular_path_negative_endpoint :
    physicalAngularPath (-(2*Real.pi))=physicalSeamWs := by
  have I := (original_angular_path_inverse (2*Real.pi)).1
  rw [original_angular_path_actual_endpoint] at I
  calc
    _ = (physicalAngularPath (-(2*Real.pi))*physicalSeamWs)*physicalSeamWs := by
      rw [Matrix.mul_assoc,original_physical_seam_involution,Matrix.mul_one]
    _ = _ := by rw [I,Matrix.one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def nativeSeamUntwist (θ : E→L[ℝ]ℝ) (R : E→SeamMat) : E→SeamMat :=
  fun x=>physicalAngularPath (θ x)*R x*physicalAngularPath (-θ x)

def nativeSeamTwist (θ : E→L[ℝ]ℝ) (A : E→SeamMat) : E→SeamMat :=
  fun x=>physicalAngularPath (-θ x)*A x*physicalAngularPath (θ x)

theorem original_seam_untwist_smooth (θ : E→L[ℝ]ℝ) (R : E→SeamMat)
    (S : ContDiff ℝ ∞ R) : ContDiff ℝ ∞ (nativeSeamUntwist θ R) :=
  ((original_angular_path_smooth.comp θ.contDiff).mul S).mul
    (original_angular_path_smooth.comp θ.contDiff.neg)

theorem original_seam_twist_smooth (θ : E→L[ℝ]ℝ) (A : E→SeamMat)
    (S : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (nativeSeamTwist θ A) :=
  ((original_angular_path_smooth.comp θ.contDiff.neg).mul S).mul
    (original_angular_path_smooth.comp θ.contDiff)

theorem original_seam_twist_untwist (θ : E→L[ℝ]ℝ) (R : E→SeamMat) :
    nativeSeamTwist θ (nativeSeamUntwist θ R)=R := by
  funext x
  unfold nativeSeamTwist nativeSeamUntwist
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,
      (original_angular_path_inverse (θ x)).1,Matrix.one_mul,
      Matrix.mul_assoc,(original_angular_path_inverse (θ x)).1,Matrix.mul_one]

theorem original_seam_untwist_twist (θ : E→L[ℝ]ℝ) (A : E→SeamMat) :
    nativeSeamUntwist θ (nativeSeamTwist θ A)=A := by
  funext x
  unfold nativeSeamUntwist nativeSeamTwist
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,
      (original_angular_path_inverse (θ x)).2,Matrix.one_mul,
      Matrix.mul_assoc,(original_angular_path_inverse (θ x)).2,Matrix.mul_one]

private theorem angular_path_shift (y : ℝ) :
    physicalAngularPath (y+2*Real.pi)=physicalAngularPath y*physicalSeamWs ∧
    physicalAngularPath (-(y+2*Real.pi))=physicalSeamWs*physicalAngularPath (-y) := by
  constructor
  · rw [original_angular_path_add,original_angular_path_actual_endpoint]
  · rw [show -(y+2*Real.pi)= -(2*Real.pi)+(-y) by ring,
        original_angular_path_add,original_angular_path_negative_endpoint]

theorem original_seam_untwist_periodic (θ : E→L[ℝ]ℝ) (v : E) (V : θ v=2*Real.pi)
    (R : E→SeamMat) (Tw : ∀ x,R (x+v)=physicalSeamWs*R x*physicalSeamWs) :
    Periodic (nativeSeamUntwist θ R) v := by
  intro x
  unfold nativeSeamUntwist
  rw [θ.map_add,V,Tw,(angular_path_shift _).1,(angular_path_shift _).2]
  calc
    _ = physicalAngularPath (θ x)*(physicalSeamWs*physicalSeamWs)*R x*
        (physicalSeamWs*physicalSeamWs)*physicalAngularPath (-(θ x)) := by noncomm_ring
    _ = _ := by simp only [original_physical_seam_involution,Matrix.mul_one]

theorem original_seam_twist_restores_physical_return (θ : E→L[ℝ]ℝ) (v : E)
    (V : θ v=2*Real.pi) (A : E→SeamMat) (P : Periodic A v) :
    ∀ x,nativeSeamTwist θ A (x+v)=physicalSeamWs*nativeSeamTwist θ A x*physicalSeamWs := by
  intro x
  unfold nativeSeamTwist
  rw [θ.map_add,V,P x,(angular_path_shift _).1,(angular_path_shift _).2]
  noncomm_ring

private theorem seam_W_unit : IsUnit physicalSeamWs := by
  rw [←original_angular_path_actual_endpoint]
  exact Matrix.isUnit_exp _

omit [NormedSpace ℝ E] in
theorem original_angular_physical_compact_field_seam
    (U R : E→SeamMat) (v : E)
    (Uret : ∀ x,U (x+v)=U x*physicalSeamWs)
    (Rret : ∀ x,R (x+v)=physicalSeamWs*R x*physicalSeamWs) :
    ∀ x,U (x+v)*NormedSpace.exp (R (x+v))=
      (U x*NormedSpace.exp (R x))*physicalSeamWs := by
  have WInv : physicalSeamWs⁻¹=physicalSeamWs := by
    have D := (Matrix.isUnit_iff_isUnit_det _).1 seam_W_unit
    calc
      _ = physicalSeamWs⁻¹*(physicalSeamWs*physicalSeamWs) := by
        rw [original_physical_seam_involution,Matrix.mul_one]
      _ = _ := by rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ D,Matrix.one_mul]
  intro x
  have Ex : NormedSpace.exp (physicalSeamWs*R x*physicalSeamWs) =
      physicalSeamWs*NormedSpace.exp (R x)*physicalSeamWs := by
    calc
      _ = NormedSpace.exp (physicalSeamWs*R x*physicalSeamWs⁻¹) :=
        congrArg (fun w : SeamMat=>NormedSpace.exp (physicalSeamWs*R x*w)) WInv.symm
      _ = physicalSeamWs*NormedSpace.exp (R x)*physicalSeamWs⁻¹ :=
        Matrix.exp_conj _ _ seam_W_unit
      _ = _ := by rw [WInv]
  rw [Uret,Rret,Ex]
  calc
    _ = U x*(physicalSeamWs*physicalSeamWs)*NormedSpace.exp (R x)*physicalSeamWs := by noncomm_ring
    _ = _ := by simp only [original_physical_seam_involution,Matrix.mul_one]

abbrev SeamPlane := Plane (Fin 4)

def originalNormalizedAngularCoordinate : SeamPlane→L[ℝ]ℝ :=
  (2*Real.pi) • ContinuousLinearMap.proj (3 : Fin 4)

theorem original_normalized_angular_translation :
    originalNormalizedAngularCoordinate (Pi.single (3 : Fin 4) 1)=2*Real.pi := by
  simp [originalNormalizedAngularCoordinate]

private theorem axial_nonangular_axis (i : Fin 4) (H : i≠3) :
    originalNormalizedAngularCoordinate (Pi.single i 1)=0 := by
  simp [originalNormalizedAngularCoordinate,Ne.symm H]

private theorem seam_axes_to_integer_periods (A : SeamPlane→SeamMat)
    (P : ∀ i : Fin 4,Periodic A (Pi.single i 1)) :
    ∀ (k : Wave (Fin 4)) (x : SeamPlane),A (x+fun i=>(k i:ℝ))=A x := by
  intro k x
  have D : (fun i=>(k i:ℝ)) = (k 0) • (Pi.single (0:Fin 4) (1:ℝ)) +
      (k 1) • (Pi.single (1:Fin 4) (1:ℝ)) + (k 2) • (Pi.single (2:Fin 4) (1:ℝ)) +
      (k 3) • (Pi.single (3:Fin 4) (1:ℝ)) := by
    funext i
    fin_cases i <;> simp [zsmul_eq_mul]
  rw [D]
  exact ((((P 0).zsmul (k 0)).add_period ((P 1).zsmul (k 1))).add_period
    ((P 2).zsmul (k 2)) |>.add_period ((P 3).zsmul (k 3))) x

theorem original_compact_lie_parameter_torus_readback (R : SeamPlane→SeamMat)
    (S : ContDiff ℝ ∞ R)
    (TN : ∀ i : Fin 4,i≠3 → Periodic R (Pi.single i 1))
    (TW : ∀ x,R (x+Pi.single (3:Fin 4) 1)=physicalSeamWs*R x*physicalSeamWs) :
    ∃ u : Fin 3→Fin 3→C(Torus (Fin 4),ℂ),
      (∀ i j,ContDiff ℝ ∞ (torusLift (u i j))) ∧
      (∀ x i j,torusLift (u i j) x =
        nativeSeamUntwist originalNormalizedAngularCoordinate R x i j) ∧
      nativeSeamTwist originalNormalizedAngularCoordinate
        (fun x i j=>torusLift (u i j) x)=R := by
  let θ := originalNormalizedAngularCoordinate
  let A := nativeSeamUntwist θ R
  have H : ContDiff ℝ ∞ A := original_seam_untwist_smooth θ R S
  have P (i : Fin 4) : Periodic A (Pi.single i 1) := by
    by_cases B : i=3
    · subst i
      exact original_seam_untwist_periodic θ _ original_normalized_angular_translation R TW
    · intro x
      change physicalAngularPath (θ (x+Pi.single i 1))*R (x+Pi.single i 1)*
        physicalAngularPath (-θ (x+Pi.single i 1))=A x
      rw [θ.map_add,axial_nonangular_axis i B,add_zero,TN i B x]
      rfl
  have L := seam_axes_to_integer_periods A P
  let F (i j : Fin 3) : SeamPlane→ℂ := fun x=>A x i j
  have FD (i j : Fin 3) : ContDiff ℝ ∞ (F i j) :=
    ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp H)
  have FP (i j : Fin 3) : TorusPeriodic (F i j) := by
    intro k x
    exact congrArg (fun w : SeamMat=>w i j) (L k x)
  let u (i j : Fin 3) := torusDescend (F i j) (FP i j) (FD i j).continuous
  have L' (i j : Fin 3) : torusLift (u i j)=F i j :=
    actual_torus_descend_lift _ _ _
  refine ⟨u,fun i j=>by rw [L' i j]; exact FD i j,fun x i j=>congrFun (L' i j) x,?_⟩
  rw [show (fun x i j=>torusLift (u i j) x)=A by
    funext x i j; exact congrFun (L' i j) x]
  exact original_seam_twist_untwist θ R

#print axioms original_angular_path_actual_endpoint
#print axioms original_seam_untwist_smooth
#print axioms original_seam_twist_smooth
#print axioms original_seam_twist_untwist
#print axioms original_seam_untwist_twist
#print axioms original_seam_untwist_periodic
#print axioms original_seam_twist_restores_physical_return
#print axioms original_angular_physical_compact_field_seam
#print axioms original_compact_lie_parameter_torus_readback
end SAQG.Sections.Gravity.MaterialNash
