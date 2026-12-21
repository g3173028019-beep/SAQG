import Foundation.WessZuminoSU3PoleSection
import Foundation.WessZuminoSU3Trivialization

/-! The two standard enlarged hemispheres of the genuine last-column
sphere have explicit smooth SU(3) sections, not just local pivot
charts. Their common equatorial band is the geometric cover for a
later singular Mayer–Vietoris argument. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ComplexConjugate
namespace SAQG.Foundation.WessZumino

theorem su3PoleOpen_open : IsOpen su3PoleOpen :=
  isOpen_ne_fun (ContinuousLinearMap.proj 2 : SU3Column →L[ℝ] ℂ).continuous continuous_const

theorem su3PoleRaw_contDiffOn (n : WithTop ℕ∞) : ContDiffOn ℝ n su3PoleRaw su3PoleOpen := by
  have hp (i : Fin 3) : ContDiff ℝ n (fun v : SU3Column => v i) :=
    (ContinuousLinearMap.proj i : SU3Column →L[ℝ] ℂ).contDiff
  have hu (i : Fin 3) : ContDiff ℝ n (fun v => su3PoleVector v i) :=
    contDiff_const.sub (hp i)
  have hd : ContDiff ℝ n su3PoleDenom :=
    contDiff_const.sub (Complex.conjCLE.contDiff.comp (hp 2))
  have hR : ContDiff ℝ n su3PoleRank := by
    change ContDiff ℝ n (fun v => su3AssembleCLM (fun i j => su3PoleRank v i j))
    apply su3AssembleCLM.contDiff.comp
    apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    change ContDiff ℝ n (fun v => su3PoleVector v i * conj (su3PoleVector v j))
    exact (hu i).mul (Complex.conjCLE.contDiff.comp (hu j))
  exact contDiffOn_const.sub
    ((hd.contDiffOn.inv (fun v hv => su3PoleDenom_ne v hv)).smul hR.contDiffOn)

theorem su3Det3_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n (fun M : Mat3 => M.det) := by
  have h (i j : Fin 3) : ContDiff ℝ n (fun M : Mat3 => M i j) := (su3EntryCLM i j).contDiff
  simp only [Matrix.det_fin_three]
  have h₀ := ((h 0 0).mul (h 1 1)).mul (h 2 2)
  have h₁ := ((h 0 0).mul (h 1 2)).mul (h 2 1)
  have h₂ := ((h 0 1).mul (h 1 0)).mul (h 2 2)
  have h₃ := ((h 0 1).mul (h 1 2)).mul (h 2 0)
  have h₄ := ((h 0 2).mul (h 1 0)).mul (h 2 1)
  have h₅ := ((h 0 2).mul (h 1 1)).mul (h 2 0)
  exact ((((h₀.sub h₁).sub h₂).add h₃).add h₄).sub h₅

theorem su3DetCorrection_contDiff (n : WithTop ℕ∞) :
    ContDiff ℝ n su3DetCorrection := by
  change ContDiff ℝ n (fun d => su3AssembleCLM (fun i j => su3DetCorrection d i j))
  apply su3AssembleCLM.contDiff.comp
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [su3DetCorrection,Matrix.diagonal_apply] <;>
    norm_num
  all_goals first | exact Complex.conjCLE.contDiff | exact contDiff_const

theorem su3PoleSection_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n su3PoleSection su3PoleOpen :=
  (su3PoleRaw_contDiffOn n).mul ((su3DetCorrection_contDiff n).comp_contDiffOn
    ((su3Det3_contDiff n).comp_contDiffOn (su3PoleRaw_contDiffOn n)))

def su3PoleFlip (v : SU3Column) : SU3Column := ![-v 0,v 1,-v 2]
noncomputable def su3PoleFlipM : Mat3 := Matrix.diagonal ![-1,1,-1]

theorem su3PoleFlip_unit (v : SU3Column) (hv : IsSU3UnitColumn v) :
    IsSU3UnitColumn (su3PoleFlip v) := by
  simpa [IsSU3UnitColumn,su3PoleFlip] using hv

theorem su3PoleFlip_involution (v : SU3Column) : su3PoleFlip (su3PoleFlip v) = v := by
  funext i
  fin_cases i <;> simp [su3PoleFlip]

theorem su3PoleFlipM_mulVec (v : SU3Column) : su3PoleFlipM.mulVec v = su3PoleFlip v := by
  funext i
  fin_cases i <;> simp [su3PoleFlipM, su3PoleFlip,Matrix.mulVec_diagonal]

theorem su3PoleFlipM_specialUnitary :
    su3PoleFlipM ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    unfold su3PoleFlipM
    rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply,Matrix.one_apply]
  · simp [su3PoleFlipM,Matrix.det_diagonal,Fin.prod_univ_three]

def su3HemisphereSouth : Set SU3Column := {v | (v 2).re < 1/2}
def su3HemisphereNorth : Set SU3Column := {v | -(1/2) < (v 2).re}

theorem su3HemisphereSouth_mem_Pole (v : SU3Column) (h : v ∈ su3HemisphereSouth) :
    v ∈ su3PoleOpen := by
  intro he
  have hr : (v 2).re = 1 := by simp [he]
  change (v 2).re < 1/2 at h
  linarith

theorem su3HemisphereNorth_flip_mem_Pole (v : SU3Column) (h : v ∈ su3HemisphereNorth) :
    su3PoleFlip v ∈ su3PoleOpen := by
  intro he
  have he' : -(v 2) = 1 := he
  have hr : -(v 2).re = 1 := by simpa using congrArg Complex.re he'
  change -(1/2) < (v 2).re at h
  linarith

noncomputable def su3NorthHemisphereSection (v : SU3Column) : Mat3 :=
  su3PoleFlipM * su3PoleSection (su3PoleFlip v)

theorem su3SouthHemisphereSection_spec (v : SU3Column) (hu : IsSU3UnitColumn v)
    (hv : v ∈ su3HemisphereSouth) :
    su3PoleSection v ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧
      su3LastColumn (su3PoleSection v) = v :=
  ⟨su3PoleSection_specialUnitary v hu (su3HemisphereSouth_mem_Pole v hv),
    su3PoleSection_lastColumn v (su3HemisphereSouth_mem_Pole v hv)⟩

theorem su3NorthHemisphereSection_spec (v : SU3Column) (hu : IsSU3UnitColumn v)
    (hv : v ∈ su3HemisphereNorth) :
    su3NorthHemisphereSection v ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧
      su3LastColumn (su3NorthHemisphereSection v) = v := by
  have hp := su3HemisphereNorth_flip_mem_Pole v hv
  constructor
  · exact mul_mem su3PoleFlipM_specialUnitary (su3PoleSection_specialUnitary _
      (su3PoleFlip_unit v hu) hp)
  · rw [su3NorthHemisphereSection,su3LastColumn_mul,su3PoleSection_lastColumn _ hp,
      su3PoleFlipM_mulVec,su3PoleFlip_involution]

theorem su3Hemisphere_cover :
    su3HemisphereSouth ∪ su3HemisphereNorth = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  change (v 2).re < 1/2 ∨ -(1/2) < (v 2).re
  by_cases h : (v 2).re < 1/2
  · exact Or.inl h
  · exact Or.inr (by linarith [not_lt.mp h])

theorem su3Hemisphere_open : IsOpen su3HemisphereSouth ∧ IsOpen su3HemisphereNorth := by
  have h := Complex.reCLM.continuous.comp
    (ContinuousLinearMap.proj 2 : SU3Column →L[ℝ] ℂ).continuous
  exact ⟨isOpen_lt h continuous_const,isOpen_lt continuous_const h⟩

theorem su3SouthHemisphereSection_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n su3PoleSection su3HemisphereSouth :=
  (su3PoleSection_contDiffOn n).mono (fun _ hv => su3HemisphereSouth_mem_Pole _ hv)

theorem su3NorthHemisphereSection_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n su3NorthHemisphereSection su3HemisphereNorth := by
  have hf : ContDiff ℝ n su3PoleFlip := by
    apply contDiff_pi.2
    intro i
    have h (j : Fin 3) : ContDiff ℝ n (fun v : SU3Column => v j) :=
      (ContinuousLinearMap.proj j : SU3Column →L[ℝ] ℂ).contDiff
    fin_cases i
    · exact (h 0).neg
    · exact h 1
    · exact (h 2).neg
  exact contDiffOn_const.mul ((su3PoleSection_contDiffOn n).comp hf.contDiffOn
    (fun v => su3HemisphereNorth_flip_mem_Pole v))

end SAQG.Foundation.WessZumino
