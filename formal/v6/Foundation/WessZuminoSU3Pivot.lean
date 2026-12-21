import Foundation.WessZuminoSU3LastColumn
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! An explicit positive-pivot section of the genuine last-column
map. The second column is the conjugate cross-product with the
chosen order, which fixes the determinant to +1 rather than
choosing a phase afterward. The formula is smooth on the ambient
open positive-pivot patch. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ComplexConjugate
namespace SAQG.Foundation.WessZumino

noncomputable def su3PivotSquare (v : SU3Column) : ℝ :=
  Complex.normSq (v 0)+Complex.normSq (v 2)

noncomputable def su3PivotOpen : Set SU3Column := {v | 0 < su3PivotSquare v}

noncomputable def su3Pivot (v : SU3Column) : ℝ := Real.sqrt (su3PivotSquare v)

noncomputable def su3PivotRaw (v : SU3Column) (d : ℝ) : Mat3 :=
  !![conj (v 2),-v 0*conj (v 1),(d:ℂ)*v 0;
    0,(d:ℂ)^2,(d:ℂ)*v 1;
    -conj (v 0),-v 2*conj (v 1),(d:ℂ)*v 2]

noncomputable def su3PivotSection (v : SU3Column) : Mat3 :=
  ((su3Pivot v:ℝ):ℂ)⁻¹ • su3PivotRaw v (su3Pivot v)

theorem su3Pivot_pos (v : SU3Column) (hv : v ∈ su3PivotOpen) : 0 < su3Pivot v :=
  Real.sqrt_pos.2 hv

theorem su3Pivot_sq (v : SU3Column) (hv : v ∈ su3PivotOpen) :
    su3Pivot v^2 = ‖v 0‖^2+‖v 2‖^2 := by
  rw [su3Pivot,Real.sq_sqrt (show 0 ≤ su3PivotSquare v from hv.le)]
  simp [su3PivotSquare,Complex.normSq_eq_norm_sq]

theorem su3PivotRaw_algebra (v : SU3Column) (d : ℝ)
    (hd : d^2 = ‖v 0‖^2+‖v 2‖^2) (hu : IsSU3UnitColumn v) :
    v 0*conj (v 0)+v 2*conj (v 2) = (d:ℂ)^2 ∧
      v 0*conj (v 0)+v 1*conj (v 1)+v 2*conj (v 2) = 1 := by
  constructor
  · simp only [Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_add]
    exact_mod_cast hd.symm
  · simp only [Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_add]
    exact_mod_cast hu

theorem su3PivotRaw_gram (v : SU3Column) (d : ℝ)
    (hd : d^2 = ‖v 0‖^2+‖v 2‖^2) (hu : IsSU3UnitColumn v) :
    star (su3PivotRaw v d) * su3PivotRaw v d = ((d:ℂ)^2) • (1 : Mat3) := by
  obtain ⟨hP,hU⟩ := su3PivotRaw_algebra v d hd hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [su3PivotRaw,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct,Matrix.one_apply,smul_eq_mul]
  all_goals
    first
    | (ring_nf; done)
    | (linear_combination hP; done)
    | (linear_combination (d:ℂ)^2*hU+(v 1*conj (v 1)-(d:ℂ)^2)*hP; done)
    | (linear_combination (d:ℂ)^2*hU; done)
    | (linear_combination -(d:ℂ)*v 1*hP; done)
    | (linear_combination -(d:ℂ)*conj (v 1)*hP; done)

theorem su3PivotRaw_det (v : SU3Column) (d : ℝ)
    (hd : d^2 = ‖v 0‖^2+‖v 2‖^2) (hu : IsSU3UnitColumn v) :
    (su3PivotRaw v d).det = (d:ℂ)^3 := by
  obtain ⟨hP,hU⟩ := su3PivotRaw_algebra v d hd hu
  norm_num [su3PivotRaw,Matrix.det_fin_three]
  linear_combination (d:ℂ)*(v 1*conj (v 1))*hP+(d:ℂ)^3*hU

theorem su3PivotSection_specialUnitary (v : SU3Column) (hv : v ∈ su3PivotOpen)
    (hu : IsSU3UnitColumn v) :
    su3PivotSection v ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  let d := su3Pivot v
  have hdz : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (su3Pivot_pos v hv).ne'
  have hd := su3Pivot_sq v hv
  have hInvStar : star ((d:ℂ)⁻¹) = (d:ℂ)⁻¹ := by simp
  have hCancel (n : ℕ) : ((d:ℂ)⁻¹)^n*(d:ℂ)^n = 1 := by
    rw [← mul_pow,inv_mul_cancel₀ hdz,one_pow]
  change ((d:ℂ)⁻¹ • su3PivotRaw v d) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    have he : ((d:ℂ)⁻¹*(d:ℂ)⁻¹)*((d:ℂ)^2) = 1 := by
      simpa only [pow_two] using hCancel 2
    rw [star_smul,hInvStar,smul_mul_assoc,mul_smul_comm,su3PivotRaw_gram v d hd hu,
      smul_smul,smul_smul,he,one_smul]
  · rw [Matrix.det_smul,su3PivotRaw_det v d hd hu,Fintype.card_fin,hCancel]

theorem su3PivotSection_lastColumn (v : SU3Column) (hv : v ∈ su3PivotOpen) :
    su3LastColumn (su3PivotSection v) = v := by
  let d := su3Pivot v
  have hdz : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (su3Pivot_pos v hv).ne'
  funext i
  have hi : (su3PivotRaw v d) i 2 = (d:ℂ)*v i := by fin_cases i <;> rfl
  change (d:ℂ)⁻¹ * (su3PivotRaw v d) i 2 = _
  rw [hi,← mul_assoc,inv_mul_cancel₀ hdz,one_mul]

theorem su3PivotSquare_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n su3PivotSquare := by
  have h (i : Fin 3) : ContDiff ℝ n (fun v : SU3Column => Complex.normSq (v i)) := by
    have hI : ContDiff ℝ n (fun v : SU3Column => v i) :=
      (ContinuousLinearMap.proj i : SU3Column →L[ℝ] ℂ).contDiff
    have hR := Complex.reCLM.contDiff.comp hI
    have hJ := Complex.imCLM.contDiff.comp hI
    simp only [Complex.normSq_apply]
    exact (hR.mul hR).add (hJ.mul hJ)
  exact (h 0).add (h 2)

theorem su3PivotOpen_isOpen : IsOpen su3PivotOpen :=
  isOpen_lt continuous_const (su3PivotSquare_contDiff 1).continuous

theorem su3PivotOpen_north : su3North ∈ su3PivotOpen := by
  norm_num [su3PivotOpen,su3PivotSquare,su3North]

noncomputable def su3AssembleCLM : (Fin 3 → Fin 3 → ℂ) →L[ℝ] Mat3 :=
  (show (Fin 3 → Fin 3 → ℂ) →ₗ[ℝ] Mat3 from
    { toFun := Matrix.of
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }).toContinuousLinearMap

theorem su3PivotSection_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n su3PivotSection su3PivotOpen := by
  have hp : ContDiffOn ℝ n su3Pivot su3PivotOpen :=
    (su3PivotSquare_contDiff n).contDiffOn.sqrt (fun v hv => hv.ne')
  have hd : ContDiffOn ℝ n (fun v : SU3Column => (su3Pivot v:ℂ)) su3PivotOpen :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hp
  have hInv := hd.inv (fun v hv => Complex.ofReal_ne_zero.mpr (su3Pivot_pos v hv).ne')
  have hv (i : Fin 3) : ContDiffOn ℝ n (fun v : SU3Column => v i) su3PivotOpen :=
    (ContinuousLinearMap.proj i : SU3Column →L[ℝ] ℂ).contDiff.contDiffOn
  have hc (i : Fin 3) : ContDiffOn ℝ n (fun v : SU3Column => conj (v i)) su3PivotOpen :=
    Complex.conjCLE.contDiff.comp_contDiffOn (hv i)
  have hrPi : ContDiffOn ℝ n
      (fun v => (fun i j => su3PivotRaw v (su3Pivot v) i j : Fin 3 → Fin 3 → ℂ)) su3PivotOpen := by
    apply contDiffOn_pi.2
    intro i
    apply contDiffOn_pi.2
    intro j
    fin_cases i <;> fin_cases j
    · exact hc 2
    · exact (hv 0).neg.mul (hc 1)
    · exact hd.mul (hv 0)
    · exact contDiffOn_const
    · exact hd.pow 2
    · exact hd.mul (hv 1)
    · exact (hc 0).neg
    · exact (hv 2).neg.mul (hc 1)
    · exact hd.mul (hv 2)
  have hr : ContDiffOn ℝ n (fun v => su3PivotRaw v (su3Pivot v)) su3PivotOpen :=
    su3AssembleCLM.contDiff.comp_contDiffOn hrPi
  exact hInv.smul hr

end SAQG.Foundation.WessZumino
