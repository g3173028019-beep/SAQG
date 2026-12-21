import Gravity.MaterialNashRealNewtonChart
import Gravity.MaterialNashJetSuperposition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Final coordinate readback for the actual small axial branch. The
inverse is not a postulated field: technical complexity from
differentiating inversion is avoided until after the Newton solve. -/
noncomputable section
open Function Filter Set UnitAddTorus
open scoped Topology ContDiff NNReal
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1450000

local notation "ι" => Fin 4
local notation "P" => Plane ι
local notation "LinearId" => ContinuousLinearMap.id ℝ P

def nativeAxialDeck (k : Wave ι) : P := fun j=>(k j:ℝ)

def originalAxialDirections (u : P→P) : Prop :=
  ∀ x j, j≠0 → j≠2 → u x j=0

theorem original_small_axial_homeomorph_smooth_inverse
    (u : P→P) (U : ContDiff ℝ ∞ u) (c : ℝ≥0) (c₁ : c<1)
    (D : ∀ x,‖fderiv ℝ u x‖₊≤c) :
    ∃ φ : P≃ₜP, (∀ x,φ x=x+u x) ∧ ContDiff ℝ ∞ φ.symm := by
  let F : P→P := fun x=>x+u x
  let J := ContinuousLinearEquiv.refl ℝ P
  have Hf : ContDiff ℝ ∞ F := contDiff_id.add U
  have Lu : LipschitzWith c u :=
    lipschitzWith_of_nnNorm_fderiv_le (U.differentiable (by simp)) D
  have A : ApproximatesLinearOn F (J : P→L[ℝ]P) univ c := by
    intro x _ y _
    change ‖(x+u x)-(y+u y)-(x-y)‖≤(c:ℝ)*‖x-y‖
    rw [show (x+u x)-(y+u y)-(x-y)=u x-u y by abel,←dist_eq_norm,←dist_eq_norm]
    exact Lu.dist_le_mul x y
  let φ := A.toHomeomorph (f':=J) F (Or.inr (by simpa [J] using c₁))
  have φE (x : P) : φ x=F x := rfl
  refine ⟨φ,φE,contDiff_iff_contDiffAt.mpr ?_⟩
  intro y
  let a := φ.symm y
  have E : F a=y := φ.apply_symm_apply y
  have a₁ : ‖fderiv ℝ u a‖ <1 := by exact_mod_cast (D a).trans_lt c₁
  obtain ⟨w,hw⟩ : IsUnit (LinearId+fderiv ℝ u a) := by
    have V : ‖-(fderiv ℝ u a)‖ <1 := by simpa only [norm_neg] using a₁
    simpa only [sub_neg_eq_add,ContinuousLinearMap.one_def] using isUnit_one_sub_of_norm_lt_one V
  let W := ContinuousLinearEquiv.ofUnit w
  have dF : HasFDerivAt F (W : P→L[ℝ]P) a := by
    change HasFDerivAt F (w : P→L[ℝ]P) a
    rw [hw]
    exact (hasFDerivAt_id a).add ((U.differentiable (by simp) a).hasFDerivAt)
  let h := Hf.contDiffAt (x:=a)
  have n₀ : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := h.toOpenPartialHomeomorph F dF n₀
  have eR : y∈e.target := by
    rw [←E]
    exact h.image_mem_toOpenPartialHomeomorph_target dF n₀
  have L : ContDiffAt ℝ ∞ (h.localInverse dF n₀) y := by
    rw [←E]
    exact h.to_localInverse dF n₀
  apply L.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds eR] with z hz
  apply φ.injective
  change φ (φ.symm z)=φ (e.symm z)
  rw [φ.apply_symm_apply,φE]
  exact (e.right_inv hz).symm

theorem original_small_axial_inverse_is_native
    (u : P→P) (U : ContDiff ℝ ∞ u) (c : ℝ≥0) (c₁ : c<1)
    (D : ∀ x,‖fderiv ℝ u x‖₊≤c) (Ax : originalAxialDirections u)
    (Per : ∀ k x,u (x+nativeAxialDeck k)=u x) :
    ∃ φ : P≃ₜP, (∀ x,φ x=x+u x) ∧ ContDiff ℝ ∞ φ.symm ∧
      (∀ k x,φ (x+nativeAxialDeck k)=φ x+nativeAxialDeck k) ∧
      (∀ k x,φ.symm (x+nativeAxialDeck k)=φ.symm x+nativeAxialDeck k) ∧
      originalAxialDirections (fun y=>φ.symm y-y) ∧
      ∀ y,φ.symm y-y= -u (φ.symm y) := by
  obtain ⟨φ,F,S⟩ := original_small_axial_homeomorph_smooth_inverse u U c c₁ D
  have Per' (k : Wave ι) (x : P) : φ (x+nativeAxialDeck k)=φ x+nativeAxialDeck k := by
    simp only [F,Per]
    abel
  have Inverse (y : P) : φ.symm y-y= -u (φ.symm y) := by
    have E := φ.apply_symm_apply y
    rw [F] at E
    calc
      _ = φ.symm y-(φ.symm y+u (φ.symm y)) := congrArg (fun z=>φ.symm y-z) E.symm
      _ = _ := by abel
  refine ⟨φ,F,S,Per',?_,?_,Inverse⟩
  · intro k y
    apply φ.injective
    rw [Per',φ.apply_symm_apply,φ.apply_symm_apply]
  · intro y j J₀ J₂
    change (φ.symm y-y) j=0
    rw [Inverse]
    change -(u (φ.symm y) j)=0
    rw [Ax _ _ J₀ J₂,neg_zero]

theorem original_low_fourier_axial_diffeomorphism
    (v : RealRapidChannels ι ι)
    (B : (2*Real.pi)*rrGrade 0 1 v <1)
    (Ax : originalAxialDirections (realJetReadout v.1)) :
    let u := realJetReadout v.1
    ∃ φ : P≃ₜP, (∀ x,φ x=x+u x) ∧ ContDiff ℝ ∞ φ.symm ∧
      (∀ k x,φ (x+nativeAxialDeck k)=φ x+nativeAxialDeck k) ∧
      (∀ k x,φ.symm (x+nativeAxialDeck k)=φ.symm x+nativeAxialDeck k) ∧
      originalAxialDirections (fun y=>φ.symm y-y) ∧
      ∀ y,φ.symm y-y= -u (φ.symm y) := by
  intro u
  let c : ℝ≥0 := ⟨(2*Real.pi)*rrGrade 0 1 v,by positivity [Real.pi_pos,rr_grade_nonneg 0 1 v]⟩
  refine original_small_axial_inverse_is_native u
    (original_real_jet_readout_smooth v.1 v.2.1) c (by exact_mod_cast B) ?_ Ax ?_
  · intro x
    have H := original_real_jet_high_derivative v.1 v.2.1 1 x
    rw [norm_iteratedFDeriv_one,pow_one] at H
    exact_mod_cast H
  · intro k x
    funext j
    exact congrArg Complex.re (actual_lift_periodic (v.1 j) k x)

#print axioms original_small_axial_homeomorph_smooth_inverse
#print axioms original_small_axial_inverse_is_native
#print axioms original_low_fourier_axial_diffeomorphism
end SAQG.Sections.Gravity.MaterialNash
