import Foundation.WessZuminoCompactChartMass
import Foundation.WessZuminoDivergencePrimitiveForm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Compact exactness of a true zero-mass smooth top density in the
punctured three-coordinate chart. The coordinate top density is the
actual exterior derivative of an actual compact 2-form. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory Function
open scoped Interval Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

noncomputable def wzPackSpace3 : Space3 ≃L[ℝ] WZCube3 :=
  (show Space3 ≃ₗ[ℝ] WZCube3 from {
    toFun := fun x => ((x 0,x 1), x 2)
    invFun := fun z => ![z.1.1,z.1.2,z.2]
    left_inv := fun x => by funext i; fin_cases i <;> rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

theorem wzNormedLineBump (a b : ℝ) (hab : a < b) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ (∀ t ∉ Ioo a b,g t = 0) ∧ (∫ t in a..b,g t) = 1 := by
  let s := (a+b)/2
  let r := (b-a)/2
  let β : ContDiffBump s := ⟨r/2,r,by dsimp [r]; positivity,by dsimp [r]; linarith⟩
  have hb : Metric.ball s r = Ioo a b := by
    ext x
    rw [Metric.mem_ball, Real.dist_eq,abs_lt]
    change (-( (b-a)/2) < x-(a+b)/2 ∧ x-(a+b)/2 < (b-a)/2) ↔ a < x ∧ x < b
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have hs : Function.support (β.normed (volume : Measure ℝ)) = Ioo a b := by
    rw [β.support_normed_eq]
    exact hb
  have hz (t : ℝ) (ht : t ∉ Ioo a b) : β.normed volume t = 0 := by
    by_contra h
    apply ht
    rw [← hs]
    exact h
  refine ⟨β.normed volume,β.contDiff_normed,hz,?_⟩
  rw [intervalIntegral.integral_of_le hab.le,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => hz t (fun h => ht (Ioo_subset_Ioc_self h)))]
  exact β.integral_normed

theorem wzCompactChart_zeroMass_exact (f : Space3 → ℝ) (hf : ContDiff ℝ 1 f)
    (a b : ℝ) (hab : a < b)
    (hzero : ∀ p : Space3, (¬ ∀ i, p i ∈ Ioo a b) → f p = 0)
    (hMass : (∫ p,f p) = 0) :
    ∃ α : WZTwoForm, ContDiff ℝ 1 α ∧ HasCompactSupport α ∧
      ∀ x : Space3, extDeriv α x spaceBasis = f x := by
  obtain ⟨φ,hφ,hφzero,hφint⟩ := wzNormedLineBump a b hab
  let G : WZCube3 → ℝ := f ∘ wzPackSpace3.symm
  have hG : ContDiff ℝ 1 G := hf.comp wzPackSpace3.symm.contDiff
  have hG0 (q : WZCube3) (hq : q ∉ (Ioo a b ×ˢ Ioo a b) ×ˢ Ioo a b) : G q = 0 := by
    apply hzero
    intro h
    exact hq ⟨⟨h 0,h 1⟩,h 2⟩
  have hGM : (∫ x in a..b, ∫ y in a..b, ∫ z in a..b,G ((x,y),z)) = 0 :=
    (wzSpace3_mass_iterated f hf.continuous a b hab.le hzero).symm.trans hMass
  obtain ⟨VX,VY,VZ,hVX,hVY,hVZ,hV⟩ :=
    wzCompactCubeDensity_divergence G φ hG hφ a b hab.le hG0 hφzero hφint hGM
  let V : Fin 3 → Space3 → ℝ := ![VX ∘ wzPackSpace3,VY ∘ wzPackSpace3,VZ ∘ wzPackSpace3]
  have hVd (j : Fin 3) : ContDiff ℝ 1 (V j) := by
    fin_cases j
    · exact hVX.1.comp wzPackSpace3.contDiff
    · exact hVY.1.comp wzPackSpace3.contDiff
    · exact hVZ.1.comp wzPackSpace3.contDiff
  have hVc (j : Fin 3) : HasCompactSupport (V j) := by
    fin_cases j
    · exact hVX.2.comp_homeomorph wzPackSpace3.toHomeomorph
    · exact hVY.2.comp_homeomorph wzPackSpace3.toHomeomorph
    · exact hVZ.2.comp_homeomorph wzPackSpace3.toHomeomorph
  let A : WZTwoForm := wzDivergenceTwoForm V
  have hAc : HasCompactSupport A := by
    have hK : IsCompact (⋃ j : Fin 3, tsupport (V j)) := isCompact_iUnion hVc
    apply HasCompactSupport.intro hK
    intro x hx
    have hz (j : Fin 3) : V j x = 0 := by
      by_contra hn
      exact hx (mem_iUnion_of_mem j (subset_tsupport _ hn))
    simp [A,wzDivergenceTwoForm,hz]
  refine ⟨A,wzDivergenceTwoForm_contDiff V hVd,hAc,?_⟩
  intro x
  rw [wzDivergenceTwoForm_extDeriv V hVd,Fin.sum_univ_three]
  have hPartial (i : Fin 3) :
      fderiv ℝ (V i) x (spaceBasis i) =
        deriv (fun t => V i (x+(t-x i) • spaceBasis i)) (x i) := by
    have hd : HasDerivAt (fun t : ℝ => x+(t-x i) • spaceBasis i) (spaceBasis i) (x i) := by
      simpa only [one_smul,id_eq] using
        ((((hasDerivAt_id (x i)).sub_const (x i)).smul_const (spaceBasis i)).const_add x)
    have hX : x+(x i-x i) • spaceBasis i = x := by simp
    have hVF := ((hVd i).differentiable (by decide) (x+(x i-x i) • spaceBasis i)).hasFDerivAt
    have hD := (hVF.comp_hasDerivAt (x i) hd).deriv
    rw [hX] at hD
    exact hD.symm
  rw [hPartial 0,hPartial 1,hPartial 2]
  have hx0 : (fun t => V 0 (x+(t-x 0) • spaceBasis 0)) = fun t => VX ((t,x 1),x 2) := by
    funext t
    change VX (((x 0+(t-x 0)*1),x 1+(t-x 0)*0),x 2+(t-x 0)*0) = _
    congr 1 <;> congr 1 <;> ring
  have hx1 : (fun t => V 1 (x+(t-x 1) • spaceBasis 1)) = fun t => VY ((x 0,t),x 2) := by
    funext t
    change VY (((x 0+(t-x 1)*0),x 1+(t-x 1)*1),x 2+(t-x 1)*0) = _
    congr 1 <;> congr 1 <;> ring
  have hx2 : (fun t => V 2 (x+(t-x 2) • spaceBasis 2)) = fun t => VZ ((x 0,x 1),t) := by
    funext t
    change VZ (((x 0+(t-x 2)*0),x 1+(t-x 2)*0),x 2+(t-x 2)*1) = _
    congr 1 <;> congr 1 <;> ring
  rw [hx0,hx1,hx2,hV]
  change f (wzPackSpace3.symm (wzPackSpace3 x)) = f x
  exact congrArg f (wzPackSpace3.symm_apply_apply x)

end SAQG.Foundation.WessZumino
