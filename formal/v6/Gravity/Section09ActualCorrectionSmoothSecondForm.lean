import Gravity.MaterialActualTameSmoothCoefficients
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Smooth Maurer–Cartan and symmetry of the second form of the same
moving immersion. The native compact inverse is the true physical
inverse field; it is not an independent cofactor or curvature row. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem actualSmoothStraightDeriv (q u : H) : HasDerivAt (straight q u) u 0 := by
  change HasDerivAt (fun t : ℝ=>q+t • u) u 0
  simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const u).const_add q)

private theorem actualSmoothDirectionalFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : H→E} {q : H}
    (hA : ContDiffAt ℝ ∞ A q) (u v : H) :
    fderiv ℝ (fun x=>fderiv ℝ A x v) q u=fderiv ℝ (fderiv ℝ A) q u v := by
  let L := ContinuousLinearMap.applyₗ E (RingHom.id ℝ) v
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ A) q := hA.fderiv_right (by simp)
  have D := (L.hasFDerivAt.comp q (hD.differentiableAt (by simp)).hasFDerivAt).fderiv
  exact congrArg (fun f : H→L[ℝ]E=>f u) D

theorem original_smooth_correction_left_log_rate_derivative
    {U Ui : H→M3} {q : H} (hU : ContDiffAt ℝ ∞ U q) (hI : ContDiffAt ℝ ∞ Ui q)
    (inv : ∀ᶠ x in 𝓝 q,Ui x*U x=1) (u v : H) :
    fderiv ℝ (lieRate U Ui v) q u =
      Ui q*(fderiv ℝ (fderiv ℝ U) q u v) - lieRate U Ui u q*lieRate U Ui v q := by
  let s := straight q u
  have L : HasDerivAt s u 0 := actualSmoothStraightDeriv q u
  have h0 : s 0=q := by simp [s,straight]
  have E : Tendsto s (𝓝 0) (𝓝 q) := by
    rw [← h0]
    exact L.continuousAt.tendsto
  have hr : U (s 0)*Ui (s 0)=1 := by rw [h0]; exact mul_eq_one_comm.mp inv.self_of_nhds
  have hU' := (hU.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 L h0.symm
  have hI' := (hI.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 L h0.symm
  let A := fun x=>fderiv ℝ U x v
  have aS : ContDiffAt ℝ ∞ A q := (hU.fderiv_right (by simp)).clm_apply contDiffAt_const
  have aD := (aS.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 L h0.symm
  have D₁ := actual_left_log_rate hU' hI' aD (E.eventually inv) hr
  have hR : ContDiffAt ℝ ∞ (lieRate U Ui v) q := hI.mul aS
  have D₂ := (hR.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 L h0.symm
  have D := D₂.unique D₁
  simp only [Function.comp_apply,h0] at D
  change fderiv ℝ (lieRate U Ui v) q u =
    Ui q * fderiv ℝ (fun x=>fderiv ℝ U x v) q u -
      (Ui q*fderiv ℝ U q u)*(Ui q*fderiv ℝ U q v) at D
  exact D.trans (congrArg (fun b : M3=>Ui q*b -
    (Ui q*fderiv ℝ U q u)*(Ui q*fderiv ℝ U q v)) (actualSmoothDirectionalFDeriv hU u v))

theorem original_smooth_correction_second_form_symmetric
    {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (hF : MaterialSmoothFieldAt F U Ui q)
    (inv : ∀ᶠ x in 𝓝 q,Ui x*U x=1) (u v : H) :
    secondForm F U Ui u v q=secondForm F U Ui v u q := by
  apply Prod.ext
  · funext i
    change fderiv ℝ (fun x=>fderiv ℝ (fun y=>F y i) x v) q u =
      fderiv ℝ (fun x=>fderiv ℝ (fun y=>F y i) x u) q v
    rw [actualSmoothDirectionalFDeriv (hF.lab i) u v,actualSmoothDirectionalFDeriv (hF.lab i) v u]
    have OK : minSmoothness ℝ 2 ≤ (∞:ℕ∞ω) := by
      have R : IsRCLikeNormedField ℝ := inferInstance
      simp [minSmoothness,R]
    exact ((hF.lab i).isSymmSndFDerivAt OK).eq u v
  · let A := lieRate U Ui u q
    let B := lieRate U Ui v q
    change compactCovRate A B (fderiv ℝ (lieRate U Ui v) q u)=
      compactCovRate B A (fderiv ℝ (lieRate U Ui u) q v)
    have OK : minSmoothness ℝ 2 ≤ (∞:ℕ∞ω) := by
      have R : IsRCLikeNormedField ℝ := inferInstance
      simp [minSmoothness,R]
    have S : fderiv ℝ (fderiv ℝ U) q u v=fderiv ℝ (fderiv ℝ U) q v u :=
      (hF.compact.isSymmSndFDerivAt OK).eq u v
    rw [original_smooth_correction_left_log_rate_derivative hF.compact hF.inverse inv u v,
      original_smooth_correction_left_log_rate_derivative hF.compact hF.inverse inv v u,S]
    unfold compactCovRate bracket
    rw [smul_sub,smul_sub]
    module

theorem original_actual_moving_correction_second_form_symmetric
    (p : ChartParameters) (X : H→MovingInput) {q : H} (hX : ContDiffAt ℝ ∞ X q)
    (hG : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X q))
    (u v : H) :
    secondForm (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) u v q =
      secondForm (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) v u q :=
  original_smooth_correction_second_form_symmetric
    ⟨fun i=>(hG.lab i).comp q hX,hG.compact.comp q hX,hG.inverse.comp q hX⟩
    (Filter.Eventually.of_forall fun x=>moving_actual_inverse p (X x)) u v

#print axioms original_smooth_correction_left_log_rate_derivative
#print axioms original_smooth_correction_second_form_symmetric
#print axioms original_actual_moving_correction_second_form_symmetric
end SAQG.Sections.Gravity.MaterialGramConnection
