import Dynamics.DressedOctetOperator
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Analyticity of the original loaded positive roots and sign, including
zero load. No analytic diagonalization, radial absolute value, fitted
frequency column or eigenbranch differentiability is assumed. -/
noncomputable section
open Matrix Filter SAQG.Quantum
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Topology Kronecker
namespace SAQG.Full.Dynamics
set_option maxHeartbeats 1550000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem positive_matrix_square_root_along_analytic
    (A : E→Matrix ι ι ℝ) (z : E) (hA : AnalyticAt ℝ A z)
    (hp : (A z).PosDef) (hnear : ∀ᶠ t in 𝓝 z, 0≤A t) :
    AnalyticAt ℝ (fun t => CFC.sqrt (A t)) z := by
  let B := CFC.sqrt (A z)
  let V := matrixSquareEquiv B (matrixRoot_square_pos (A z) hp)
  let f := fun X : Matrix ι ι ℝ => X*X
  have hB : f B=A z := by
    rw [show f B=B^2 by simp [f,pow_two]]
    exact CFC.sq_sqrt _ hp.posSemidef.nonneg
  have hf : AnalyticAt ℝ f B := analyticAt_id.mul analyticAt_id
  have hs : HasStrictFDerivAt f (V : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ) B :=
    matrixSquare_hasStrictFDerivAt B (matrixRoot_square_pos (A z) hp)
  let P := hs.toOpenPartialHomeomorph f
  obtain ⟨s,H⟩ := hf
  have hH : HasFPowerSeriesAt P s B := H
  have h₁ : s 1 = (continuousMultilinearCurryFin1 ℝ (Matrix ι ι ℝ) (Matrix ι ι ℝ)).symm V := by
    apply (continuousMultilinearCurryFin1 ℝ (Matrix ι ι ℝ) (Matrix ι ι ℝ)).injective
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      hH.hasFDerivAt.unique hs.hasFDerivAt
  have hpa : AnalyticAt ℝ P.symm (A z) := by
    rw [←hB]
    exact (P.hasFPowerSeriesAt_symm hs.mem_toOpenPartialHomeomorph_source hH h₁).analyticAt
  have hc : Tendsto (fun t => CFC.sqrt (A t)) (𝓝 z) (𝓝 B) := by
    exact ((CFC.continuousOn_sqrt.continuousWithinAt hp.posSemidef.nonneg).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hA.continuousAt,hnear⟩)
  have he : (fun t => P.symm (A t)) =ᶠ[𝓝 z] (fun t => CFC.sqrt (A t)) := by
    filter_upwards [hc.eventually (P.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source),
      hnear] with t ht hpos
    calc
      P.symm (A t)=P.symm (f (CFC.sqrt (A t))) := by
        rw [show f (CFC.sqrt (A t))=(CFC.sqrt (A t))^2 by simp [f,pow_two],CFC.sq_sqrt _ hpos]
      _ = CFC.sqrt (A t) := P.left_inv ht
  exact (hpa.comp hA).congr he

private theorem analytic_dressed_matrix_inv (A : E→Matrix ι ι ℝ) (z : E)
    (ha : AnalyticAt ℝ A z) (hi : IsUnit (A z)) :
    AnalyticAt ℝ (fun t => (A t)⁻¹) z := by
  have hI : AnalyticAt ℝ (Ring.inverse : Matrix ι ι ℝ→Matrix ι ι ℝ) (A z) := by
    simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜:=ℝ) hi.unit)
  simpa only [Function.comp_def,Matrix.nonsing_inv_eq_ringInverse] using hI.comp ha

private theorem signed_copy_axes_affine (x a b : ℝ) :
    Gr x a b=x • Gr (1:ℝ) 0 0+a • Gr (0:ℝ) 1 0+b • Gr (0:ℝ) 0 1 := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;> simp [Gr,qblock] <;> ring

private theorem actual_octet_body_analytic (S : SpectralPort ι) (x a b : E→ℝ) (z : E)
    (hx : AnalyticAt ℝ x z) (ha : AnalyticAt ℝ a z) (hb : AnalyticAt ℝ b z) :
    AnalyticAt ℝ (fun t => tensorMass (diagonal S.mass) S.column (x t) (a t) (b t)) z := by
  let P := vecMulVec S.column S.column
  let W := (diagonal S.mass) ⊗ₖ (G0:Matrix Copy Copy ℝ)
  let L := P ⊗ₖ Gr (1:ℝ) 0 0
  let U := P ⊗ₖ Gr (0:ℝ) 1 0
  let V := P ⊗ₖ Gr (0:ℝ) 0 1
  have h : (fun t => tensorMass (diagonal S.mass) S.column (x t) (a t) (b t))=
      fun t => W+(x t • L+a t • U+b t • V) := by
    funext t
    unfold tensorMass W L U V P
    rw [signed_copy_axes_affine (x t) (a t) (b t)]
    simp only [Matrix.kronecker_add,Matrix.kronecker_smul]
  rw [h]
  exact analyticAt_const.add
    (((hx.smul analyticAt_const).add (ha.smul analyticAt_const)).add (hb.smul analyticAt_const))

private theorem positive_square_of_dressed_control {A : Matrix ι ι ℝ}
    (hA : A.PosDef) : (A^2).PosDef := by
  have ht : Aᴴ=A := hA.isHermitian.eq
  have hh := (Matrix.PosDef.one : (1:Matrix ι ι ℝ).PosDef).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit hA.isUnit)
  simpa only [ht,Matrix.one_mul,Matrix.mul_one,pow_two] using hh

theorem actual_octet_controls_analytic_in_signed_settings (S : SpectralPort ι)
    (x a b : E→ℝ) (z : E)
    (hx : AnalyticAt ℝ x z) (ha : AnalyticAt ℝ a z) (hb : AnalyticAt ℝ b z) :
    AnalyticAt ℝ (fun t => actualDressedOctetMagnitude S (x t) (a t) (b t)) z ∧
    AnalyticAt ℝ (fun t => actualDressedOctetSign S (x t) (a t) (b t)) z ∧
    AnalyticAt ℝ (fun t => actualDressedOctetGramRoot S (x t) (a t) (b t)) z := by
  let D := fun t => tensorMass (diagonal S.mass) S.column (x t) (a t) (b t)
  let B := fun t => actualDressedOctetMagnitude S (x t) (a t) (b t)
  let Q := fun t => actualDressedOctetSign S (x t) (a t) (b t)
  let R := fun t => actualDressedOctetGramRoot S (x t) (a t) (b t)
  have hD : AnalyticAt ℝ D z := actual_octet_body_analytic S x a b z hx ha hb
  have hCtl (t : E) := actual_dressed_octet_positive_controls S (x t) (a t) (b t)
  have hB₀ (t : E) : B t=CFC.sqrt ((D t)^2) :=
    actual_dressed_octet_magnitude_is_positive_root S (x t) (a t) (b t)
  have hDPos (t : E) : ((D t)^2).PosDef := by
    have h := hCtl t
    change (B t).PosDef ∧ B t*B t=D t*D t ∧ _ at h
    rw [pow_two,←h.2.1,←pow_two]
    exact positive_square_of_dressed_control h.1
  have hB : AnalyticAt ℝ B z := by
    have h := positive_matrix_square_root_along_analytic (fun t => (D t)^2) z (hD.pow 2)
      (hDPos z) (.of_forall fun t => (hDPos t).posSemidef.nonneg)
    exact h.congr (.of_forall fun t => (hB₀ t).symm)
  have hQ₀ (t : E) : Q t=D t*(B t)⁻¹ := by
    have h := hCtl t
    change (B t).PosDef ∧ B t*B t=D t*D t ∧ Q t*B t=D t ∧ _ at h
    rw [←h.2.2.1,Matrix.mul_assoc,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp h.1.isUnit),Matrix.mul_one]
  have hQ : AnalyticAt ℝ Q z :=
    (hD.mul (analytic_dressed_matrix_inv B z hB (hCtl z).1.isUnit)).congr
      (.of_forall fun t => (hQ₀ t).symm)
  let G := fun t => actualDressedOctetGram S (B t)
  have hG : AnalyticAt ℝ G z := by
    have hA (i : ι) : AnalyticAt ℝ (fun t => B t+S.mass i • (1:Matrix (ι×Copy) (ι×Copy) ℝ)) z :=
      hB.add analyticAt_const
    have hP (i : ι) : (B z+S.mass i • (1:Matrix (ι×Copy) (ι×Copy) ℝ)).PosDef :=
      (hCtl z).1.add_posSemidef (Matrix.PosSemidef.one.smul (S.positive i).le)
    have hS := Finset.analyticAt_fun_sum (Finset.univ : Finset ι) (fun i _ =>
      (analyticAt_const (v:=S.p i)).smul
        (analytic_dressed_matrix_inv _ z (hA i) (hP i).isUnit))
    exact (analyticAt_const (v:=(2:ℝ))).smul (hB.mul hS)
  have hRp (t : E) : (R t).PosDef := (hCtl t).2.2.2.1
  have hRG (t : E) : (R t)^2=G t := (pow_two _).trans (hCtl t).2.2.2.2
  have hGP (t : E) : (G t).PosDef := by rw [←hRG]; exact positive_square_of_dressed_control (hRp t)
  have hR : AnalyticAt ℝ R z := by
    have h := positive_matrix_square_root_along_analytic G z hG (hGP z)
      (.of_forall fun t => (hGP t).posSemidef.nonneg)
    apply h.congr (.of_forall ?_)
    intro t
    change CFC.sqrt (G t)=R t
    rw [←hRG t,CFC.sqrt_sq _ (hRp t).posSemidef.nonneg]
  exact ⟨hB,hQ,hR⟩

#print axioms actual_octet_controls_analytic_in_signed_settings
end SAQG.Full.Dynamics
