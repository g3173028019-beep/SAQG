import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Genuine oriented rectangular flux identity and finite closed sewing
for the two-dimensional screen. The faces are integrals of the actual
normal component, not arbitrary abstract linear tests. A geometric
screen must be represented by such oriented charts with matching
physical conormal fluxes before the finite theorem applies. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Set MeasureTheory Topology Filter
namespace SAQG.Full.Gravity.ProductScreen

structure FluxBox where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  hab : a≤b
  hcd : c≤d
  Fx : ℝ→ℝ→ℝ
  Fy : ℝ→ℝ→ℝ
  Dx : ℝ→ℝ→ℝ
  Dy : ℝ→ℝ→ℝ
  dx : ∀ x∈Icc a b, ∀ y∈Icc c d, HasDerivAt (fun t=>Fx t y) (Dx x y) x
  dy : ∀ x∈Icc a b, ∀ y∈Icc c d, HasDerivAt (Fy x) (Dy x y) y
  cDx : Continuous (fun xy : ℝ×ℝ=>Dx xy.1 xy.2)
  cDy : Continuous (fun xy : ℝ×ℝ=>Dy xy.1 xy.2)
  cFx : Continuous (fun xy : ℝ×ℝ=>Fx xy.1 xy.2)
  cFy : Continuous (fun xy : ℝ×ℝ=>Fy xy.1 xy.2)

def FluxBox.integralDiv (B : FluxBox) : ℝ :=
  ∫ x in B.a..B.b, ∫ y in B.c..B.d,B.Dx x y+B.Dy x y

def FluxBox.face (B : FluxBox) (f : Fin 4) : ℝ :=
  if f=0 then ∫ y in B.c..B.d, B.Fx B.b y
  else if f=1 then -(∫ y in B.c..B.d, B.Fx B.a y)
  else if f=2 then ∫ x in B.a..B.b, B.Fy x B.d
  else -(∫ x in B.a..B.b, B.Fy x B.c)

theorem actual_rectangular_flux (B : FluxBox) :
    B.integralDiv=∑ f,B.face f := by
  have cDxX (y : ℝ) : Continuous (fun x=>B.Dx x y) :=
    B.cDx.comp (continuous_id.prodMk continuous_const)
  have cDxY (x : ℝ) : Continuous (fun y=>B.Dx x y) :=
    B.cDx.comp (continuous_const.prodMk continuous_id)
  have cDyY (x : ℝ) : Continuous (fun y=>B.Dy x y) :=
    B.cDy.comp (continuous_const.prodMk continuous_id)
  have cFx (x : ℝ) : Continuous (B.Fx x) :=
    B.cFx.comp (continuous_const.prodMk continuous_id)
  have cFy (y : ℝ) : Continuous (fun x=>B.Fy x y) :=
    B.cFy.comp (continuous_id.prodMk continuous_const)
  have inX (x : ℝ) :
      (∫ y in B.c..B.d,B.Dx x y+B.Dy x y)=
      (∫ y in B.c..B.d,B.Dx x y)+(∫ y in B.c..B.d,B.Dy x y) :=
    intervalIntegral.integral_add ((cDxY x).intervalIntegrable _ _) ((cDyY x).intervalIntegrable _ _)
  have hx (y : ℝ) (hy : y ∈ Icc B.c B.d) :
      (∫ x in B.a..B.b,B.Dx x y)=B.Fx B.b y-B.Fx B.a y := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x=>B.Fx x y)
    · intro x hx
      rw [uIcc_of_le B.hab] at hx
      exact B.dx x hx y hy
    · exact (cDxX y).intervalIntegrable _ _
  have hy (x : ℝ) (hx : x ∈ Icc B.a B.b) :
      (∫ y in B.c..B.d,B.Dy x y)=B.Fy x B.d-B.Fy x B.c := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=B.Fy x)
    · intro y hy
      rw [uIcc_of_le B.hcd] at hy
      exact B.dy x hx y hy
    · exact (cDyY x).intervalIntegrable _ _
  have ind (f : ℝ×ℝ→ℝ) (hf : Continuous f) :
      IntegrableOn f (uIoc B.a B.b ×ˢ uIoc B.c B.d) (volume.prod volume) := by
    have hK : IsCompact (uIcc B.a B.b ×ˢ uIcc B.c B.d) := isCompact_uIcc.prod isCompact_uIcc
    have h : IntegrableOn f (uIcc B.a B.b ×ˢ uIcc B.c B.d) (volume.prod volume) :=
      hf.continuousOn.integrableOn_compact hK
    exact h.mono_set (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hDX : IntervalIntegrable (fun x=>∫ y in B.c..B.d,B.Dx x y) volume B.a B.b := by
    rw [intervalIntegrable_iff]
    simp_rw [intervalIntegral.integral_of_le B.hcd]
    have hh := ind _ B.cDx
    unfold IntegrableOn at hh
    rw [←Measure.prod_restrict] at hh
    rw [uIoc_of_le B.hcd] at hh
    exact hh.integral_prod_left
  have hDY : IntervalIntegrable (fun x=>∫ y in B.c..B.d,B.Dy x y) volume B.a B.b := by
    rw [intervalIntegrable_iff]
    simp_rw [intervalIntegral.integral_of_le B.hcd]
    have hh := ind _ B.cDy
    unfold IntegrableOn at hh
    rw [←Measure.prod_restrict] at hh
    rw [uIoc_of_le B.hcd] at hh
    exact hh.integral_prod_left
  have hSwap : (∫ x in B.a..B.b,∫ y in B.c..B.d,B.Dx x y)=
      ∫ y in B.c..B.d,∫ x in B.a..B.b,B.Dx x y := by
    apply intervalIntegral_intervalIntegral_swap
    rw [Measure.volume_eq_prod]
    exact ind _ B.cDx
  have ex : (∫ y in B.c..B.d, ∫ x in B.a..B.b,B.Dx x y)=
      ∫ y in B.c..B.d,B.Fx B.b y-B.Fx B.a y := by
    apply intervalIntegral.integral_congr
    intro y h
    exact hx y (by rwa [uIcc_of_le B.hcd] at h)
  have ey : (∫ x in B.a..B.b, ∫ y in B.c..B.d,B.Dy x y)=
      ∫ x in B.a..B.b,B.Fy x B.d-B.Fy x B.c := by
    apply intervalIntegral.integral_congr
    intro x h
    exact hy x (by rwa [uIcc_of_le B.hab] at h)
  rw [FluxBox.integralDiv]
  simp_rw [inX]
  rw [intervalIntegral.integral_add hDX hDY,hSwap,ex,ey,
    intervalIntegral.integral_sub ((cFx B.b).intervalIntegrable _ _) ((cFx B.a).intervalIntegrable _ _),
    intervalIntegral.integral_sub ((cFy B.d).intervalIntegrable _ _) ((cFy B.c).intervalIntegrable _ _)]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change _=B.face 0+(B.face 1+(B.face 2+B.face 3))
  norm_num [FluxBox.face,Fin.ext_iff]
  ring

theorem actual_sewn_closed_flux {I : Type} [Fintype I] (B : I→FluxBox)
    (seam : (I×Fin 4) ≃ (I×Fin 4))
    (cancel : ∀ e : I×Fin 4,(B (seam e).1).face (seam e).2=-(B e.1).face e.2) :
    ∑ i,(B i).integralDiv=0 := by
  simp_rw [actual_rectangular_flux]
  have hprod := Fintype.sum_prod_type (fun e : I×Fin 4 => (B e.1).face e.2)
  rw [←hprod]
  have h := seam.sum_comp (fun e : I×Fin 4 => (B e.1).face e.2)
  simp only [Function.comp_apply,cancel,Finset.sum_neg_distrib] at h
  linarith

#print axioms actual_rectangular_flux
#print axioms actual_sewn_closed_flux
end SAQG.Full.Gravity.ProductScreen
