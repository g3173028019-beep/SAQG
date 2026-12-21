import Foundation.WessZuminoDuffyMeasure
import Foundation.WessZuminoCompactTopPrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The chart volume used by the signed Jacobian is exactly the
three ordered interval masses needed by the compact top primitive.
This is a literal measure-preserving coordinate rearrangement and
Fubini argument, with the compact support eliminating tails. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set MeasureTheory Function
open scoped Interval Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem wzSpace3_mass_iterated (f : Space3 → ℝ) (hf : Continuous f) (a b : ℝ) (hab : a ≤ b)
    (hzero : ∀ p : Space3, (¬ ∀ i, p i ∈ Ioo a b) → f p = 0) :
    (∫ p,f p) = ∫ x in a..b, ∫ y in a..b, ∫ z in a..b, f ![x,y,z] := by
  let e : Space3 ≃ᵐ ℝ × Duffy2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have he' (p : ℝ × Duffy2) : e.symm p = ![p.1,p.2 0,p.2 1] := by
    funext i
    fin_cases i <;> rfl
  let e2 : Duffy2 ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he2 : MeasurePreserving e2 := volume_preserving_finTwoArrow ℝ
  have he2' (p : ℝ × ℝ) : e2.symm p = ![p.1,p.2] := by funext i; fin_cases i <;> rfl
  have hC : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (fun _ : Fin 3 => a)) (b := fun _ => b))
    intro p hp
    exact hzero p (fun h => hp ⟨fun i => (h i).1.le,fun i => (h i).2.le⟩)
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hC
  have hPair : Integrable (fun p : ℝ × Duffy2 => f (e.symm p)) :=
    ((he.symm e).integrable_comp_emb e.symm.measurableEmbedding).2 hi
  have hInner (x : ℝ) : (∫ p : Duffy2, f ![x,p 0,p 1]) =
      ∫ y, ∫ z, f ![x,y,z] := by
    let g (p : Duffy2) := f ![x,p 0,p 1]
    have hg : Continuous g := hf.comp (by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const
      · exact continuous_apply 0
      · exact continuous_apply 1)
    have hc : HasCompactSupport g := by
      apply HasCompactSupport.intro (isCompact_Icc (a := (fun _ : Fin 2 => a)) (b := fun _ => b))
      intro p hp
      apply hzero
      intro h
      apply hp
      constructor
      · intro i
        fin_cases i
        · exact (h 1).1.le
        · exact (h 2).1.le
      · intro i
        fin_cases i
        · exact (h 1).2.le
        · exact (h 2).2.le
    have gi : Integrable g := hg.integrable_of_hasCompactSupport hc
    have gip : Integrable (fun p : ℝ × ℝ => g (e2.symm p)) :=
      ((he2.symm e2).integrable_comp_emb e2.symm.measurableEmbedding).2 gi
    calc
      _ = ∫ p : ℝ × ℝ,g (e2.symm p) := ((he2.symm e2).integral_comp' g).symm
      _ = _ := by
        change (∫ p : ℝ × ℝ,g (e2.symm p) ∂(volume : Measure ℝ).prod volume) = _
        rw [integral_prod _ gip]
        simp [g,he2']
  have hTriple : (∫ p,f p) = ∫ x, ∫ y, ∫ z, f ![x,y,z] := by
    calc
      _ = ∫ p : ℝ × Duffy2,f (e.symm p) := ((he.symm e).integral_comp' f).symm
      _ = _ := by
        change (∫ p : ℝ × Duffy2,f (e.symm p) ∂(volume : Measure ℝ).prod volume) = _
        rw [integral_prod _ hPair]
        simp_rw [he',hInner]
  rw [hTriple]
  have hEq (x y z : ℝ) (hz : z ∉ Ioc a b) : f ![x,y,z] = 0 :=
    hzero _ (fun h => hz (Ioo_subset_Ioc_self (h 2)))
  have hEqY (x y : ℝ) (hy : y ∉ Ioc a b) : (∫ z in a..b,f ![x,y,z]) = 0 := by
    apply intervalIntegral.integral_zero_ae
    exact Filter.Eventually.of_forall (fun z _ =>
      hzero _ (fun hp => hy (Ioo_subset_Ioc_self (hp 1))))
  have hEqX (x : ℝ) (hx : x ∉ Ioc a b) : (∫ y in a..b, ∫ z in a..b,f ![x,y,z]) = 0 := by
    apply intervalIntegral.integral_zero_ae
    exact Filter.Eventually.of_forall (fun y _ =>
      intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall (fun z _ =>
        hzero _ (fun hp => hx (Ioo_subset_Ioc_self (hp 0))))))
  have hR (g : ℝ → ℝ) (h : ∀ t ∉ Ioc a b,g t = 0) : (∫ t,g t) = ∫ t in a..b,g t := by
    rw [intervalIntegral.integral_of_le hab,setIntegral_eq_integral_of_forall_compl_eq_zero h]
  have hZ (x y : ℝ) : (∫ z,f ![x,y,z]) = ∫ z in a..b,f ![x,y,z] := hR _ (hEq x y)
  have hY (x : ℝ) : (∫ y,∫ z in a..b,f ![x,y,z]) = ∫ y in a..b,∫ z in a..b,f ![x,y,z] :=
    hR _ (hEqY x)
  simp_rw [hZ,hY]
  exact hR _ hEqX

end SAQG.Foundation.WessZumino
