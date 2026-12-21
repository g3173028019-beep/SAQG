import Gravity.Section27HarmonicSquareDescent
import Gravity.Section27SquareLaplacian
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! A jointly smooth even harmonic family descends through the physical
square on a fixed product neighborhood. The descendant is one explicit
Poisson integral with the paired kernel, not a choice of a holomorphic
conjugate or a descendant at each time. -/
namespace SAQG.Full.Gravity.ProductScreen
open Set Filter Metric Complex InnerProductSpace Laplacian MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 650000

abbrev ComplexSpaceTime := ℝ × ℂ

def pairedSquareKernel (w ζ : ℂ) : ℝ := ((ζ^2+w)/(ζ^2-w)).re

private theorem pairedSquareKernel_eq (ζ z : ℂ) (A : ζ-z≠0) (B : ζ+z≠0) :
    pairedSquareKernel (z^2) ζ = (((ζ+z)/(ζ-z)).re+((ζ-z)/(ζ+z)).re)/2 := by
  have E : ζ^2-z^2=(ζ-z)*(ζ+z) := by ring
  have Q : (ζ^2+z^2)/(ζ^2-z^2) = ((ζ+z)/(ζ-z)+(ζ-z)/(ζ+z))/2 := by
    rw [E]
    field_simp [A,B]
    ring
  simpa only [pairedSquareKernel,Complex.div_ofNat_re,Complex.add_re] using congrArg Complex.re Q

def timeHarmonicSquareDescendant (R : ℝ) (f : ComplexSpaceTime→ℝ)
    (p : ComplexSpaceTime) : ℝ :=
  Real.circleAverage (fun ζ=>pairedSquareKernel p.2 ζ * f (p.1,ζ)) 0 R

private theorem sphere_norm_at_zero {R : ℝ} {ζ : ℂ} (H : ζ ∈ sphere (0:ℂ) R) :
    ‖ζ‖=R := by simpa only [mem_sphere,dist_zero_right] using H

private theorem harmonicCircle_paired_representation (f : ℂ→ℝ) {R : ℝ} (R0 : 0<R)
    (H : HarmonicOnNhd f (closedBall (0:ℂ) R)) {z : ℂ} (Z : z ∈ ball (0:ℂ) R)
    (E : f (-z)=f z) :
    Real.circleAverage (fun ζ=>pairedSquareKernel (z^2) ζ*f ζ) 0 R = f z := by
  have Z1 : ‖z‖<R := mem_ball_zero_iff.1 Z
  have Z' : -z∈ball (0:ℂ) R := by rw [mem_ball_zero_iff,norm_neg]; exact Z1
  let a := fun ζ : ℂ=>((ζ+z)/(ζ-z)).re*f ζ
  let b := fun ζ : ℂ=>((ζ-z)/(ζ+z)).re*f ζ
  have DN (ζ : ℂ) (S : ζ∈sphere (0:ℂ) R) : ζ-z≠0 := by
    intro J
    exact Z1.ne ((congrArg norm (sub_eq_zero.1 J)).symm.trans (sphere_norm_at_zero S))
  have DP (ζ : ℂ) (S : ζ∈sphere (0:ℂ) R) : ζ+z≠0 := by
    intro J
    have Q := congrArg norm (eq_neg_of_add_eq_zero_left J)
    rw [norm_neg,sphere_norm_at_zero S] at Q
    exact Z1.ne Q.symm
  have CF : ContinuousOn f (sphere (0:ℂ) R) :=
    H.contDiffOn.continuousOn.mono (fun _ w=>sphere_subset_closedBall w)
  have Pp : ContinuousOn (fun ζ : ℂ=>ζ+z) (sphere (0:ℂ) R) :=
    (continuous_id.add continuous_const).continuousOn
  have Pm : ContinuousOn (fun ζ : ℂ=>ζ-z) (sphere (0:ℂ) R) :=
    (continuous_id.sub continuous_const).continuousOn
  have CA : ContinuousOn a (sphere (0:ℂ) R) :=
    (Complex.continuous_re.comp_continuousOn (Pp.div Pm DN)).mul CF
  have CB : ContinuousOn b (sphere (0:ℂ) R) :=
    (Complex.continuous_re.comp_continuousOn (Pm.div Pp DP)).mul CF
  have IA := CA.circleIntegrable R0.le
  have IB := CB.circleIntegrable R0.le
  have UA : (Complex.re ∘ herglotzRieszKernel (0:ℂ) z) • f = a := by
    funext ζ
    change (herglotzRieszKernel (0:ℂ) z ζ).re*f ζ=((ζ+z)/(ζ-z)).re*f ζ
    simp only [herglotzRieszKernel_def,sub_zero]
  have UB : (Complex.re ∘ herglotzRieszKernel (0:ℂ) (-z)) • f = b := by
    funext ζ
    change (herglotzRieszKernel (0:ℂ) (-z) ζ).re*f ζ=((ζ-z)/(ζ+z)).re*f ζ
    simp only [herglotzRieszKernel_def,sub_zero]
    simp [sub_eq_add_neg]
  have J₁ : Real.circleAverage a 0 R=f z := by
    rw [← UA]
    exact H.circleAverage_re_herglotzRieszKernel_smul Z
  have J₂ : Real.circleAverage b 0 R=f (-z) := by
    rw [← UB]
    exact H.circleAverage_re_herglotzRieszKernel_smul Z'
  have EQ : EqOn (fun ζ=>pairedSquareKernel (z^2) ζ*f ζ)
      (fun ζ=>(1/2:ℝ) • (a ζ+b ζ)) (sphere (0:ℂ) |R|) := by
    intro ζ S
    rw [abs_of_pos R0] at S
    change pairedSquareKernel (z^2) ζ*f ζ=(1/2:ℝ) • (a ζ+b ζ)
    rw [pairedSquareKernel_eq ζ z (DN ζ S) (DP ζ S)]
    simp only [smul_eq_mul,a,b]
    ring
  rw [Real.circleAverage_congr_sphere EQ,Real.circleAverage_fun_smul,
    Real.circleAverage_fun_add IA IB,J₁,J₂,E,smul_eq_mul]
  ring

theorem time_harmonic_square_descendant_smooth (f : ComplexSpaceTime→ℝ)
    (I : Set ℝ) (IO : IsOpen I) {R S : ℝ} (R0 : 0<R) (RS : R<S)
    (F : ContDiffOn ℝ ∞ f (I ×ˢ ball (0:ℂ) S)) :
    ContDiffOn ℝ ∞ (timeHarmonicSquareDescendant R f) (I ×ˢ ball (0:ℂ) (R^2)) := by
  let W : Set ComplexSpaceTime := I ×ˢ ball (0:ℂ) (R^2)
  have WO : IsOpen W := IO.prod isOpen_ball
  let T := W ×ˢ uIcc (0:ℝ) (2*Real.pi)
  let C := fun q : ComplexSpaceTime×ℝ=>circleMap 0 R q.2
  let Z := fun q : ComplexSpaceTime×ℝ=>q.1.2
  let A := fun q=>C q^2+Z q
  let B := fun q=>C q^2-Z q
  have CC : ContDiff ℝ ∞ C := (contDiff_circleMap 0 R).comp contDiff_snd
  have ZC : ContDiff ℝ ∞ Z := contDiff_snd.comp contDiff_fst
  have AC : ContDiff ℝ ∞ A := (CC.pow 2).add ZC
  have BC : ContDiff ℝ ∞ B := (CC.pow 2).sub ZC
  have BN (q : ComplexSpaceTime×ℝ) (Q : q∈T) : B q≠0 := by
    intro J
    have L := congrArg norm (sub_eq_zero.1 J)
    have N : ‖C q‖=R := (norm_circleMap_zero R q.2).trans (abs_of_pos R0)
    rw [norm_pow,N] at L
    exact (mem_ball_zero_iff.1 Q.1.2).ne L.symm
  have BI : ContDiffOn ℝ ∞ (fun q=>(B q)⁻¹) T := BC.contDiffOn.fun_inv BN
  have Qc : ContDiffOn ℝ ∞ (fun q=>A q/B q) T := by
    simpa only [div_eq_mul_inv] using AC.contDiffOn.mul BI
  have KC : ContDiffOn ℝ ∞ (fun q=>((A q)/(B q)).re) T :=
    Complex.reCLM.contDiff.comp_contDiffOn Qc
  let X := fun q : ComplexSpaceTime×ℝ=>(q.1.1,C q)
  have XC : ContDiff ℝ ∞ X := (contDiff_fst.comp contDiff_fst).prodMk CC
  have XM : MapsTo X T (I ×ˢ ball (0:ℂ) S) := by
    intro q Q
    refine ⟨Q.1.1,mem_ball_zero_iff.2 ?_⟩
    exact ((norm_circleMap_zero R q.2).trans (abs_of_pos R0)).trans_lt RS
  have P : ContDiffOn ℝ ∞ (fun q : ComplexSpaceTime×ℝ=>
      pairedSquareKernel q.1.2 (circleMap 0 R q.2) * f (q.1.1,circleMap 0 R q.2)) T :=
    KC.mul (F.comp XC.contDiffOn XM)
  have K : ContDiffOn ℝ ∞ (fun p : ComplexSpaceTime=>∫ θ in (0:ℝ)..(2*Real.pi),
      pairedSquareKernel p.2 (circleMap 0 R θ)*f (p.1,circleMap 0 R θ)) W :=
    ContDiffOn.parametric_intervalIntegral (μ:=volume) WO P
  unfold timeHarmonicSquareDescendant
  simp only [Real.circleAverage_def]
  exact K.const_smul ((2*Real.pi)⁻¹)

theorem time_harmonic_square_descendant_readback (f : ComplexSpaceTime→ℝ)
    (I : Set ℝ) {R : ℝ} (R0 : 0<R)
    (H : ∀ t∈I,HarmonicOnNhd (fun z=>f (t,z)) (closedBall (0:ℂ) R))
    (E : ∀ t∈I,∀ z∈ball (0:ℂ) R,f (t,-z)=f (t,z)) :
    ∀ t∈I,∀ z∈ball (0:ℂ) R,timeHarmonicSquareDescendant R f (t,z^2)=f (t,z) :=
  fun t T z Z=>harmonicCircle_paired_representation (fun w=>f (t,w)) R0 (H t T) Z (E t T z Z)

#print axioms time_harmonic_square_descendant_smooth
#print axioms time_harmonic_square_descendant_readback

end
end SAQG.Full.Gravity.ProductScreen
