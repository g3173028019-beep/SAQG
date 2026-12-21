import Dynamics.DressedMountedAveragedClamp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! §18.10: actual finite zero-shear transition graph and its convergent
Euclidean-time response. The subtracted instantaneous expectation is the
actual physical D₂ average, not an independent counterterm. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock MeasureTheory
open scoped Matrix
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => ι×Copy
local notation "K" => κ×M
local notation "L" => ActualMountSidebandLabel κ ι
local notation "N" => ActualBoundedMountNumber (OctetMountIndex ι)

theorem original_averaged_mount_D2_equals_graph_frozen
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) :
    actualAveragedMountScalarD2 S x a b I Ω k =
      2*(∑ p : L, actualMountVacuumSidebandWeight S x a b I Ω k ord p/
        actualMountVacuumSidebandGap S x a b k p) := by
  rw [original_averaged_mounted_scalar_dirac_clamp S x a b I Ω k ord]
  congr 1
  let E := fun t => actualMountMatterEnergy S x a b (k t)
  let D := fun (t : κ) (i j : M) (p : N) =>
    ‖actualDiracPairSidebandState S x a b I Ω k ord t i j (actualMountBoundedOccupation p)‖^2
  let C := fun (t : κ) (i j : M) (p : N) =>
    ‖actualScalarPairSidebandState S x a b I Ω k t i j (actualMountBoundedOccupation p)‖^2
  change (∑ t : κ, ∑ i : M, ∑ j : M, ∑ p : N, (D t i j p+C t i j p)/(E t i+E t j))=_
  calc
    _ = (∑ t : κ, ∑ i : M, ∑ j : M, ∑ p : N, D t i j p/(E t i+E t j))+
        (∑ t : κ, ∑ i : M, ∑ j : M, ∑ p : N, C t i j p/(E t i+E t j)) := by
      simp only [add_div,Finset.sum_add_distrib]
    _ = _ := by
      simp only [ActualMountSidebandLabel,Fintype.sum_prod_type,Fintype.sum_bool,
        actualMountVacuumSidebandWeight,actualMountVacuumSideband,actualMountVacuumSidebandGap,
        actualScalarPairGap,Prod.fst,Prod.snd,if_true,if_false,Bool.false_eq_true,D,C,E]

private def actualEuclideanRate (E ω : ℝ) : ℂ := -(E:ℂ)+Complex.I*(ω:ℂ)

private theorem actual_euclidean_rate_real (E ω : ℝ) : (actualEuclideanRate E ω).re=-E := by
  simp [actualEuclideanRate,Complex.mul_re]

private theorem actual_euclidean_rate_imag (E ω : ℝ) : (actualEuclideanRate E ω).im=ω := by
  simp [actualEuclideanRate,Complex.mul_im]

private theorem actual_weighted_mode_correlation_integrable (E w ω : ℝ) (hE : 0<E) :
    IntegrableOn (fun t : ℝ => (w:ℂ)*Complex.exp (actualEuclideanRate E ω*(t:ℂ))) (Set.Ioi 0) := by
  have hr : (actualEuclideanRate E ω).re<0 := by rw [actual_euclidean_rate_real]; linarith
  exact (integrableOn_exp_mul_complex_Ioi hr 0).const_mul _

private theorem actual_weighted_mode_correlation_integral (E w ω : ℝ) (hE : 0<E) :
    (∫ t : ℝ in Set.Ioi 0,(w:ℂ)*Complex.exp (actualEuclideanRate E ω*(t:ℂ))).re=
      w*E/(E^2+ω^2) := by
  let a := actualEuclideanRate E ω
  have hr : a.re<0 := by
    change (actualEuclideanRate E ω).re<0
    rw [actual_euclidean_rate_real]
    linarith
  change (∫ t : ℝ in Set.Ioi 0,(w:ℂ)*Complex.exp (a*(t:ℂ))).re=_
  rw [integral_const_mul,integral_exp_mul_complex_Ioi hr]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rw [Complex.div_re,Complex.normSq_apply]
  simp only [Complex.neg_re,Complex.one_re,Complex.neg_im,Complex.one_im,neg_zero,zero_mul,add_zero,
    a,actual_euclidean_rate_real,actual_euclidean_rate_imag,neg_mul_neg,one_mul]
  ring

def originalActualEuclideanMountInverse (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (ω : ℝ) : ℝ :=
  let d := actualMountVacuumSidebandGap S x a b k
  let e := actualMountVacuumSidebandEnergy (κ:=κ) (ι:=ι) Ω
  let w := actualMountVacuumSidebandWeight S x a b I Ω k ord
  actualAveragedMountScalarD2 S x a b I Ω k -
    2*(∫ t : ℝ in Set.Ioi 0,∑ p : L, (w p:ℂ)*
      Complex.exp (actualEuclideanRate (d p+e p) ω*(t:ℂ))).re

theorem original_actual_mount_euclidean_response
    (S : SpectralPort ι) (x a b I Ω : ℝ) (hΩ : 0<Ω) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (ω : ℝ) :
    let d := actualMountVacuumSidebandGap S x a b k
    let e := actualMountVacuumSidebandEnergy (κ:=κ) (ι:=ι) Ω
    let w := actualMountVacuumSidebandWeight S x a b I Ω k ord
    originalActualEuclideanMountInverse S x a b I Ω k ord ω=
      DressedSidebands.liveResponse d e w (ω^2) := by
  intro d e w
  have hd (p : L) : 0<d p :=
    actual_scalar_graph_pair_gap_positive S x a b (k p.1.2.1) p.1.2.2.1 p.1.2.2.2
  have he (p : L) : 0≤e p := mul_nonneg (Nat.cast_nonneg _) hΩ.le
  let E := fun p : L => d p+e p
  have hp (p : L) : 0<E p := add_pos_of_pos_of_nonneg (hd p) (he p)
  have hg : ∀ p ∈ (Finset.univ:Finset L),
      IntegrableOn (fun t : ℝ => (w p:ℂ)*Complex.exp (actualEuclideanRate (E p) ω*(t:ℂ))) (Set.Ioi 0) :=
    fun p _ => actual_weighted_mode_correlation_integrable (E p) (w p) ω (hp p)
  have hCorr :
      (∫ t : ℝ in Set.Ioi 0, ∑ p : L, (w p:ℂ)*Complex.exp (actualEuclideanRate (E p) ω*(t:ℂ))).re=
        ∑ p : L, w p*E p/((E p)^2+ω^2) := by
    rw [integral_finsetSum Finset.univ hg]
    change Complex.reCLM (∑ p : L, ∫ t : ℝ in Set.Ioi 0,
      (w p:ℂ)*Complex.exp (actualEuclideanRate (E p) ω*(t:ℂ)))=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p _
    exact actual_weighted_mode_correlation_integral (E p) (w p) ω (hp p)
  have hD : actualAveragedMountScalarD2 S x a b I Ω k=2*(∑ p : L, w p/d p) :=
    original_averaged_mount_D2_equals_graph_frozen S x a b I Ω k ord
  have hcost := DressedSidebands.exact_static_recoil d e w hd he
  have hpair (p : L) : w p*E p/((E p)^2+ω^2)=
      w p/E p-(w p/E p)*(ω^2/((E p)^2+ω^2)) := by
    have hden : 0<(E p)^2+ω^2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hp p).ne') (sq_nonneg _)
    field_simp [(hp p).ne',hden.ne'] <;> ring
  unfold originalActualEuclideanMountInverse DressedSidebands.liveResponse
  change actualAveragedMountScalarD2 S x a b I Ω k-
    2*(∫ t : ℝ in Set.Ioi 0,∑ p : L,(w p:ℂ)*Complex.exp (actualEuclideanRate (E p) ω*(t:ℂ))).re=
      DressedSidebands.staticCost d e w+2*(∑ p : L,(w p/E p)*(ω^2/((E p)^2+ω^2)))
  rw [hD,hCorr,←hcost]
  simp_rw [hpair,Finset.sum_sub_distrib]
  ring

#print axioms original_averaged_mount_D2_equals_graph_frozen
#print axioms original_actual_mount_euclidean_response
end SAQG.Full.Dynamics
