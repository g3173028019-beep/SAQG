import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The analytic local branch lemma for the §27 double-rectangle
pillowcase. A harmonic remainder invariant under z↦−z descends through
the actual branched complex square. Mere smooth evenness is not enough. -/
namespace SAQG.Full.Gravity.ProductScreen
open Complex InnerProductSpace Metric Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

/-- Even part of a holomorphic germ under the actual order-two
quotient. The proof uses its convergent even Taylor subseries. -/
theorem holomorphic_even_part_descends_square (F : ℂ→ℂ)
    (A : AnalyticAt ℂ F 0) :
    ∃ G : ℂ→ℂ, AnalyticAt ℂ G 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), G (z^2)=(F z+F (-z))/2 := by
  obtain ⟨p,P⟩ := A
  have H₀ := hasFPowerSeriesAt_iff.mp P
  obtain ⟨r,r0,H⟩ := Metric.eventually_nhds_iff.1 H₀
  have HS (z : ℂ) (Z : ‖z‖<r) : HasSum (fun n=>z^n*p.coeff n) (F z) := by
    have E := H (show dist z 0<r by simpa only [dist_zero_right] using Z)
    simpa only [smul_eq_mul,zero_add] using E
  let a : ℕ→ℂ := fun n=>p.coeff (2*n)
  let G := fun w : ℂ=>∑' n, w^n*a n
  have I : Function.Injective (fun n : ℕ=>2*n) := mul_right_injective₀ (two_ne_zero' ℕ)
  have EvenSum (z : ℂ) (Z : ‖z‖<r) :
      HasSum (fun n : ℕ=>(z^2)^n*a n) (G (z^2)) := by
    unfold G
    apply Summable.hasSum
    have S := (HS z Z).summable.comp_injective I
    change Summable (fun n : ℕ=>z^(2*n)*p.coeff (2*n)) at S
    simpa only [pow_mul,a] using S
  have GA : AnalyticAt ℂ G 0 := by
    refine ⟨FormalMultilinearSeries.ofScalars ℂ a,hasFPowerSeriesAt_iff.mpr ?_⟩
    refine Metric.eventually_nhds_iff.2 ⟨r^2,sq_pos_of_pos r0,?_⟩
    intro w W
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0<(2:ℕ) by decide)
    have Z : ‖z‖<r := by
      rw [dist_zero_right,norm_pow] at W
      nlinarith [norm_nonneg z]
    simpa only [smul_eq_mul,FormalMultilinearSeries.coeff_ofScalars,zero_add] using EvenSum z Z
  refine ⟨G,GA,Metric.eventually_nhds_iff.2 ⟨r,r0,?_⟩⟩
  intro z Z₀
  have Z : ‖z‖<r := by simpa only [dist_zero_right] using Z₀
  have Z' : ‖-z‖<r := by simpa only [norm_neg] using Z
  let b := fun n : ℕ=>(z^n*p.coeff n+(-z)^n*p.coeff n)/2
  have AB : HasSum b ((F z+F (-z))/2) := ((HS z Z).add (HS (-z) Z')).div_const 2
  have BE : HasSum (fun n : ℕ=>b (2*n)) (G (z^2)) := by
    apply (EvenSum z Z).congr_fun
    intro n
    have K : (-z)^(2*n)=z^(2*n) := (even_two.mul_right n).neg_pow z
    simp only [b,K,a,pow_mul]
    ring
  have BO : HasSum (fun n : ℕ=>b (2*n+1)) (0:ℂ) := by
    have HZ : HasSum (fun _ : ℕ=>(0:ℂ)) 0 := hasSum_zero
    apply HZ.congr_fun
    intro n
    have K : (-z)^(2*n)=z^(2*n) := (even_two.mul_right n).neg_pow z
    simp only [b,pow_succ _ (2*n),K]
    ring
  have K := HasSum.even_add_odd BE BO
  rw [add_zero] at K
  exact K.unique AB

/-- An actual local harmonic, invariant lift descends smoothly, and
the descended germ is harmonic in the physical corner coordinate.
The theorem is conditional on a harmonic remainder, not arbitrary
even smoothness or on solvability of a global PDE. -/
theorem harmonic_even_germ_descends_square (f : ℂ→ℝ)
    (hf : HarmonicAt f 0) (Even : ∀ᶠ z in 𝓝 (0:ℂ), f (-z)=f z) :
    ∃ g : ℂ→ℝ, HarmonicAt g 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), g (z^2)=f z := by
  obtain ⟨r,r0,R⟩ := isOpen_iff.1 (isOpen_setOfPred_harmonicAt f) (0:ℂ) hf
  obtain ⟨F,FA,FR⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (show HarmonicOnNhd f (ball (0:ℂ) r) from fun _ h=>R h)
  obtain ⟨G,GA,EQ⟩ := holomorphic_even_part_descends_square F (FA 0 (mem_ball_self r0))
  refine ⟨fun z=>(G z).re,GA.harmonicAt_re,?_⟩
  filter_upwards [EQ,ball_mem_nhds (0:ℂ) r0,Even] with z E Z Hz
  have Z' : -z∈ball (0:ℂ) r := by simpa only [mem_ball,dist_zero_right,norm_neg] using Z
  change (G (z^2)).re=f z
  have R₁ : (F z).re=f z := FR Z
  have R₂ : (F (-z)).re=f (-z) := FR Z'
  rw [E,Complex.div_ofNat_re,Complex.add_re,R₁,R₂,Hz]
  ring

#print axioms holomorphic_even_part_descends_square
#print axioms harmonic_even_germ_descends_square
end
end SAQG.Full.Gravity.ProductScreen
