import Quantum.Section07MeasuredGround
import Quantum.Section07ProductGround
import Quantum.Section07RailSecondMoment

/-! §7 actual occupied guide/rail clock in the finite tensor regulator.
The rest work is included and then subtracted exactly as in the source.
Both cg:upper and cg:select refer to this same actual operator. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped InnerProductSpace BigOperators Matrix
open Matrix
namespace SAQG.Quantum.Section07
open MatrixClock

variable {N ι : Type*} [Fintype N] [Fintype ι] [DecidableEq N] [DecidableEq ι]

section Expectation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem expectation_add_exact (A B : E→ₗ[ℂ]E) (f : E) :
    measuredExpectation (A+B) f=measuredExpectation A f+measuredExpectation B f := by
  unfold measuredExpectation
  rw [LinearMap.add_apply,inner_add_right,Complex.add_re]

theorem expectation_sum_exact {K : Type*} [Fintype K] (A : K→(E→ₗ[ℂ]E)) (f : E) :
    measuredExpectation (∑ k,A k) f=∑ k,measuredExpectation (A k) f := by
  unfold measuredExpectation
  rw [LinearMap.sum_apply,inner_sum]
  exact map_sum Complex.reCLM _ _

theorem expectation_scalar_exact (a : ℝ) (f : E) (hf : ‖f‖=1) :
    measuredExpectation ((a:ℂ) • (LinearMap.id : E→ₗ[ℂ]E)) f=a := by
  unfold measuredExpectation
  rw [LinearMap.smul_apply,LinearMap.id_apply,inner_smul_right,ground_expectation_one f hf,
    mul_one,Complex.ofReal_re]

private theorem symmetric_sum {K : Type*} [Fintype K] (A : K→(E→ₗ[ℂ]E))
    (hA : ∀ k,(A k).IsSymmetric) : (∑ k,A k).IsSymmetric := by
  intro f g
  rw [LinearMap.sum_apply,LinearMap.sum_apply,sum_inner,inner_sum]
  exact Finset.sum_congr rfl (fun k _=>hA k f g)

end Expectation

def countedGuideOperator (A : EuclideanSpace ℂ ι→ₗ[ℂ]EuclideanSpace ℂ ι) (a : ℝ) :
    CopyWave N ι→ₗ[ℂ]CopyWave N ι :=
  (∑ j : N,copiedObservable j A)+(Complex.ofReal ((Fintype.card N : ℝ)*a)) • LinearMap.id

omit [DecidableEq ι] in
private theorem copiedObservable_symmetric (j : N) (A : EuclideanSpace ℂ ι→ₗ[ℂ]EuclideanSpace ℂ ι)
    (hA : A.IsSymmetric) : (copiedObservable j A).IsSymmetric := by
  intro f g
  let e := readCopy (ι:=ι) j
  rw [←e.inner_map_map,←e.inner_map_map f]
  change ⟪e (conjugateGuideOperator e (componentLift _ A) f),e g⟫_ℂ =
    ⟪e f,e (conjugateGuideOperator e (componentLift _ A) g)⟫_ℂ
  rw [conjugateGuideOperator_apply,conjugateGuideOperator_apply,
    PiLp.inner_apply,componentLift_inner]
  exact Finset.sum_congr rfl (fun i _=>hA _ _)

omit [DecidableEq ι] in
private theorem countedGuideOperator_symmetric
    (A : EuclideanSpace ℂ ι→ₗ[ℂ]EuclideanSpace ℂ ι) (a : ℝ) (hA : A.IsSymmetric) :
    (countedGuideOperator (N:=N) A a).IsSymmetric := by
  unfold countedGuideOperator
  apply LinearMap.IsSymmetric.add
  · exact symmetric_sum (fun j : N=>copiedObservable j A) (fun j=>copiedObservable_symmetric j A hA)
  · exact LinearMap.IsSymmetric.id.smul (Complex.conj_ofReal _)


/-- Actual joint Hamiltonian from M copies of the one-guide source.
The finite clock compares charge sectors without equating different
charges or deleting the rail rest cost. -/
def actualOccupiedGuideClock {Δ σ cK : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (E₀ k I ν Er : ℝ) (hI : 0<I) (hν : 0<ν) : ClockSpec (N→ι) where
  inertia := I
  rateCap := ν
  restEnergy := Er
  Hg := Matrix.toEuclideanLin.symm (countedGuideOperator (N:=N) S.excessEnergy E₀)
  K := Matrix.toEuclideanLin.symm (countedGuideOperator (N:=N) S.meanSubtractedLever k)
  Hg_hermitian := Matrix.isSymmetric_toEuclideanLin_iff.mp
    (by rw [LinearEquiv.apply_symm_apply]; exact countedGuideOperator_symmetric _ _ S.energy_symmetric)
  K_hermitian := Matrix.isSymmetric_toEuclideanLin_iff.mp
    (by rw [LinearEquiv.apply_symm_apply]; exact countedGuideOperator_symmetric _ _ S.lever_symmetric)
  inertia_pos := hI
  rateCap_pos := hν

theorem actual_occupied_clock_Hg {Δ σ cK : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (E₀ k I ν Er : ℝ) (hI : 0<I) (hν : 0<ν) :
    (actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν).Hg.toEuclideanLin=
      countedGuideOperator (N:=N) S.excessEnergy E₀ := LinearEquiv.apply_symm_apply _ _

theorem actual_occupied_clock_K {Δ σ cK : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (E₀ k I ν Er : ℝ) (hI : 0<I) (hν : 0<ν) :
    (actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν).K.toEuclideanLin=
      countedGuideOperator (N:=N) S.meanSubtractedLever k := LinearEquiv.apply_symm_apply _ _

def originalFibreExcess (C : ClockSpec (N→ι)) (E₀ P : ℝ) (ψ : CopyWave N ι) : ℝ :=
  measuredExpectation (C.energy 0 P).toEuclideanLin ψ-(Fintype.card N : ℝ)*E₀-C.restEnergy

theorem original_occupied_guide_excess_split {Δ σ cK : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (E₀ k I ν Er P : ℝ) (hI : 0<I) (hν : 0<ν) (ψ : CopyWave N ι) (hu : ‖ψ‖=1) :
    let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
    originalFibreExcess C E₀ P ψ=
      (∑ j : N,measuredExpectation (copiedObservable j S.excessEnergy) ψ)+
        measuredExpectation (C.railInGuide P).toEuclideanLin ψ := by
  dsimp only
  let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
  have hM : (1 : Matrix (N→ι) (N→ι) ℂ).toEuclideanLin=LinearMap.id := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,Matrix.toLin_one]
  change originalFibreExcess C E₀ P ψ=_
  unfold originalFibreExcess ClockSpec.energy
  simp only [mul_zero,sub_zero,map_add,map_smul,hM,expectation_add_exact,expectation_scalar_exact _ _ hu]
  rw [actual_occupied_clock_Hg]
  unfold countedGuideOperator
  rw [expectation_add_exact,expectation_sum_exact,expectation_scalar_exact _ _ hu]
  change _+_+_+Er-_-Er=_
  ring

theorem original_actual_fixed_fibre_charge_selection {Δ σ cK : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (hΔ : 0<Δ) (hσ : 0≤σ) (hK : 0≤cK)
    (E₀ k I ν Er P : ℝ) (hI : 0<I) (hν : 0<ν) (ψ : CopyWave N ι) (hu : ‖ψ‖=1) :
    let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
    let ε := originalFibreExcess C E₀ P ψ
    0≤ε ∧ |P-(Fintype.card N : ℝ)*k|≤
      2*σ*Real.sqrt ((Fintype.card N : ℝ)*ε/Δ)+Real.sqrt (2*I*ε)+(cK+1/ν)*ε := by
  dsimp only
  let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
  let ε := originalFibreExcess C E₀ P ψ
  let T := measuredExpectation (C.railInGuide P).toEuclideanLin ψ
  let G := ∑ j : N,measuredExpectation (copiedObservable j S.excessEnergy) ψ
  have hs : ε=G+T := original_occupied_guide_excess_split S E₀ k I ν Er P hI hν ψ hu
  have hT : 0≤T := original_actual_rail_is_nonnegative C P ψ
  have hG : 0≤G := Finset.sum_nonneg (fun j _=>by
    let s := actualCopiedGroundSlot S hσ j
    exact (mul_nonneg hΔ.le (sq_nonneg _)).trans (original_arbitrary_state_excited_probability s ψ).2)
  have hεG : G≤ε := by rw [hs]; exact le_add_of_nonneg_right hT
  have hεT : T≤ε := by rw [hs]; exact le_add_of_nonneg_left hG
  have hBound := (original_actual_finite_copy_bound S hΔ hσ hK ψ hu hεG).2
  have hKactual : measuredExpectation C.K.toEuclideanLin ψ-(Fintype.card N:ℝ)*k =
      ∑ j : N,measuredExpectation (copiedObservable j S.meanSubtractedLever) ψ := by
    rw [actual_occupied_clock_K,countedGuideOperator,expectation_add_exact,expectation_sum_exact,
      expectation_scalar_exact _ _ hu,add_sub_cancel_right]
  have hspread := original_actual_rail_charge_deviation C P ψ hu
  have hSecond : absoluteChargeDeviation C P ψ≤Real.sqrt (2*I*ε)+ε/ν := by
    refine hspread.2.trans (add_le_add (Real.sqrt_le_sqrt ?_) ?_)
    · exact mul_le_mul_of_nonneg_left hεT (mul_nonneg (by norm_num) hI.le)
    · exact div_le_div_of_nonneg_right hεT hν.le
  refine ⟨hG.trans hεG,?_⟩
  apply low_work_charge_bound P (Fintype.card N : ℝ) k (measuredExpectation C.K.toEuclideanLin ψ)
    σ ε Δ cK I ν (absoluteChargeDeviation C P ψ)
  · rw [hKactual]
    exact hBound
  · exact hSecond
  · exact hspread.1

#print axioms actualOccupiedGuideClock
#print axioms original_occupied_guide_excess_split
#print axioms original_actual_fixed_fibre_charge_selection
end SAQG.Quantum.Section07
