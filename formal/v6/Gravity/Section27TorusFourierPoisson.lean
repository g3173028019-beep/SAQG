import Gravity.Section27RectangularSpectrum

/-! §27 specimen:closedpulse: actual spatial Poisson inversion on
the normalized rectangular torus. From the physical mean-zero source,
construct a real smooth periodic solution by the uniformly controlled
Fourier series; derive, rather than assume, termwise classical Δ. -/
namespace SAQG.Gravity.Section27Fourier
open MeasureTheory Complex Function Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2800000

def modeSeries (a : Wave → ℂ) (x : Plane) : ℂ := ∑' n, a n • mode n x

def modeMajor (a : Wave → ℂ) (k : ℕ) (n : Wave) : ℝ :=
  (4*Real.pi)^k*(weight n^k*‖a n‖)

theorem phase_weight_bound (n : Wave) : ‖phase n‖≤ (4*Real.pi)*weight n := by
  have A : ((n 0).natAbs:ℝ)≤weight n := by
    have J : ((n 0).natAbs:ℝ)≤((max (n 0).natAbs (n 1).natAbs : ℕ):ℝ) := by
      exact_mod_cast (le_max_left (n 0).natAbs (n 1).natAbs)
    unfold weight
    linarith only [J]
  have B : ((n 1).natAbs:ℝ)≤weight n := by
    have J : ((n 1).natAbs:ℝ)≤((max (n 0).natAbs (n 1).natAbs : ℕ):ℝ) := by
      exact_mod_cast (le_max_right (n 0).natAbs (n 1).natAbs)
    unfold weight
    linarith only [J]
  have M : (0:ℝ)≤2*Real.pi := by positivity [Real.pi_pos]
  have D := mul_le_mul_of_nonneg_left (add_le_add A B) M
  apply (norm_phase_le n).trans
  linarith only [D]

theorem modeMajor_bound (a : Wave → ℂ) (k : ℕ) (n : Wave) (x : Plane) :
    ‖iteratedFDeriv ℝ k (fun y=>a n • mode n y) x‖≤modeMajor a k n := by
  apply (mode_iteratedFDeriv_bound_smul n (a n) k x).trans
  have Q := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (phase_weight_bound n) k) (norm_nonneg (a n))
  unfold modeMajor
  rw [mul_pow] at Q
  simpa only [mul_comm,mul_left_comm,mul_assoc] using Q

theorem modeMajor_summable (a : Wave→ℂ)
    (A : ∀ k : ℕ, Summable (fun n => weight n^k*‖a n‖)) (k : ℕ) :
    Summable (modeMajor a k) := (A k).mul_left _

theorem modeSeries_smooth (a : Wave→ℂ)
    (A : ∀ k : ℕ, Summable (fun n=>weight n^k*‖a n‖)) :
    ContDiff ℝ ∞ (modeSeries a) := by
  unfold modeSeries
  apply contDiff_tsum (v:=modeMajor a)
    (fun n=>(mode_smooth n).const_smul (a n))
    (fun k _=>modeMajor_summable a A k)
  exact fun k n x _=>modeMajor_bound a k n x

theorem modeSeries_iteratedFDeriv (a : Wave→ℂ)
    (A : ∀ k : ℕ, Summable (fun n=>weight n^k*‖a n‖)) (k : ℕ) (x : Plane) :
    iteratedFDeriv ℝ k (modeSeries a) x =
      ∑' n, iteratedFDeriv ℝ k (fun y=>a n • mode n y) x := by
  unfold modeSeries
  exact iteratedFDeriv_tsum_apply (N:=⊤) (v:=modeMajor a)
    (fun n=>(mode_smooth n).const_smul (a n))
    (fun j _=>modeMajor_summable a A j) (fun j n y _=>modeMajor_bound a j n y)
    (by simp) x

theorem modeSeries_periodic (a : Wave→ℂ) : LatticePeriodic (modeSeries a) := by
  intro k x
  unfold modeSeries
  congr 1
  funext n
  unfold mode
  rw [wrap_add_lattice]

def axisVector (i : Fin 2) : Plane := Pi.single i 1

def directionalEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin 2) :
    (Plane [×2]→L[ℝ] E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun T => T (fun _ => axisVector i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ j : Fin 2, ‖(fun _ : Fin 2 => axisVector i) j‖)
    (fun T=>by rw [mul_comm]; exact T.le_opNorm _)

def laplaceRead {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Plane) :
    (Plane [×2]→L[ℝ] E) →L[ℝ] E :=
  (L 0^2)⁻¹ • directionalEval 0 + (L 1^2)⁻¹ • directionalEval 1

def rectangularLap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Plane) (F : Plane → E) (x : Plane) : E :=
  laplaceRead L (iteratedFDeriv ℝ 2 F x)

theorem directionalEval_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (T : Plane [×2]→L[ℝ] E) :
    directionalEval i T = T (fun _ => axisVector i) := rfl

theorem directionalEval_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Plane→E) (H : ContDiff ℝ 2 F) (i : Fin 2) (x : Plane) :
    directionalEval i (iteratedFDeriv ℝ 2 F x) = axisPartial (axisPartial F i) i x := by
  let B := ContinuousLinearMap.apply ℝ E (axisVector i)
  have H' : ContDiff ℝ 1 (fderiv ℝ F) := H.fderiv_right (by norm_num)
  have HD := (H'.differentiable (by norm_num) x).hasFDerivAt
  have V := (B.hasFDerivAt.comp x HD).fderiv
  change fderiv ℝ (axisPartial F i) x = B.comp (fderiv ℝ (fderiv ℝ F) x) at V
  rw [directionalEval_apply,iteratedFDeriv_succ_apply_right,iteratedFDeriv_one_apply,axisPartial,V]
  rfl

theorem rectangularLap_eq_partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Plane) (F : Plane→E) (H : ContDiff ℝ 2 F) (x : Plane) :
    rectangularLap L F x = (L 0^2)⁻¹ • axisPartial (axisPartial F 0) 0 x +
      (L 1^2)⁻¹ • axisPartial (axisPartial F 1) 1 x := by
  unfold rectangularLap laplaceRead
  change (L 0^2)⁻¹ • directionalEval 0 (iteratedFDeriv ℝ 2 F x) +
    (L 1^2)⁻¹ • directionalEval 1 (iteratedFDeriv ℝ 2 F x) = _
  rw [directionalEval_iteratedFDeriv F H,directionalEval_iteratedFDeriv F H]

private theorem term_second_mode (a : ℂ) (n : Wave) (i : Fin 2) (x : Plane) :
    directionalEval i (iteratedFDeriv ℝ 2 (fun y=>a • mode n y) x) =
      -((directionalPhase n i)^2) • (a • mode n x) := by
  rw [directionalEval_apply,iteratedFDeriv_const_smul_apply'
    ((mode_smooth n).of_le (by simp : (2:ℕ∞ω)≤∞)).contDiffAt]
  change a • (iteratedFDeriv ℝ 2 (mode n) x (fun _=>axisVector i))=_
  rw [mode_iteratedFDeriv_on_directions]
  simp only [Finset.prod_const,Finset.card_fin,axisVector,phase_axis,Complex.real_smul,smul_eq_mul,
    directionalPhase,Complex.ofReal_neg,pow_two,Complex.I_mul_I]
  ring

theorem rectangularLap_mode (L : Plane) (a : ℂ) (n : Wave) (x : Plane) :
    rectangularLap L (fun y => a • mode n y) x = -(modeEnergy L n:ℂ)*(a • mode n x) := by
  unfold rectangularLap laplaceRead
  change (L 0^2)⁻¹ • directionalEval 0 (iteratedFDeriv ℝ 2 (fun y=>a • mode n y) x) +
    (L 1^2)⁻¹ • directionalEval 1 (iteratedFDeriv ℝ 2 (fun y=>a • mode n y) x) = _
  rw [term_second_mode,term_second_mode]
  simp only [Complex.real_smul,smul_eq_mul,modeEnergy,Complex.ofReal_inv,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_div]
  rw [div_pow,div_pow]
  simp only [div_eq_mul_inv]
  ring

theorem rectangularLap_modeSeries (a : Wave→ℂ)
    (A : ∀ k : ℕ, Summable (fun n=>weight n^k*‖a n‖)) (L : Plane) (x : Plane) :
    rectangularLap L (modeSeries a) x = ∑' n, rectangularLap L (fun y=>a n • mode n y) x := by
  unfold rectangularLap
  rw [modeSeries_iteratedFDeriv a A]
  exact (laplaceRead (E:=ℂ) L).map_tsum
    (.of_norm_bounded (modeMajor_summable a A 2) (fun n=>modeMajor_bound a 2 n x))

/-- The genuine Mathlib Hilbert-basis reconstruction from the
summable coefficients of the independently given measured source. -/
theorem source_fourier_reconstruction (F : Plane→ℂ) (P : LatticePeriodic F)
    (H : ContDiff ℝ ∞ F) (x : Plane) :
    HasSum (fun n=>sourceCoeff F n • mode n x) (F x) := by
  let f : C(Torus,ℂ) := ⟨descend F,continuous_descend F P H.continuous⟩
  have A : Summable (UnitAddTorus.mFourierCoeff f) := by
    apply Summable.of_norm
    change Summable (fun n=>‖UnitAddTorus.mFourierCoeff (descend F) n‖)
    simpa only [pow_zero,one_mul] using actual_fourier_weighted_summable F P H 0
  have K := UnitAddTorus.hasSum_mFourier_series_apply_of_summable A (wrap x)
  change HasSum (fun n=>sourceCoeff F n • mode n x) (descend F (wrap x)) at K
  rwa [descend_wrap F P] at K

theorem actual_complex_poisson_solution (F : Plane→ℂ) (P : LatticePeriodic F)
    (H : ContDiff ℝ ∞ F) (L : Plane) (Lpos : ∀ i,0<L i) (Z : sourceCoeff F 0=0) :
    let U := modeSeries (poissonCoeff F L)
    LatticePeriodic U ∧ ContDiff ℝ ∞ U ∧ ∀ x, rectangularLap L U x=F x := by
  intro U
  have A := poissonCoeff_summable F P H L Lpos
  refine ⟨modeSeries_periodic _,modeSeries_smooth _ A,fun x=>?_⟩
  change rectangularLap L (modeSeries (poissonCoeff F L)) x = F x
  rw [rectangularLap_modeSeries _ A]
  have J (n : Wave) : rectangularLap L (fun y=>poissonCoeff F L n • mode n y) x =
      sourceCoeff F n • mode n x := by
    rw [rectangularLap_mode]
    simp only [smul_eq_mul]
    rw [←mul_assoc,poissonCoeff_mode_inversion F L Lpos Z]
  simp_rw [J]
  exact (source_fourier_reconstruction F P H x).tsum_eq

theorem rectangularLap_re (L : Plane) (F : Plane→ℂ) (H : ContDiff ℝ 2 F) (x : Plane) :
    rectangularLap L (fun y=>(F y).re) x = (rectangularLap L F x).re := by
  have E := Complex.reCLM.iteratedFDeriv_comp_left H.contDiffAt (le_refl (2:ℕ∞ω))
    (i:=2) (x:=x)
  change iteratedFDeriv ℝ 2 (fun y=>(F y).re) x = _ at E
  unfold rectangularLap laplaceRead
  rw [E]
  let A := iteratedFDeriv ℝ 2 F x (fun _=>axisVector 0)
  let B := iteratedFDeriv ℝ 2 F x (fun _=>axisVector 1)
  change (L 0^2)⁻¹ • Complex.reCLM A + (L 1^2)⁻¹ • Complex.reCLM B =
    Complex.reCLM ((L 0^2)⁻¹ • A + (L 1^2)⁻¹ • B)
  rw [map_add,map_smul,map_smul]

/-- The normalized rectangular torus has a genuine real C∞ solution
for each real spatial source with the literal zero physical mean.
The conclusion retains exact partial derivatives and original sign. -/
theorem actual_real_rectangular_poisson_solution (F : Plane→ℝ)
    (P : LatticePeriodic F) (H : ContDiff ℝ ∞ F) (L : Plane) (Lpos : ∀ i,0<L i)
    (Z : (∫ x in unitSquare,F x)=0) :
    ∃ U : Plane→ℝ, LatticePeriodic U ∧ ContDiff ℝ ∞ U ∧
      ∀ x, rectangularLap L U x=F x := by
  have V : sourceCoeff (complexify F) 0=0 := by
    unfold sourceCoeff
    rw [coeff_zero_complexify,meanReal_eq_unitSquare F P,Z,Complex.ofReal_zero]
  let U := modeSeries (poissonCoeff (complexify F) L)
  obtain ⟨UP,UH,UE⟩ := actual_complex_poisson_solution (complexify F)
    (complexify_periodic F P) (complexify_smooth F H) L Lpos V
  refine ⟨fun x=>(U x).re,fun k x=>congrArg Complex.re (UP k x),Complex.reCLM.contDiff.comp UH,fun x=>?_⟩
  rw [rectangularLap_re L U (UH.of_le (by simp)),UE]
  exact Complex.ofReal_re (F x)

#print axioms modeSeries_smooth
#print axioms modeSeries_iteratedFDeriv
#print axioms rectangularLap_eq_partials
#print axioms rectangularLap_mode
#print axioms source_fourier_reconstruction
#print axioms actual_complex_poisson_solution
#print axioms actual_real_rectangular_poisson_solution

end
end SAQG.Gravity.Section27Fourier
