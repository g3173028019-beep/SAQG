import Dynamics.RingKineticAnti
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The rigid one-mass branch in len:axial and len:images, before
the weak-load limit. There is still an actual measured affine
rank-one load and four distinct signed populations. Only the
dimension-one support makes its lone squared mass (m^2+c). -/
noncomputable section
open MeasureTheory Matrix NormedSpace Set Filter SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]

omit [DecidableEq ι] in
theorem singleSpectralColumn_sq (S : SpectralPort ι) :
    spectralColumn S (default:ι)^2=1 := by
  simpa only [Finset.univ_unique,Finset.sum_singleton] using spectralColumn_unit S

theorem singleLoadedSquaredMass (S : SpectralPort ι) (c : ℝ) :
    loadedSquaredMass S c = diagonal (fun _ => S.mass (default:ι)^2+c) := by
  ext i j
  rw [Subsingleton.elim i default,Subsingleton.elim j default]
  unfold loadedSquaredMass
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply_eq,Matrix.vecMulVec_apply,
    smul_eq_mul,← pow_two,singleSpectralColumn_sq,mul_one]

private theorem singleLoadedExp (S : SpectralPort ι) (t c : ℝ) :
    exp ((-t) • loadedSquaredMass S c) =
      diagonal (fun _ => Real.exp (-t*(S.mass (default:ι)^2+c))) := by
  rw [singleLoadedSquaredMass,← Matrix.diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext i
  simp only [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,← Real.exp_eq_exp_ℝ]

theorem singleLoadedHeatTrace (S : SpectralPort ι) (t c : ℝ) :
    loadedHeatTrace S t c = Real.exp (-t*(S.mass (default:ι)^2+c)) := by
  rw [loadedHeatTrace,singleLoadedExp,Matrix.trace_diagonal]
  simp only [Finset.univ_unique,Finset.sum_singleton]

theorem singleLoadedHeatPort (S : SpectralPort ι) (t c : ℝ) :
    loadedHeatPortTest S t c = Real.exp (-t*(S.mass (default:ι)^2+c)) := by
  rw [loadedHeatPortTest,singleLoadedExp]
  unfold dotProduct
  rw [Finset.univ_unique,Finset.sum_singleton,Matrix.mulVec_diagonal]
  change spectralColumn S (default:ι) *
    (Real.exp (-t*(S.mass (default:ι)^2+c))*spectralColumn S (default:ι)) = _
  rw [show spectralColumn S (default:ι) *
        (Real.exp (-t*(S.mass (default:ι)^2+c))*spectralColumn S (default:ι)) =
      spectralColumn S (default:ι)^2*Real.exp (-t*(S.mass (default:ι)^2+c)) by ring,
    singleSpectralColumn_sq,one_mul]

theorem singleLoadedHeatResponse (S : SpectralPort ι) (t c : ℝ) :
    loadedHeatResponse S t c = Real.exp (-t*(S.mass (default:ι)^2+c)) := by
  unfold loadedHeatResponse
  simp_rw [singleLoadedHeatPort,← Real.exp_add]
  have H (u : ℝ) : -((1-u)*t)*(S.mass (default:ι)^2+c) + -(u*t)*(S.mass (default:ι)^2+c) =
      -t*(S.mass (default:ι)^2+c) := by ring
  simp only [H,intervalIntegral.integral_const,sub_zero,one_smul]

/-- The literal four comparisons factor, but only in the genuine
one-eigenmass branch, with x the fixed base load and a,b the two
physical squared-mass increments. -/
theorem singleLoadedHeatTrace4_factor (S : SpectralPort ι) (t x a b : ℝ) :
    loadedHeatTrace4 S t x a b =
      Real.exp (-t*(S.mass (default:ι)^2+x))*(1-Real.exp (-t*a))*(1-Real.exp (-t*b)) := by
  unfold loadedHeatTrace4
  simp only [singleLoadedHeatTrace]
  rw [show -t*(S.mass (default:ι)^2+(x+a+b)) =
    -t*(S.mass (default:ι)^2+x)+(-t*a+-t*b) by ring,
    show -t*(S.mass (default:ι)^2+(x+a)) =
    -t*(S.mass (default:ι)^2+x)+-t*a by ring,
    show -t*(S.mass (default:ι)^2+(x+b)) =
    -t*(S.mass (default:ι)^2+x)+-t*b by ring]
  simp only [Real.exp_add]
  ring

theorem singleAxialHeat_exposure (S : SpectralPort ι) (x a b t : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    axialHeat S x a b t =
      ∫ u in (0:ℝ)..a, ∫ v in (0:ℝ)..b, Real.exp (-t*(S.mass (default:ι)^2+(x+u+v))) := by
  have Hg : ∀ i, S.mass (default:ι)^2 ≤ S.mass i^2 := by
    intro i
    rw [Subsingleton.elim i default]
  rw [mixed_heat_trace_exposure S x a b _ t hx ha hb ht Hg]
  simp only [singleLoadedHeatResponse]

/-- At fixed t, the normalized genuine nonnegative rectangle is
within the first-order pointwise error (a+b)t of the base heat.
This follows on the full exposure rectangle, not from a guessed
effective intermediate mass or a commutation assumption. -/
theorem singleAxialHeat_weak_error (S : SpectralPort ι) (x a b t : ℝ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    let E := Real.exp (-t*(S.mass (default:ι)^2+x))
    0 ≤ E-axialHeat S x a b t/(a*b) ∧
      E-axialHeat S x a b t/(a*b) ≤ (a+b)*t*E := by
  intro E
  let H := fun u v : ℝ => Real.exp (-t*(S.mass (default:ι)^2+(x+u+v)))
  let D := fun u v : ℝ => E-H u v
  let B := (a+b)*t*E
  have hH : Continuous (Function.uncurry H) := by unfold H Function.uncurry; fun_prop
  have hD : Continuous (Function.uncurry D) := continuous_const.sub hH
  have hd (u v : ℝ) (hu : u ∈ Icc 0 a) (hv : v ∈ Icc 0 b) :
      0 ≤ D u v ∧ D u v ≤ B := by
    have hT : 0 ≤ t*(u+v) := mul_nonneg ht (add_nonneg hu.1 hv.1)
    have hR : t*(u+v) ≤ t*(a+b) := mul_le_mul_of_nonneg_left (add_le_add hu.2 hv.2) ht
    have he : H u v = E*Real.exp (-(t*(u+v))) := by
      unfold H E
      rw [← Real.exp_add]
      congr 1
      ring
    have H1 : Real.exp (-(t*(u+v))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hT)
    have H2 : 1-Real.exp (-(t*(u+v))) ≤ t*(u+v) := by
      linarith [Real.add_one_le_exp (-(t*(u+v)))]
    unfold D B
    rw [he,← mul_one_sub]
    exact ⟨mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 H1),
      by rw [mul_comm (a+b) t,mul_comm E]; exact mul_le_mul_of_nonneg_right (H2.trans hR) (Real.exp_pos _).le⟩
  have ih (u : ℝ) : IntervalIntegrable (H u) volume 0 b :=
    (hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 b
  have id' (u : ℝ) : IntervalIntegrable (D u) volume 0 b :=
    (hD.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 b
  have cH : Continuous (fun u => ∫ v in (0:ℝ)..b, H u v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hH 0 b
  have cD : Continuous (fun u => ∫ v in (0:ℝ)..b, D u v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hD 0 b
  have h0 (u : ℝ) (hu : u ∈ Icc 0 a) : 0 ≤ ∫ v in (0:ℝ)..b, D u v :=
    intervalIntegral.integral_nonneg hb.le (fun v hv => (hd u v hu hv).1)
  have h1 (u : ℝ) (hu : u ∈ Icc 0 a) : (∫ v in (0:ℝ)..b, D u v) ≤ b*B := by
    have h := intervalIntegral.integral_mono_on hb.le (id' u)
      (continuous_const.intervalIntegrable 0 b) (fun v hv => (hd u v hu hv).2)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using h
  have AB0 := intervalIntegral.integral_nonneg (μ:=volume) ha.le h0
  have AB1 := intervalIntegral.integral_mono_on (μ:=volume) ha.le (cD.intervalIntegrable 0 a)
    (continuous_const.intervalIntegrable 0 a) h1
  have hEq : (∫ u in (0:ℝ)..a, ∫ v in (0:ℝ)..b, D u v) =
      a*b*E-axialHeat S x a b t := by
    have hI (u : ℝ) : (∫ v in (0:ℝ)..b, D u v) = b*E-(∫ v in (0:ℝ)..b, H u v) := by
      unfold D
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 b) (ih u),
        intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    simp_rw [hI]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 a) (cH.intervalIntegrable 0 a),
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,singleAxialHeat_exposure S x a b t hx ha.le hb.le ht]
    unfold H
    ring
  rw [hEq] at AB0 AB1
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at AB1
  have hab := mul_pos ha hb
  have hF : E-axialHeat S x a b t/(a*b) = (a*b*E-axialHeat S x a b t)/(a*b) := by
    field_simp [hab.ne']
  rw [hF]
  refine ⟨div_nonneg AB0 hab.le,(div_le_iff₀ hab).2 ?_⟩
  convert AB1 using 1 <;> ring

#print axioms singleLoadedSquaredMass
#print axioms singleLoadedHeatTrace4_factor
#print axioms singleAxialHeat_weak_error
end SAQG.Full.Dynamics
