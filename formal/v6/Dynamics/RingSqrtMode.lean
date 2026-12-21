import Dynamics.RingSqrtScalar
import Dynamics.RingTraceExposure

/-! Actual signed massive square-root mode (len:energy) equals its
positive proper-time integrand. Cancellation is done for the finite
matrix traces, not by assigning values to divergent population sums. -/
noncomputable section
open MeasureTheory Matrix Set Filter NormedSpace SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def loadedSqrtTrace (S : SpectralPort ι) (k c : ℝ) : ℝ :=
  Matrix.trace (cfc Real.sqrt (k^2 • (1 : Matrix ι ι ℝ) + loadedSquaredMass S c))

private theorem loaded_cfc_trace (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (f : ℝ → ℝ) :
    Matrix.trace (cfc f (loadedSquaredMass S c)) = ∑ i, f ((loadedPort S c hc).mass i) := by
  let h := (loaded_posDef S c hc).isHermitian
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have H : cfc f (loadedSquaredMass S c) =
      U * diagonal (fun i => f ((loadedPort S c hc).mass i)) * Uᵀ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id]
    change U * diagonal (fun i => f ((loadedPort S c hc).mass i)) * star U = _
    rw [transpose_star_real]
  have hU : Uᵀ*U = 1 := by
    rw [transpose_star_real]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  rw [H,trace_mul_cycle,hU,one_mul,trace_diagonal]

theorem loadedSqrtTrace_spectrum (S : SpectralPort ι) (k c : ℝ) (hc : 0 ≤ c) :
    loadedSqrtTrace S k c = ∑ i, Real.sqrt (k^2+(loadedPort S c hc).mass i) := by
  have hd := (loaded_posDef S c hc).isHermitian.isSelfAdjoint
  have hshift :
    cfc (fun q : ℝ => k^2+q) (loadedSquaredMass S c) =
      k^2 • (1 : Matrix ι ι ℝ)+loadedSquaredMass S c := by
    change cfc (fun q : ℝ => k^2+id q) (loadedSquaredMass S c) = _
    rw [cfc_const_add (k^2) id (loadedSquaredMass S c) (by fun_prop) hd,
      cfc_id ℝ _ hd,Algebra.algebraMap_eq_smul_one]
  unfold loadedSqrtTrace
  rw [← hshift,← cfc_comp' Real.sqrt (fun q => k^2+q) (loadedSquaredMass S c) (by fun_prop) (by fun_prop) hd]
  exact loaded_cfc_trace S c hc _

theorem loadedHeatTrace_spectrum (S : SpectralPort ι) (t c : ℝ) (hc : 0 ≤ c) :
    loadedHeatTrace S t c = ∑ i, Real.exp (-t*(loadedPort S c hc).mass i) := by
  have hd := (loaded_posDef S c hc).isHermitian.isSelfAdjoint
  unfold loadedHeatTrace
  rw [← CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.all (-t)).smul hd),
    ← cfc_comp_const_mul (-t) Real.exp (loadedSquaredMass S c) (by fun_prop) hd]
  exact loaded_cfc_trace S c hc _

def loadedSqrtDefect (S : SpectralPort ι) (k c : ℝ) (hc : 0 ≤ c) (t : ℝ) : ℝ :=
  ∑ i, sqrtLaplaceBody (k^2+(loadedPort S c hc).mass i) t

theorem loadedSqrtDefect_integrable (S : SpectralPort ι) (k c : ℝ) (hc : 0 ≤ c) :
    Integrable (loadedSqrtDefect S k c hc) ringTime := by
  unfold loadedSqrtDefect
  exact integrable_finsetSum _ (fun i _ => sqrtLaplace_integrable _
    (add_pos_of_nonneg_of_pos (sq_nonneg k) ((loadedPort S c hc).positive i)))

theorem loadedSqrtDefect_integral (S : SpectralPort ι) (k c : ℝ) (hc : 0 ≤ c) :
    (∫ t, loadedSqrtDefect S k c hc t ∂ringTime) =
      2*Real.sqrt Real.pi*loadedSqrtTrace S k c := by
  unfold loadedSqrtDefect
  rw [integral_finsetSum _ (fun i _ => sqrtLaplace_integrable _
      (add_pos_of_nonneg_of_pos (sq_nonneg k) ((loadedPort S c hc).positive i))),
    loadedSqrtTrace_spectrum S k c hc,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => sqrtLaplace_integral _
    (add_pos_of_nonneg_of_pos (sq_nonneg k) ((loadedPort S c hc).positive i)))

theorem loadedSqrtDefect_split (S : SpectralPort ι) (k c : ℝ) (hc : 0 ≤ c) (t : ℝ) :
    loadedSqrtDefect S k c hc t =
      t^(-(3/2):ℝ)*((Fintype.card ι:ℝ)-Real.exp (-t*k^2)*loadedHeatTrace S t c) := by
  unfold loadedSqrtDefect sqrtLaplaceBody
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    loadedHeatTrace_spectrum S t c hc,Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [show -(k^2+(loadedPort S c hc).mass i)*t =
    -t*k^2+-t*(loadedPort S c hc).mass i by ring,Real.exp_add]

/-- Original signed mode rest-work from the four actual matrix traces. -/
def axialSqrtMode (S : SpectralPort ι) (x a b k : ℝ) : ℝ :=
  -(1/2)*(loadedSqrtTrace S k x+loadedSqrtTrace S k (x+a+b)-
    loadedSqrtTrace S k (x+a)-loadedSqrtTrace S k (x+b))

def axialModeBody (S : SpectralPort ι) (x a b k t : ℝ) : ℝ :=
  Real.sqrt t*axialHeat S x a b t*Real.exp (-t*k^2)

theorem axialSqrtMode_heat (S : SpectralPort ι) (x a b k δ : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : ∀ i, δ ≤ S.mass i^2) :
    axialSqrtMode S x a b k =
      (4*Real.sqrt Real.pi)⁻¹ * ∫ t, axialModeBody S x a b k t ∂ringTime := by
  have hxa : 0 ≤ x+a := add_nonneg hx ha
  have hxb : 0 ≤ x+b := add_nonneg hx hb
  have hxab : 0 ≤ x+a+b := add_nonneg hxa hb
  let F : ℝ → ℝ := loadedSqrtDefect S k x hx + loadedSqrtDefect S k (x+a+b) hxab -
      loadedSqrtDefect S k (x+a) hxa - loadedSqrtDefect S k (x+b) hxb
  have h1 := loadedSqrtDefect_integrable S k x hx
  have h2 := loadedSqrtDefect_integrable S k (x+a+b) hxab
  have h3 := loadedSqrtDefect_integrable S k (x+a) hxa
  have h4 := loadedSqrtDefect_integrable S k (x+b) hxb
  have hInt : (∫ t, F t ∂ringTime) = (-4*Real.sqrt Real.pi)*axialSqrtMode S x a b k := by
    unfold F axialSqrtMode
    rw [integral_sub' ((h1.add h2).sub h3) h4,integral_sub' (h1.add h2) h3,integral_add' h1 h2]
    simp_rw [loadedSqrtDefect_integral]
    ring
  have he : F =ᵐ[ringTime] fun t => -axialModeBody S x a b k t := by
    filter_upwards [ringTime_ae] with t ht
    unfold F
    simp only [Pi.add_apply,Pi.sub_apply,loadedSqrtDefect_split]
    have halg :
        t^(-(3/2):ℝ)*((Fintype.card ι:ℝ)-Real.exp (-t*k^2)*loadedHeatTrace S t x) +
        t^(-(3/2):ℝ)*((Fintype.card ι:ℝ)-Real.exp (-t*k^2)*loadedHeatTrace S t (x+a+b)) -
        t^(-(3/2):ℝ)*((Fintype.card ι:ℝ)-Real.exp (-t*k^2)*loadedHeatTrace S t (x+a)) -
        t^(-(3/2):ℝ)*((Fintype.card ι:ℝ)-Real.exp (-t*k^2)*loadedHeatTrace S t (x+b)) =
        -(t^(-(3/2):ℝ)*loadedHeatTrace4 S t x a b*Real.exp (-t*k^2)) := by
      unfold loadedHeatTrace4
      ring
    rw [halg,loadedHeatTrace4_eq_mixed_heat S x a b δ t hx ha hb ht.le hg]
    unfold axialModeBody
    rw [← mul_assoc,show t^(-(3/2):ℝ)*t^2 = Real.sqrt t by
      rw [← Real.rpow_natCast,← Real.rpow_add ht,Real.sqrt_eq_rpow]
      norm_num]
  have hI : (∫ t, F t ∂ringTime) = -(∫ t, axialModeBody S x a b k t ∂ringTime) := by
    rw [integral_congr_ae he,integral_neg]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hm : (∫ t, axialModeBody S x a b k t ∂ringTime) =
      (4*Real.sqrt Real.pi)*axialSqrtMode S x a b k := by linarith [hInt,hI]
  rw [hm,← mul_assoc,inv_mul_cancel₀ (mul_ne_zero (by norm_num) hpi),one_mul]

#print axioms axialSqrtMode_heat
end SAQG.Full.Dynamics
