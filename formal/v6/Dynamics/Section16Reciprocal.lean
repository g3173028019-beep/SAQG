import Dynamics.OrderVisible
import Dynamics.Guide
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! §16 pole:order: strict variance at every nonnegative common shift,
and the original pointwise integrand ordering, with no §20 Schur
positivity or unequal-constituent rule. -/
namespace SAQG.Full.Dynamics.Section16Reciprocal
open SAQG.Quantum Set MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 950000

variable {ι : Type*} [Fintype ι]

def inverseGap (S : SpectralPort ι) (i : ι) (l : ℝ) := (l+S.mass i^2)⁻¹
def moment (S : SpectralPort ι) (n : ℕ) (l : ℝ) := ∑ i, S.w i*(inverseGap S i l)^n
def inversePort (S : SpectralPort ι) (l : ℝ) := (moment S 1 l)⁻¹

theorem inversePort_literal (S : SpectralPort ι) (l : ℝ) (hl : 0≤l) :
    inversePort S l=(S.T l)⁻¹ := by
  rw [S.exact_positive_decomposition l hl]
  simp only [inversePort,moment,pow_one,inverseGap,div_eq_mul_inv]

theorem moment_one_pos (S : SpectralPort ι) (l : ℝ) (hl : 0≤l) : 0<moment S 1 l := by
  have hPos : ∃ i, 0<S.w i := by
    by_contra! hn
    have hz (i : ι) : S.w i=0 := le_antisymm (hn i) (S.w_nonneg i)
    have h := S.w_unit
    simp only [hz,Finset.sum_const_zero] at h
    exact zero_ne_one h
  obtain ⟨i,hi⟩ := hPos
  have hInv (j : ι) : 0 < inverseGap S j l := by
    unfold inverseGap
    have := S.positive j
    positivity
  exact Finset.sum_pos' (fun j _=>mul_nonneg (S.w_nonneg j) (pow_nonneg (hInv j).le _))
    ⟨i,Finset.mem_univ _,mul_pos hi (pow_pos (hInv i) _)⟩

theorem strict_variance_all_shift (S : SpectralPort ι) (l : ℝ)
    (hspread : baseVisibleSpread S) : (moment S 1 l)^2<moment S 2 l := by
  let r := fun i => inverseGap S i l
  let A := moment S 1 l
  let p := S.w
  obtain ⟨i,j,hi,hj,hij⟩ := hspread
  have hn : r i≠r j := by
    intro h
    exact hij (add_left_cancel (inv_injective h))
  have hsome : ∃ k, 0<p k ∧ r k≠A := by
    by_cases H : r i=A
    · exact ⟨j,hj,fun E => hn (H.trans E.symm)⟩
    · exact ⟨i,hi,H⟩
  obtain ⟨k,hk,hk'⟩ := hsome
  have hpos : 0<∑ i, p i*(r i-A)^2 :=
    Finset.sum_pos' (fun i _=>mul_nonneg (S.w_nonneg i) (sq_nonneg _))
      ⟨k,Finset.mem_univ _,mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hk'))⟩
  have he : (∑ i, p i*(r i-A)^2)=moment S 2 l-A^2 := by
    have ht : (∑ i, p i*(r i-A)^2) =
        ∑ i, (p i*r i^2-2*A*(p i*r i)+A^2*p i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [ht,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
    have hA : (∑ i, p i*r i)=A := by simp only [A,moment,pow_one]; rfl
    have hP : (∑ i, p i)=1 := S.w_unit
    have hM : (∑ i, p i*r i^2)=moment S 2 l := rfl
    rw [hA,hP,hM]
    ring
  rw [he] at hpos
  linarith

theorem inverse_port_derivative (S : SpectralPort ι) (l : ℝ) (hl : 0≤l) :
    HasDerivAt (inversePort S) (moment S 2 l/(moment S 1 l)^2) l := by
  have h (i : ι) : HasDerivAt (fun x=>S.w i*inverseGap S i x)
      (-(S.w i*(inverseGap S i l)^2)) l := by
    have hp : 0<l+S.mass i^2 := by have := S.positive i; positivity
    have H := (((hasDerivAt_id l).add_const (S.mass i^2)).inv hp.ne').const_mul (S.w i)
    convert H using 1
    · rfl
    · simp only [inverseGap,id_eq,inv_pow]
      ring
  have H := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => h i)
  have H1 : HasDerivAt (moment S 1) (-moment S 2 l) l := by
    have hFun : moment S 1 = (fun x=>∑ i, S.w i*inverseGap S i x) := by
      funext x
      simp only [moment,pow_one]
    rw [hFun]
    simpa only [moment,Finset.sum_neg_distrib] using H
  have hInv := H1.inv (moment_one_pos S l hl).ne'
  change HasDerivAt (inversePort S) (-(-moment S 2 l)/(moment S 1 l)^2) l at hInv
  simpa only [neg_neg] using hInv

theorem inverse_port_strict_increment (S : SpectralPort ι) (hspread : baseVisibleSpread S)
    (l t : ℝ) (hl : 0≤l) (ht : 0<t) :
    inversePort S l+t < inversePort S (l+t) := by
  have hD : DifferentiableOn ℝ (fun l => inversePort S l-l) (Ici (0:ℝ)) :=
    fun l hl=>((inverse_port_derivative S l hl).sub (hasDerivAt_id l)).differentiableAt.differentiableWithinAt
  have hh : StrictMonoOn (fun l=>inversePort S l-l) (Ici (0:ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hD.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0≤x := (mem_Ioi.1 hx).le
    have H := (inverse_port_derivative S x hx0).sub (hasDerivAt_id x)
    change HasDerivAt (fun t : ℝ=>inversePort S t-t) _ x at H
    rw [H.deriv]
    apply sub_pos.mpr
    exact (one_lt_div (pow_pos (moment_one_pos S x hx0) 2)).2
      (strict_variance_all_shift S x hspread)
  have hx : l+t∈Ici (0:ℝ) := mem_Ici.2 (add_nonneg hl ht.le)
  have H := hh (show l∈Ici (0:ℝ) from hl) hx (lt_add_of_pos_right l ht)
  dsimp only at H
  linarith only [H]

def g (a b w : ℝ) : ℝ := Real.log (((w+a)*(w+b))/(w*(w+a+b)))

theorem g_literal_positive_argument (a b w : ℝ) (ha : 0<a) (hb : 0<b) (hw : 0<w) :
    ((w+a)*(w+b))/(w*(w+a+b))=1+a*b/(w*(w+a+b)) := by
  field_simp [(show 0<w*(w+a+b) by positivity).ne']
  ring

theorem g_positive (a b w : ℝ) (ha : 0<a) (hb : 0<b) (hw : 0<w) : 0<g a b w := by
  unfold g
  rw [g_literal_positive_argument a b w ha hb hw]
  exact Real.log_pos (lt_add_of_pos_right 1 (by positivity))

theorem g_strict_decreasing (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    StrictAntiOn (g a b) (Ioi (0:ℝ)) := by
  intro w hw v hv h
  unfold g
  rw [g_literal_positive_argument a b w ha hb (mem_Ioi.1 hw),
    g_literal_positive_argument a b v ha hb (mem_Ioi.1 hv)]
  apply Real.log_lt_log (by have : 0<v := hv; positivity)
  have hw' : 0<w := hw
  have hv' : 0<v := hv
  have hD : w*(w+a+b)<v*(v+a+b) :=
    mul_lt_mul h (show w+a+b≤v+a+b by linarith) (show 0<w+a+b by linarith) hv'.le
  rw [add_comm 1 (a*b/(v*(v+a+b))),add_comm 1 (a*b/(w*(w+a+b)))]
  exact add_lt_add_left (div_lt_div_of_pos_left (mul_pos ha hb)
    (show 0<w*(w+a+b) by positivity) hD) 1

theorem literal_pole_compliance_integrand_order (S : SpectralPort ι)
    (hspread : baseVisibleSpread S) (x a b l t : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hl : 0≤l) (ht : 0<t) :
    0<g a b (x+inversePort S (l+t)) ∧
    g a b (x+inversePort S (l+t))<g a b (x+t+inversePort S l) ∧
    g a b (x+t+inversePort S l)<g a b (x+inversePort S l) := by
  have hI (u : ℝ) (hu : 0≤u) : 0 < inversePort S u := inv_pos.2 (moment_one_pos S u hu)
  have hp : 0<x+inversePort S (l+t) := add_pos_of_nonneg_of_pos hx (hI _ (by linarith))
  have hc : 0<x+t+inversePort S l := add_pos_of_nonneg_of_pos (by linarith) (hI _ hl)
  have h0 : 0<x+inversePort S l := add_pos_of_nonneg_of_pos hx (hI _ hl)
  refine ⟨g_positive a b _ ha hb hp,?_,?_⟩
  · apply g_strict_decreasing a b ha hb hc hp
    calc
      x+t+inversePort S l = inversePort S l+t+x := by ring
      _ < inversePort S (l+t)+x :=
        add_lt_add_left (inverse_port_strict_increment S hspread l t hl ht) x
      _ = x+inversePort S (l+t) := add_comm _ _
  · apply g_strict_decreasing a b ha hb h0 hc
    calc
      x+inversePort S l < (x+inversePort S l)+t := lt_add_of_pos_right _ ht
      _ = x+t+inversePort S l := by ring

def lowerLipStrength (s y : ℝ) : ℝ :=
  if 4*y<s then (Real.sqrt (1-4*y/s))⁻¹ else 0

/-- Static compliance spreads the same contact into the literal positive
guide measure; all exposed gaps are at least y₀+x. There is no signal
under that edge, independently of the pole trace's true first opening. -/
theorem compliance_no_absorption_below_its_edge (S : SpectralPort ι)
    (x a b δ s : ℝ) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (hs : s≤4*((S.T 0)⁻¹+x)) :
    (∫ r, ∫ y, lowerLipStrength s (y+x+r.1+r.2)
        ∂(guideCDF S.dynamics δ hd (S.dynamics_gap δ hg)).measure
      ∂exposureMeasure a b)=0 := by
  let ν := (guideCDF S.dynamics δ hd (S.dynamics_gap δ hg)).measure
  have h0 : ∀ᵐ y ∂ν, (S.T 0)⁻¹≤y := by
    rw [show (S.T 0)⁻¹=guideF S.dynamics 0 by
      rw [guideF_matches S.dynamics 0 le_rfl,S.dynamics_T],ae_iff]
    change ν (Ici (guideF S.dynamics 0))ᶜ=0
    rw [compl_Ici]
    exact guide_measure_open_below S.dynamics δ hd (S.dynamics_gap δ hg)
  calc
    _ = ∫ _r : ℝ×ℝ, (0:ℝ) ∂exposureMeasure a b := by
      apply integral_congr_ae
      filter_upwards [exposure_support_inner a b] with r hr
      change (∫ y, lowerLipStrength s (y+x+r.1+r.2) ∂ν)=0
      rw [← (integral_zero (μ:=ν) (G:=ℝ))]
      apply integral_congr_ae
      filter_upwards [h0] with y hy
      have h : s≤4*(y+x+r.1+r.2) := by linarith [hr.1.1,hr.2.1]
      simp [lowerLipStrength,not_lt_of_ge h]
    _ = _ := by simp

#print axioms strict_variance_all_shift
#print axioms inverse_port_derivative
#print axioms inverse_port_strict_increment
#print axioms literal_pole_compliance_integrand_order
#print axioms compliance_no_absorption_below_its_edge
end
end SAQG.Full.Dynamics.Section16Reciprocal
