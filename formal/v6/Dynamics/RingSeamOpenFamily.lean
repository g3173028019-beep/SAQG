import Dynamics.RingSeamOpenContinuity

/-! Open persistence for the exact seam operator, followed by the bridge
from the original nonzero load parameters. The uniform heat norm is a
sufficient neighborhood for actual positive gapped measured supports. -/
noncomputable section
open Set Filter MeasureTheory SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics
set_option maxHeartbeats 800000

theorem seam_nondegenerate_local_persistence (P₀ : PositiveRingHeat) (l₀ u₀ δ : ℝ)
    (hl₀ : 0 < l₀) (hd : 0 < δ)
    (hstat : deriv (seamLogDensity P₀ l₀) u₀ = 0)
    (hcurv : 0 < deriv (deriv (seamLogDensity P₀ l₀)) u₀) :
    ∃ a b ε : ℝ, a < u₀ ∧ u₀ < b ∧ 0 < ε ∧
      ∀ (P : PositiveRingHeat), seamHeatDistanceBound P P₀ δ ε →
        ∃ u ∈ Ioo a b, deriv (seamLogDensity P l₀) u = 0 ∧
          0 < deriv (deriv (seamLogDensity P l₀)) u ∧
          ∀ v ∈ Icc a b, v ≠ u → seamLogDensity P l₀ u < seamLogDensity P l₀ v := by
  let ℓ := seamLogLength l₀
  let J₀ := seamLogDensity P₀ l₀
  let V₀ := fun u => seamLogDifferential P₀ 1 (ℓ u)
  let C₀ := fun u => seamLogDifferential P₀ 2 (ℓ u)
  have hp (u : ℝ) : 0 < ℓ u := by unfold ℓ seamLogLength; positivity
  have hm : StrictMono ℓ := fun a b h => mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 h) hl₀
  have hℓ : Continuous ℓ := by unfold ℓ seamLogLength; fun_prop
  have hc₂ : Continuous C₀ := continuous_iff_continuousAt.2 fun u =>
    (seamLogDifferential_continuousAt P₀ 2 _ (hp u)).comp hℓ.continuousAt
  have hv₀ : deriv J₀ = V₀ := funext fun u => (seamLogDensity_hasDeriv P₀ l₀ u hl₀).deriv
  have hv₁ : ∀ u, HasDerivAt V₀ (C₀ u) u := fun u =>
    hv₀ ▸ seamLogDensity_hasSecondDeriv P₀ l₀ u hl₀
  have hs : V₀ u₀=0 := (congrFun hv₀ u₀).symm.trans hstat
  have hCpos : 0 < C₀ u₀ := by
    have he := (seamLogDensity_hasSecondDeriv P₀ l₀ u₀ hl₀).deriv
    rw [he] at hcurv
    exact hcurv
  let p := C₀ u₀/2
  have hpp : 0 < p := by unfold p; positivity
  have he : {u | p < C₀ u} ∈ 𝓝 u₀ :=
    hc₂.continuousAt (Ioi_mem_nhds (show p < C₀ u₀ by unfold p; linarith))
  obtain ⟨e,hepos,hball⟩ := Metric.mem_nhds_iff.1 he
  let a := u₀-e/2
  let b := u₀+e/2
  have ha : a < u₀ := by unfold a; linarith
  have hb : u₀ < b := by unfold b; linarith
  have hab : a < b := ha.trans hb
  have hC (u : ℝ) (hu : u ∈ Icc a b) : p < C₀ u := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have h1 := hu.1
    have h2 := hu.2
    dsimp only [a,b] at h1 h2
    constructor <;> linarith
  have hmono : StrictMonoOn V₀ (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun u _ => (hv₁ u).continuousAt.continuousWithinAt) ?_
    intro u hu
    rw [(hv₁ u).deriv]
    exact hpp.trans (hC u (interior_subset hu))
  have hVa : V₀ a < 0 := by
    have h := hmono ⟨le_rfl,hab.le⟩ ⟨ha.le,hb.le⟩ ha
    rwa [hs] at h
  have hVb : 0 < V₀ b := by
    have h := hmono ⟨ha.le,hb.le⟩ ⟨hab.le,le_rfl⟩ hb
    rwa [hs] at h
  let E := seamHeatStabilityConstant δ hd (ℓ a)
  have hE : 0 ≤ E := seamHeatStabilityConstant_nonneg δ hd _
  let q := min p (min (-V₀ a) (V₀ b))
  have hq : 0 < q := lt_min hpp (lt_min (by linarith) hVb)
  have hqp : q ≤ p := min_le_left _ _
  have hqa : q ≤ -V₀ a := (min_le_right _ _).trans (min_le_left _ _)
  have hqb : q ≤ V₀ b := (min_le_right _ _).trans (min_le_right _ _)
  let ε := q/(2*(E+1))
  have hε : 0 < ε := div_pos hq (by positivity)
  have hεC : ε*E < q := by
    unfold ε
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (show 0 < 2*(E+1) by positivity)).2
    nlinarith [mul_nonneg hq.le hE]
  refine ⟨a,b,ε,ha,hb,hε,?_⟩
  intro P hPQ
  let J := seamLogDensity P l₀
  let V := fun u => seamLogDifferential P 1 (ℓ u)
  let C := fun u => seamLogDifferential P 2 (ℓ u)
  have hV : ∀ u, HasDerivAt J (V u) u := fun u => seamLogDensity_hasDeriv P l₀ u hl₀
  have hJv : deriv J = V := funext (fun u => (hV u).deriv)
  have hC₂ : ∀ u, HasDerivAt V (C u) u := fun u =>
    hJv ▸ seamLogDensity_hasSecondDeriv P l₀ u hl₀
  have hclose (k u : ℝ) (hu : u ∈ Icc a b) :
      ‖seamLogDifferential P k (ℓ u)-seamLogDifferential P₀ k (ℓ u)‖ < q := by
    have hlen : ℓ a/2 < ℓ u := (half_lt_self (hp a)).trans_le (hm.monotone hu.1)
    exact (seamLogDifferential_perturbation P P₀ δ ε k (ℓ a) (ℓ u) hd hε.le
      (hp a) hlen hPQ).trans_lt hεC
  have hCv (u : ℝ) (hu : u ∈ Icc a b) : 0 < C u := by
    have h := hclose 2 u hu
    rw [Real.norm_eq_abs,abs_lt] at h
    exact (by linarith [h.1,hqp,hC u hu])
  have hDown : V a < 0 := by
    have h := hclose 1 a ⟨le_rfl,hab.le⟩
    rw [Real.norm_eq_abs,abs_lt] at h
    linarith [h.2,hqa]
  have hUp : 0 < V b := by
    have h := hclose 1 b ⟨hab.le,le_rfl⟩
    rw [Real.norm_eq_abs,abs_lt] at h
    linarith [h.1,hqb]
  have hct : Continuous V := continuous_iff_continuousAt.2 fun u => (hC₂ u).continuousAt
  obtain ⟨u,hu,h0⟩ := intermediate_value_Icc hab.le hct.continuousOn
    (show (0:ℝ) ∈ Icc (V a) (V b) from ⟨hDown.le,hUp.le⟩)
  have hu' : u ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩
    · intro h; rw [← h] at h0; linarith
    · intro h; rw [h] at h0; linarith
  have hmonoK : StrictMonoOn V (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hct.continuousOn
    intro v hv
    rw [(hC₂ v).deriv]
    exact hCv v (interior_subset hv)
  have hcJ : Continuous J := continuous_iff_continuousAt.2 fun u => (hV u).continuousAt
  have hAnti : StrictAntiOn J (Icc a u) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcJ.continuousOn
    intro v hv
    rw [interior_Icc] at hv
    rw [(hV v).deriv]
    exact (hmonoK ⟨hv.1.le,hv.2.le.trans hu.2⟩ hu hv.2).trans_le h0.le
  have hMono : StrictMonoOn J (Icc u b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcJ.continuousOn
    intro v hv
    rw [interior_Icc] at hv
    rw [(hV v).deriv]
    exact h0.symm.le.trans_lt (hmonoK hu ⟨hu.1.trans hv.1.le,hv.2.le⟩ hv.1)
  refine ⟨u,hu',(hV u).deriv.trans h0,?_,?_⟩
  · rw [hJv,(hC₂ u).deriv]
    exact hCv u hu
  · intro v hv hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · exact hAnti ⟨hv.1,hh.le⟩ ⟨hu.1,le_rfl⟩ hh
    · exact hMono ⟨le_rfl,hu.2⟩ ⟨hh.le,hv.2⟩ hh

def seamHeatScale (P : PositiveRingHeat) (c : ℝ) (hc : 0 < c) : PositiveRingHeat where
  H := fun t => c*P.H t
  measurable := measurable_const.mul P.measurable
  amplitude := c*P.amplitude
  gap := P.gap
  amplitude_pos := mul_pos hc P.amplitude_pos
  gap_pos := P.gap_pos
  bounds := by
    intro t ht
    exact ⟨mul_pos hc (P.bounds t ht).1, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (P.bounds t ht).2 hc.le⟩

theorem seamLogDensity_scale (P : PositiveRingHeat) (c l₀ u : ℝ) (hc : 0 < c) :
    seamLogDensity (seamHeatScale P c hc) l₀ u = c*seamLogDensity P l₀ u := by
  have h (w : ℤ) (l : ℝ) :
      ringImage (seamHeatScale P c hc) w l = c*ringImage P w l := by
    unfold ringImage
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (fun t => by unfold ringImageBody seamHeatScale; dsimp; ring))
  unfold seamLogDensity seamMeanDensity ringImageEnergy
  simp_rw [h,mul_left_comm _ c,tsum_mul_left]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]

theorem actual_singleStation_normalizedHeat_close (S : SpectralPort ι)
    (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) :
    let m := singleLoadedBaseMass S x
    let hm := singleLoadedBaseMass_pos S x hx
    let P := seamHeatScale (singleAxialLoadedHeat S x a b ha hb) (1/(a*b)) (by positivity)
    seamHeatDistanceBound P (kineticPairHeat m hm) (m^2/2) ((a+b)*(2/m^2)) := by
  intro m hm P t ht
  have h0 := singleAxialHeat_weak_error S x a b t hx ha hb ht.le
  have hms : m^2=S.mass (default:ι)^2+x := singleLoadedBaseMass_sq S x hx
  have he : P.H t-(kineticPairHeat m hm).H t =
      -(Real.exp (-t*(S.mass (default:ι)^2+x))-axialHeat S x a b t/(a*b)) := by
    unfold P seamHeatScale singleAxialLoadedHeat loadedAxialHeat kineticPairHeat pointRingHeat
    dsimp only
    rw [hms,show -(S.mass (default:ι)^2+x)*t=-t*(S.mass (default:ι)^2+x) by ring]
    ring
  rw [he,Real.norm_eq_abs,abs_neg,abs_of_nonneg h0.1]
  refine h0.2.trans ?_
  rw [← hms]
  have hh := Real.add_one_le_exp (m^2*t/2)
  have hB := mul_le_mul_of_nonneg_right
    (show m^2*t/2 ≤ Real.exp (m^2*t/2) by linarith)
    (Real.exp_pos (-(m^2*t/2))).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hB
  have H' : t*Real.exp (-(m^2*t/2)) ≤ 2/m^2 := by
    apply (le_div_iff₀ (pow_pos hm 2)).2
    nlinarith
  rw [show -t*m^2 = -(m^2*t/2)+ -(m^2/2)*t by ring, Real.exp_add]
  calc
    _ = (a+b)*(t*Real.exp (-(m^2*t/2)))*Real.exp (-(m^2/2)*t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H' (by positivity)) (Real.exp_pos _).le

#print axioms seam_nondegenerate_local_persistence
#print axioms seamLogDensity_scale
#print axioms actual_singleStation_normalizedHeat_close
end SAQG.Full.Dynamics
