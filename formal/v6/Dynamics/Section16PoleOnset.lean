import Dynamics.Section16LoadedPoles
import Dynamics.LoadedBranches
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! §16 pole:rho and pole:edge: the first trace absorption window of
the original single neutral pole prescription. It is not the unequal
two-propagator threshold of §17. -/
namespace SAQG.Full.Dynamics.Section16PoleOnset
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LoadedBranches SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Full.Dynamics.Section16LoadedPoles
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 950000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def phi (s y : ℝ) : ℝ := s^2/(96*Real.pi)*(max (1-4*y/s) 0)^((3:ℝ)/2)

theorem phi_zero (s y : ℝ) (hs : 0<s) (h : s≤4*y) : phi s y=0 := by
  have h0 : 1-4*y/s≤0 := sub_nonpos.mpr ((le_div_iff₀ hs).2 (by simpa using h))
  simp [phi,max_eq_right h0,Real.zero_rpow (by norm_num : (3:ℝ)/2≠0)]

theorem phi_open (s y : ℝ) (hs : 0<s) (h : 4*y<s) :
    phi s y = Real.sqrt s/(96*Real.pi)*(s-4*y)^((3:ℝ)/2) := by
  have hp : 0<s-4*y := sub_pos.mpr h
  have he : 1-4*y/s=(s-4*y)/s := by field_simp [hs.ne']
  rw [phi,he,max_eq_left (div_nonneg hp.le hs.le),Real.div_rpow hp.le hs.le]
  have ht : Real.sqrt s * s^((3:ℝ)/2)=s^2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hs]
    norm_num [Real.rpow_natCast]
  rw [← ht]
  field_simp [(Real.rpow_pos_of_pos hs _).ne',Real.pi_ne_zero]

def traceWeight (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) (s : ℝ) : ℝ :=
  ∑ i, phi s ((loadedPort S c hc).mass i)

def poleTraceDensity (S : SpectralPort ι) (M x a b : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (s : ℝ) : ℝ :=
  M*(traceWeight S (x+a+b) (by positivity) s+traceWeight S x hx s-
    traceWeight S (x+a) (by positivity) s-traceWeight S (x+b) (by positivity) s)

theorem traceWeight_below (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) (s : ℝ)
    (hs : 0<s) (h : s≤4*lowest S c) : traceWeight S c hc s=0 := by
  unfold traceWeight
  apply Finset.sum_eq_zero
  intro i _
  apply phi_zero s _ hs
  exact h.trans (mul_le_mul_of_nonneg_left
    ((lowest_eq S c hc).le.trans (firstIndex_min S c hc i)) (by norm_num))

omit [Nonempty ι] in
theorem loaded_mass_injective_on_halfline (S : SpectralPort ι) (x : ℝ) (hx : 0≤x)
    (hv : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S)) :
    Function.Injective (loadedPort S x hx).mass := by
  rcases hx.eq_or_lt with h | h
  · subst x
    intro i j hEq
    obtain ⟨i',rfl⟩ := (zeroLabels S hd).surjective i
    obtain ⟨j',rfl⟩ := (zeroLabels S hd).surjective j
    exact congrArg (zeroLabels S hd) (hd (by simpa only [labelled_zero_mass S hd] using hEq))
  · exact loaded_simple S x h hv hd

theorem actual_first_pole_window (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b : ℝ) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (hv : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S)) :
    let sp := 4*lowest S x
    0<sp ∧ sp < 4*((S.T 0)⁻¹+x) ∧
    (∀ s∈Ioc 0 sp, poleTraceDensity S M x a b hx ha.le hb.le s=0) ∧
    ∃ e : ℝ, 0<e ∧ ∀ s∈Ioo sp (sp+e),
      s<4*((S.T 0)⁻¹+x) ∧
      poleTraceDensity S M x a b hx ha.le hb.le s =
        M*Real.sqrt s/(96*Real.pi)*(s-sp)^((3:ℝ)/2) := by
  intro sp
  let j := firstIndex S x hx
  let L := lowest S
  have hmin (i : ι) : L x≤(loadedPort S x hx).mass i :=
    (lowest_eq S x hx).le.trans (firstIndex_min S x hx i)
  have hL : L x=(loadedPort S x hx).mass j := lowest_eq S x hx
  have hsp : 0<sp := by
    dsimp [sp]
    rw [lowest_eq S x hx]
    have := (loadedPort S x hx).positive j
    positivity
  have hc := (actual_pole_edge_strict S B x hx (hv B.second))
  have hComp : sp<4*((S.T 0)⁻¹+x) := hc.1.trans_lt hc.2
  have hne : (Finset.univ.erase j).Nonempty := by
    by_cases hf : B.first=j
    · exact ⟨B.second,Finset.mem_erase.2 ⟨fun z=>B.different (hf.trans z.symm),Finset.mem_univ _⟩⟩
    · exact ⟨B.first,Finset.mem_erase.2 ⟨hf,Finset.mem_univ _⟩⟩
  obtain ⟨j₂,hj₂,hjmin⟩ := Finset.exists_min_image (Finset.univ.erase j)
    (loadedPort S x hx).mass hne
  have h₂ : L x<(loadedPort S x hx).mass j₂ := by
    apply (hmin j₂).lt_of_ne
    intro hh
    exact (Finset.mem_erase.1 hj₂).1
      (loaded_mass_injective_on_halfline S x hx hv hd (hL.symm.trans hh)).symm
  have hAa : L x<L (x+a) := lowest_strictMonoOn S B hv hd hx (show x+a∈Ici (0:ℝ) from (show 0≤x+a by linarith)) (by linarith)
  have hBb : L x<L (x+b) := lowest_strictMonoOn S B hv hd hx (show x+b∈Ici (0:ℝ) from (show 0≤x+b by linarith)) (by linarith)
  refine ⟨hsp,hComp,?_,?_⟩
  · intro s hs
    unfold poleTraceDensity
    rw [traceWeight_below _ _ _ _ hs.1 hs.2]
    rw [traceWeight_below _ (x+a) _ _ hs.1
      (hs.2.trans (mul_le_mul_of_nonneg_left hAa.le (by norm_num)))]
    rw [traceWeight_below _ (x+b) _ _ hs.1
      (hs.2.trans (mul_le_mul_of_nonneg_left hBb.le (by norm_num)))]
    rw [traceWeight_below _ (x+a+b) _ _ hs.1
      (hs.2.trans (mul_le_mul_of_nonneg_left (lowest_monotone S hx (by linarith)) (by norm_num)))]
    ring
  let U := min (4*(loadedPort S x hx).mass j₂)
    (min (4*L (x+a)) (min (4*L (x+b)) (4*((S.T 0)⁻¹+x))))
  have hU : sp<U := by
    unfold U
    exact lt_min (mul_lt_mul_of_pos_left h₂ (by norm_num))
      (lt_min (mul_lt_mul_of_pos_left hAa (by norm_num))
        (lt_min (mul_lt_mul_of_pos_left hBb (by norm_num)) hComp))
  refine ⟨U-sp,sub_pos.mpr hU,?_⟩
  intro s hs
  have hsU : s<U := by linarith [hs.2]
  have hs₂ := hsU.trans_le (min_le_left _ _)
  have hsA := hsU.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsB := hsU.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsC := hsU.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hspos := hsp.trans hs.1
  refine ⟨hsC,?_⟩
  have hOne : traceWeight S x hx s=phi s (L x) := by
    unfold traceWeight
    rw [Finset.sum_eq_single j,← hL]
    · intro i hi hij
      exact phi_zero _ _ hspos (hs₂.le.trans (mul_le_mul_of_nonneg_left
        (hjmin _ (Finset.mem_erase.2 ⟨hij,hi⟩)) (by norm_num)))
    · simp
  unfold poleTraceDensity
  rw [hOne,traceWeight_below _ (x+a) _ _ hspos hsA.le,
    traceWeight_below _ (x+b) _ _ hspos hsB.le]
  rw [traceWeight_below _ (x+a+b) _ _ hspos
    (hsA.le.trans (mul_le_mul_of_nonneg_left
      (lowest_monotone S (show 0≤x+a by positivity) (by linarith)) (by norm_num)))]
  rw [phi_open _ _ hspos hs.1]
  change M*(0+Real.sqrt s/(96*Real.pi)*(s-sp)^((3:ℝ)/2)-0-0)=_
  ring

theorem actual_first_pole_onset_coefficient (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b : ℝ) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (hv : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S)) :
    let sp := 4*lowest S x
    Tendsto (fun s=>poleTraceDensity S M x a b hx ha.le hb.le s/(s-sp)^((3:ℝ)/2))
      (𝓝[>] sp) (𝓝 (M*Real.sqrt sp/(96*Real.pi))) := by
  intro sp
  obtain ⟨hsp,_,_,e,he,hwindow⟩ := actual_first_pole_window S B M x a b hx ha hb hv hd
  have hC : ContinuousAt (fun s : ℝ => M*Real.sqrt s/(96*Real.pi)) sp := by fun_prop
  apply (hC.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi sp),
    nhdsWithin_le_nhds (Iio_mem_nhds (show sp<sp+e by linarith))]
    with s hs hs'
  rw [(hwindow s ⟨hs,hs'⟩).2]
  exact (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (sub_pos.mpr hs) _).ne').symm

theorem actual_first_pole_absorbs (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (hv : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S)) :
    let sp := 4*lowest S x
    ∃ e : ℝ, 0<e ∧ ∀ s∈Ioo sp (sp+e),
      s<4*((S.T 0)⁻¹+x) ∧ 0<poleTraceDensity S M x a b hx ha.le hb.le s := by
  intro sp
  obtain ⟨hsp,_,_,e,he,hwindow⟩ := actual_first_pole_window S B M x a b hx ha hb hv hd
  refine ⟨e,he,fun s hs=>⟨(hwindow s hs).1,?_⟩⟩
  rw [(hwindow s hs).2]
  have hS : 0<s := hsp.trans hs.1
  have hP : 0<s-sp := sub_pos.mpr hs.1
  positivity

#print axioms actual_first_pole_window
#print axioms actual_first_pole_onset_coefficient
#print axioms actual_first_pole_absorbs
end
end SAQG.Full.Dynamics.Section16PoleOnset
