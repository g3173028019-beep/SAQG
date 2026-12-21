import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Smooth dependence of the actual compact-cutoff plane wave under a
continuous distribution pairing. Only real C⁴ is used in the canonical
transverse obstruction. The divided-difference exponential remainder is
jointly smooth, and every finite family of spatial jets is uniformly
bounded on a compact parameter slab; no Paley–Wiener theorem is assumed. -/
namespace SAQG.Release.CompactPlaneWavePairing
open TopologicalSpace Set Filter Asymptotics
open scoped Distributions CompactConvergenceCLM NNReal ContDiff Topology BigOperators
noncomputable section
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def expDifference (z : ℂ) : ℂ := Complex.exp z-1-z
def expRemainder (z : ℂ) : ℂ := dslope (dslope expDifference 0) 0 z

theorem expRemainder_exact (z : ℂ) : z^2*expRemainder z=Complex.exp z-1-z := by
  have H₀ : expDifference 0=0 := by simp [expDifference]
  have H' : HasDerivAt expDifference 0 0 := by
    have h := ((Complex.hasDerivAt_exp 0).sub_const (1:ℂ)).sub (hasDerivAt_id (0:ℂ))
    change HasDerivAt expDifference (Complex.exp 0-1) 0 at h
    simpa only [Complex.exp_zero,sub_self] using h
  have H₁ : dslope expDifference 0 0=0 := by rw [dslope_same,H'.deriv]
  have h₁ := sub_smul_dslope_of_zero H₀ z
  have h₂ := sub_smul_dslope_of_zero H₁ z
  simp only [sub_zero,smul_eq_mul] at h₁ h₂
  calc
    _ = z*(z*expRemainder z) := by ring
    _ = z*dslope expDifference 0 z := by rw [expRemainder,h₂]
    _ = _ := h₁

theorem expRemainder_real_smooth : ContDiff ℝ ∞ expRemainder := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have h : AnalyticAt ℂ expDifference z :=
    (analyticAt_cexp.sub analyticAt_const).sub analyticAt_id
  exact (((h.dslope 0).dslope 0).restrictScalars (𝕜:=ℝ)).contDiffAt

/-- A jointly smooth scalar family with one fixed compact spatial support
has uniformly bounded fixed-order spatial seminorms on a time slab. -/
def bundleSlice {K : Compacts E} (R : ℝ×E→ℂ) (hR : ContDiff ℝ ∞ R)
    (hK : ∀ h, EqOn (fun x => R (h,x)) 0 (K:Set E)ᶜ) (h : ℝ) : 𝓓_{K}(E,ℂ) :=
  ⟨fun x => R (h,x),hR.comp (contDiff_const.prodMk contDiff_id),hK h⟩

theorem slice_seminorm_uniform {K : Compacts E} (R : ℝ×E→ℂ) (hR : ContDiff ℝ ∞ R)
    (hK : ∀ h, EqOn (fun x => R (h,x)) 0 (K:Set E)ᶜ) (j : ℕ) :
    ∃ M : ℝ, 0≤M ∧ ∀ h∈Icc (-1:ℝ) 1, N[ℝ]_{K,j} (bundleSlice R hR hK h)≤M := by
  let ι := ContinuousLinearMap.inr ℝ ℝ E
  let norms := fun p : ℝ×E => ‖iteratedFDeriv ℝ j R p‖
  have hCont : Continuous norms := (hR.continuous_iteratedFDeriv (by simp)).norm
  have hCp : IsCompact (Icc (-1:ℝ) 1 ×ˢ (K:Set E)) := isCompact_Icc.prod K.isCompact
  obtain ⟨B,hB⟩ := hCp.bddAbove_image hCont.continuousOn
  refine ⟨max B 0*‖ι‖^j,by positivity,?_⟩
  intro h hh
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (by positivity) j _).2
  intro x hx
  let Rh : ℝ×E→ℂ := fun z => R ((h,0)+z)
  have hRh : ContDiff ℝ ∞ Rh := hR.comp (contDiff_const.add contDiff_id)
  have hEq : (bundleSlice R hR hK h : E→ℂ) = Rh∘ι := by
    funext y
    change R (h,y)=R ((h,0)+(0,y))
    simp
  rw [hEq,ι.iteratedFDeriv_comp_right hRh x (by simp)]
  have hD : iteratedFDeriv ℝ j Rh (ι x) = iteratedFDeriv ℝ j R (h,x) := by
    dsimp [Rh]
    rw [iteratedFDeriv_comp_add_left]
    change iteratedFDeriv ℝ j R ((h,0)+(0,x))=_
    simp
  rw [hD]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j R (h,x)‖ * ‖ι‖^j := by
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (iteratedFDeriv ℝ j R (h,x)).norm_compContinuousLinearMap_le (fun _ : Fin j => ι)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((hB (mem_image_of_mem norms ⟨hh,hx⟩)).trans (le_max_left _ _)) (by positivity)

theorem compact_pairing_uniform {K : Compacts E} (L : 𝓓_{K}(E,ℂ)→L[ℝ]ℂ)
    (R : ℝ×E→ℂ) (hR : ContDiff ℝ ∞ R)
    (hK : ∀ h, EqOn (fun x => R (h,x)) 0 (K:Set E)ᶜ) :
    ∃ M : ℝ, 0≤M ∧ ∀ h∈Icc (-1:ℝ) 1, ‖L (bundleSlice R hR hK h)‖≤M := by
  let p : Seminorm ℝ 𝓓_{K}(E,ℂ) := (normSeminorm ℝ ℂ).comp L.toLinearMap
  have hp : Continuous p := continuous_norm.comp L.continuous
  obtain ⟨J,C,_,hC⟩ := Seminorm.bound_sum_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ E ℂ ⊤ K) p hp
  choose B hB hb using fun j : ℕ => slice_seminorm_uniform R hR hK j
  refine ⟨(C:ℝ)*∑ j∈J, B j,mul_nonneg C.2 (Finset.sum_nonneg fun i _=>hB i),?_⟩
  intro h hh
  let v := bundleSlice R hR hK h
  let semin := ContDiffMapSupportedIn.seminorm ℝ E ℂ ⊤ K
  have H := hC v
  simp only [smul_apply,NNReal.smul_def,smul_eq_mul] at H
  have hs : (∑ j∈J, semin j) v = ∑ j∈J, semin j v := by
    change (FunLike.coeAddMonoidHom _ _ _ (∑ j∈J, semin j)) v = _
    simp only [map_sum,Finset.sum_apply,FunLike.coeAddMonoidHom_apply]
  change p v ≤ (C:ℝ)*(∑ j∈J, semin j) v at H
  rw [hs] at H
  exact H.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _=>hb j h hh) C.2)

def multiplySmooth {K : Compacts E} (w : 𝓓_{K}(E,ℂ)) (a : E→ℂ) (ha : ContDiff ℝ ∞ a) :
    𝓓_{K}(E,ℂ) :=
  ⟨fun x=>w x*a x,w.contDiff.mul ha,fun x hx=>by
    change w x*a x=0
    simp only [w.zero_on_compl hx,Pi.zero_apply,zero_mul]⟩

def waveTest {K : Compacts E} (w : 𝓓_{K}(E,ℂ)) (a : E→ℂ) (ha : ContDiff ℝ ∞ a)
    (r : ℝ) : 𝓓_{K}(E,ℂ) :=
  ⟨fun x=>w x*Complex.exp ((r:ℂ)*a x),
    w.contDiff.mul ((Complex.contDiff_exp (𝕜:=ℝ)).comp (contDiff_const.mul ha)),
    fun x hx=>by
      change w x*Complex.exp ((r:ℂ)*a x)=0
      simp only [w.zero_on_compl hx,Pi.zero_apply,zero_mul]⟩

theorem pairing_wave_derivative {K : Compacts E} (L : 𝓓_{K}(E,ℂ)→L[ℝ]ℂ)
    (w : 𝓓_{K}(E,ℂ)) (a : E→ℂ) (ha : ContDiff ℝ ∞ a) (r : ℝ) :
    HasDerivAt (fun t : ℝ => L (waveTest w a ha t))
      (L (waveTest (multiplySmooth w a ha) a ha r)) r := by
  let R : ℝ×E→ℂ := fun z =>
    w z.2*Complex.exp ((r:ℂ)*a z.2)*(a z.2)^2*expRemainder ((z.1:ℂ)*a z.2)
  have hT : ContDiff ℝ ∞ (fun z : ℝ×E => (z.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hA : ContDiff ℝ ∞ (fun z : ℝ×E => a z.2) := ha.comp contDiff_snd
  have hW : ContDiff ℝ ∞ (fun z : ℝ×E => w z.2) := w.contDiff.comp contDiff_snd
  have hE : ContDiff ℝ ∞ (fun z : ℝ×E => Complex.exp ((r:ℂ)*a z.2)) :=
    (Complex.contDiff_exp (𝕜:=ℝ)).comp (contDiff_const.mul hA)
  have hR : ContDiff ℝ ∞ R :=
    ((hW.mul hE).mul (hA.pow 2)).mul (expRemainder_real_smooth.comp (hT.mul hA))
  have hK (h : ℝ) : EqOn (fun x => R (h,x)) 0 (K:Set E)ᶜ := by
    intro x hx
    change w x*Complex.exp ((r:ℂ)*a x)*(a x)^2*expRemainder ((h:ℂ)*a x)=0
    simp only [w.zero_on_compl hx,Pi.zero_apply,zero_mul]
  obtain ⟨B,hB,hRbound⟩ := compact_pairing_uniform L R hR hK
  have hEq (h : ℝ) :
      waveTest w a ha (r+h)-waveTest w a ha r-h • waveTest (multiplySmooth w a ha) a ha r =
        h^2 • bundleSlice R hR hK h := by
    ext x
    change w x*Complex.exp (((r+h:ℝ):ℂ)*a x)-w x*Complex.exp ((r:ℂ)*a x) -
      (h • ((w x*a x)*Complex.exp ((r:ℂ)*a x))) =
      h^2 • (w x*Complex.exp ((r:ℂ)*a x)*(a x)^2*expRemainder ((h:ℂ)*a x))
    have hr := expRemainder_exact ((h:ℂ)*a x)
    simp only [Complex.ofReal_add,add_mul,Complex.exp_add,Complex.real_smul,Complex.ofReal_pow]
    calc
      _ = w x*Complex.exp ((r:ℂ)*a x)*(Complex.exp ((h:ℂ)*a x)-1-(h:ℂ)*a x) := by ring
      _ = _ := by rw [← hr]; ring
  apply hasDerivAt_iff_isLittleO_nhds_zero.mpr
  refine isLittleO_iff.2 fun ε hε => ?_
  let e := min 1 (ε/(B+1))
  have he : 0<e := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) he] with h hh
  have hAbs : |h|<e := by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hh
  have h₁ : |h|≤1 := hAbs.le.trans (min_le_left _ _)
  have hI : h∈Icc (-1:ℝ) 1 := abs_le.mp h₁
  have hεB : |h| * B ≤ ε := by
    have ht : |h| * (B+1)≤ε :=
      (le_div_iff₀ (show 0<B+1 by positivity)).mp (hAbs.le.trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left (by linarith : B≤B+1) (abs_nonneg _)).trans ht
  have H := congrArg L (hEq h)
  rw [map_sub,map_sub,map_smul,map_smul] at H
  change ‖L (waveTest w a ha (r+h))-L (waveTest w a ha r)-
    h • L (waveTest (multiplySmooth w a ha) a ha r)‖≤ε*‖h‖
  rw [H,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_pow]
  calc
    _ ≤ |h| ^ 2*B := mul_le_mul_of_nonneg_left (hRbound h hI) (sq_nonneg _)
    _ = |h| * (|h| * B) := by ring
    _ ≤ |h| * ε := mul_le_mul_of_nonneg_left hεB (abs_nonneg _)
    _ = _ := mul_comm _ _

theorem pairing_wave_contDiff {K : Compacts E} (L : 𝓓_{K}(E,ℂ)→L[ℝ]ℂ)
    (a : E→ℂ) (ha : ContDiff ℝ ∞ a) (n : ℕ) (w : 𝓓_{K}(E,ℂ)) :
    ContDiff ℝ n (fun t : ℝ => L (waveTest w a ha t)) := by
  induction n generalizing w with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun r =>
      (pairing_wave_derivative L w a ha r).continuousAt)
  | succ n ih =>
    simp only [Nat.cast_add,Nat.cast_one]
    apply contDiff_succ_iff_fderiv.mpr
    refine ⟨fun r=>(pairing_wave_derivative L w a ha r).differentiableAt,by simp,?_⟩
    let G : ℂ→L[ℝ](ℝ→L[ℝ]ℂ) :=
      ContinuousLinearMap.toSpanSingletonCLE.toContinuousLinearMap
    have he : fderiv ℝ (fun t : ℝ => L (waveTest w a ha t)) =
        fun t : ℝ => G (L (waveTest (multiplySmooth w a ha) a ha t)) := by
      funext t
      exact (pairing_wave_derivative L w a ha t).hasFDerivAt.fderiv
    rw [he]
    exact G.contDiff.comp (ih (multiplySmooth w a ha))

#print axioms expRemainder_exact
#print axioms slice_seminorm_uniform
#print axioms compact_pairing_uniform
#print axioms pairing_wave_derivative
#print axioms pairing_wave_contDiff
end
end SAQG.Release.CompactPlaneWavePairing
