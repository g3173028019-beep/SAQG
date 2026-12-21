import Release.DeSitterTunedSpatial
import Release.DeSitterModeDuhamel
import Release.SpatialFourierDuhamel

/-! Actual 3+1 de Sitter spatial finite propagation on the flat conformal
patch on any prescribed compact slab. Same shared scalar Green family
as the proper-volume weak unit source. Works with continuous spatial data
f ∈ L¹ having integrable Fourier transform, e.g. Schwartz data.
Neither positive frequency nor an a priori finite-speed PDE is a premise. -/
namespace SAQG.Release.ConformalScalarKG
open MeasureTheory Set MinkowskiSphere MinkowskiCausalVolterra ScalarRetardedOscillator
open SpatialPotentialCone
open scoped FourierTransform Real Interval
noncomputable section
set_option maxHeartbeats 1700000

def slabModeGreen (U : ((ℝ×ℝ)×ℝ)→ℝ×ℝ) (p m t : ℝ) : ℝ :=
  if 0≤t then (U ((p,m),t)).1 / deSitterScale t else 0

def massiveSpatial (U : ((ℝ×ℝ)×ℝ)→ℝ×ℝ) (m : ℝ) (f : Space3→ℂ) (t : ℝ) (x : Space3) : ℂ :=
  𝓕⁻ (fun p => (slabModeGreen U (frequency p) m t : ℂ)*𝓕 f p) x

theorem spatial_free_sine_spherical (f : Space3→ℂ) (hfc : Continuous f)
    (hf : Integrable f) (hF : Integrable (𝓕 f)) (t : ℝ) (x : Space3) :
    𝓕⁻ (fun p => (sine (frequency p) t : ℂ)*𝓕 f p) x =
      (t:ℂ) * ∫ ω : Surface3, f (x-t • (ω:Space3)) ∂unitSphereLaw := by
  have H := average_fourierInv (𝓕 f) hF x t
  rw [hfc.fourierInv_fourier_eq hf hF] at H
  rw [H,Real.fourierInv_eq',Real.fourierInv_eq',← integral_const_mul]
  congr 1
  funext p
  simp only [sine,frequency,Complex.ofReal_mul,smul_eq_mul]
  ring

theorem shared_modes_massive_spatial_speed (U : ((ℝ×ℝ)×ℝ)→ℝ×ℝ)
    (hU : Continuous U) (h0 : ∀ p m, U ((p,m),0)=(0,1))
    (T : ℝ) (hT : 0≤T) (hT₁ : T<1)
    (hmode : ∀ p m t, t∈Icc (0:ℝ) T →
        HasDerivAt (fun s => (U ((p,m),s)).1) ((U ((p,m),t)).2) t ∧
        HasDerivAt (fun s => (U ((p,m),s)).2)
          (-(p^2+(m-2)*(deSitterScale t)^2)*(U ((p,m),t)).1) t)
    (m : ℝ) (hm : 0≤m) (f : Space3→ℂ) (hfc : Continuous f)
    (hf : Integrable f) (hF : Integrable (𝓕 f))
    (S : Set Space3) (hS : ∀ x∉S, f x=0)
    {t : ℝ} (ht : t≤T) {x : Space3} (hx : (t,x)∉metricFuture S) :
    massiveSpatial U m f t x=0 := by
  by_cases ht₀ : 0≤t
  swap
  · rw [massiveSpatial,Real.fourierInv_eq']
    simp [slabModeGreen,ht₀]
  let P : Space3×ℝ→ℝ := fun z => (U ((frequency z.1,m),z.2)).1
  let V : ℝ→ℝ := fun s => (m-2)*deSitterScale s^2
  let A := deSitterScale T
  let L := 1+2*A^2+2*A
  let C := A*Real.exp (L*T/2)
  let B := ‖m-2‖*A^2
  have hA : 0<A := deSitterScale_pos hT₁
  have hL : 0≤L := by dsimp [L]; positivity
  have hB₀ : 0≤B := by dsimp [B]; positivity
  have hC₀ : 0≤C := mul_nonneg hA.le (Real.exp_pos _).le
  have hparam : Continuous (fun z : Space3×ℝ => ((frequency z.1,m),z.2)) := by
    unfold frequency
    fun_prop
  have hP : Continuous P := hU.fst.comp hparam
  have hVmeas : Measurable V := by
    exact measurable_const.mul ((measurable_const.sub measurable_id).inv.pow_const 2)
  have ha (s : ℝ) (hs : s∈Icc 0 T) : 0<deSitterScale s :=
    deSitterScale_pos (hs.2.trans_lt hT₁)
  have haB (s : ℝ) (hs : s∈Icc 0 T) : deSitterScale s≤A :=
    (inv_le_inv₀ (sub_pos.mpr (hs.2.trans_lt hT₁)) (sub_pos.mpr hT₁)).2
      (sub_le_sub_left hs.2 _)
  have hB (s : ℝ) (hs : s∈Icc 0 T) : ‖V s‖≤B := by
    rw [show ‖V s‖=‖m-2‖*(deSitterScale s)^2 by
      change ‖(m-2)*deSitterScale s^2‖= _
      rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)] ]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (ha s hs).le hA.le).2 (haB s hs)) (norm_nonneg _)
  have hC (s : ℝ) (hs : s∈Icc 0 T) (p : Space3) : ‖P (p,s)‖≤C := by
    have H := slab_uniform_impulse (frequency p) m T hm hT hT₁
      (fun s => (U ((frequency p,m),s)).1) (fun s => (U ((frequency p,m),s)).2)
      (congrArg Prod.fst (h0 (frequency p) m)) (congrArg Prod.snd (h0 (frequency p) m))
      (fun r hr => (hmode (frequency p) m r hr).1) (fun r hr => (hmode (frequency p) m r hr).2) s hs
    change (P (p,s)/deSitterScale s)^2≤Real.exp (L*s) at H
    have H₂ : ‖P (p,s)/deSitterScale s‖≤Real.exp (L*T/2) := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).1
      rw [Real.norm_eq_abs,sq_abs,pow_two (Real.exp _),← Real.exp_add]
      rw [show L*T/2+L*T/2=L*T by ring]
      exact H.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL))
    rw [norm_div,Real.norm_of_nonneg (ha s hs).le,div_le_iff₀ (ha s hs)] at H₂
    exact H₂.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (haB s hs) (Real.exp_pos _).le)
  let free := fun t x => 𝓕⁻ (fun p => (sine (frequency p) t:ℂ)*𝓕 f p) x
  have hfree (s : ℝ) (hs : s∈Icc 0 T) (x : Space3) (hx : (s,x)∉future S) : free s x=0 := by
    change 𝓕⁻ (fun p => (sine (frequency p) s:ℂ)*𝓕 f p) x=0
    rw [spatial_free_sine_spherical f hfc hf hF]
    have hz (ω : Surface3) : f (x-s • (ω:Space3))=0 := by
      apply hS
      intro hy
      apply hx
      refine ⟨_,hy,?_⟩
      change ‖x-(x-s • (ω:Space3))‖≤s
      rw [show x-(x-s • (ω:Space3))=s • (ω:Space3) by abel,
        sphere_displacement s hs.1 ω]
    simp [hz]
  have hfLin (s : ℝ) (hs : s∈Icc 0 T) :
      Integrable (fun p => (sine (frequency p) s:ℂ)*𝓕 f p) :=
    spectralProfile_integrable (𝓕 f) hF
      (fun z => sine (frequency z.1) z.2)
      (by unfold sine frequency; exact continuous_snd.mul (Real.continuous_sinc.comp (by fun_prop)))
      s s (fun p => sine_bound _ _ hs.1)
  have hEq (s : ℝ) (hs : s∈Icc 0 T) (x : Space3) :
      spectralProfile (𝓕 f) P s x = free s x - spatialDuhamel unitSphereLaw (spectralProfile (𝓕 f) P) V s x := by
    have hD (p : Space3) : P (p,s) = sine (frequency p) s -
        ∫ r in 0..s, sine (frequency p) (s-r)*V r*P (p,r) :=
      deSitter_shared_mode_duhamel (frequency p) m T hT₁
        (fun r => (U ((frequency p,m),r)).1) (fun r => (U ((frequency p,m),r)).2)
        (congrArg Prod.fst (h0 (frequency p) m)) (congrArg Prod.snd (h0 (frequency p) m))
        (fun r hr => (hmode (frequency p) m r hr).1) (fun r hr => (hmode (frequency p) m r hr).2) hs
    rw [← spectral_duhamel_exchange (𝓕 f) hF P hP V hVmeas s B C hs.1 hB₀ hC₀
      (fun r hr=>hB r ⟨hr.1,hr.2.trans hs.2⟩) (fun r hr=>hC r ⟨hr.1,hr.2.trans hs.2⟩) x]
    let a : Space3→ℂ := fun p => (sine (frequency p) s:ℂ)*𝓕 f p
    let b : Space3→ℂ := fun p => (P (p,s):ℂ)*𝓕 f p
    let d : Space3→ℂ := fun p => ((∫ r in 0..s, sine (frequency p) (s-r)*V r*P (p,r) : ℝ):ℂ)*𝓕 f p
    have hdb : d = fun p => a p-b p := by
      funext p
      change ((∫ r in 0..s, sine (frequency p) (s-r)*V r*P (p,r) : ℝ):ℂ)*𝓕 f p = a p-b p
      rw [show (∫ r in 0..s, sine (frequency p) (s-r)*V r*P (p,r)) =
        sine (frequency p) s-P (p,s) by linarith [hD p] ]
      simp only [a,b,Complex.ofReal_sub,sub_mul]
    have hb := spectralProfile_integrable (𝓕 f) hF P hP s C (hC s hs)
    have ha := hfLin s hs
    change 𝓕⁻ b x = 𝓕⁻ a x - 𝓕⁻ d x
    rw [hdb,Real.fourierInv_eq',Real.fourierInv_eq',Real.fourierInv_eq']
    change (∫ p, planeChar p x • b p) =
      (∫ p, planeChar p x • a p) - ∫ p, planeChar p x • (a p-b p)
    have hχ : Continuous (fun p : Space3 => planeChar p x) := by unfold planeChar; fun_prop
    have hχB : ∀ᵐ p : Space3 ∂volume, ‖planeChar p x‖≤1 :=
      ae_of_all _ fun p=> (norm_planeChar p x).le
    have ha' := ha.bdd_smul (φ := fun p => planeChar p x) 1 hχ.aestronglyMeasurable hχB
    have hb' := hb.bdd_smul (φ := fun p => planeChar p x) 1 hχ.aestronglyMeasurable hχB
    change Integrable (fun p => planeChar p x • a p) at ha'
    change Integrable (fun p => planeChar p x • b p) at hb'
    simp_rw [smul_sub]
    rw [integral_sub ha' hb']
    abel
  have hcone : (t,x)∉future S := by
    rintro ⟨y,hy,hxy⟩
    exact hx ⟨y,hy,conformal_reach_chord (ht.trans_lt hT₁) (by simpa only [sub_zero] using hxy)⟩
  have hspace := exterior_of_duhamel unitSphereLaw (spectralProfile (𝓕 f) P) free V S T B
    (C*∫ p, ‖𝓕 f p‖) hT hB₀
    (mul_nonneg hC₀ (integral_nonneg (fun _=>norm_nonneg _))) hB
    (fun s hs => spectralProfile_bound (𝓕 f) hF P hP s C (hC s hs)) hfree hEq ⟨ht₀,ht⟩ hcone
  have hsc : massiveSpatial U m f t x = (↑(deSitterScale t)⁻¹:ℂ)*spectralProfile (𝓕 f) P t x := by
    rw [massiveSpatial,spectralProfile,Real.fourierInv_eq',Real.fourierInv_eq',← integral_const_mul]
    congr 1
    funext p
    simp only [slabModeGreen,ite_eq_left ht₀,P,smul_eq_mul,div_eq_mul_inv]
    push_cast
    ring
  rw [hsc,hspace,mul_zero]

#print axioms spatial_free_sine_spherical
#print axioms shared_modes_massive_spatial_speed
end
end SAQG.Release.ConformalScalarKG
