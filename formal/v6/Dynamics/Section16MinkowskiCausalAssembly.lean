import Dynamics.Section16PoleMeasure
import Release.DeSitterMassiveSpatial

/-! The actual §16 three-space causal assembly. The mass-square is
the same spectral variable as in the positive continuum record.
The constant-potential massive Fourier sine satisfies the exact
Wronskian-derived Duhamel equation, not an assumed support law. The
spherical Duhamel exterior estimate proves actual Minkowski support
before integration against the physical finite inertia measure. -/
namespace SAQG.Full.Dynamics.Section16MinkowskiCausalAssembly
open MeasureTheory Set Filter SAQG.Quantum
open scoped InnerProductSpace
open SAQG.Release.MinkowskiSphere SAQG.Release.MinkowskiCausalVolterra
open SAQG.Release.ScalarRetardedOscillator SAQG.Release.ConformalScalarKG
open SAQG.Release.SpatialPotentialCone Section16PoleMeasure
open scoped FourierTransform Real Interval
noncomputable section
set_option maxHeartbeats 1650000

def spatialFibre (m : ℝ) (z : Space3×ℝ) : ℝ :=
  retarded (frequency z.1) m z.2

def spatialImpulse (m : ℝ) (f : Space3→ℂ) (t : ℝ) (x : Space3) : ℂ :=
  spectralProfile (𝓕 f) (spatialFibre m) t x

theorem constant_mass_duhamel (p m t : ℝ) (hm : 0≤m) (ht : 0≤t) :
    retarded p m t = sine p t -
      ∫ r in 0..t, sine p (t-r)*m*retarded p m r := by
  let ω := Real.sqrt (p^2+m)
  let u := sine ω
  let v := fun r => Real.cos (ω*r)
  have hw : ω^2=p^2+m := Real.sq_sqrt (by positivity)
  have hdu (r : ℝ) (_ : r∈Icc 0 t) : HasDerivAt u (v r) r := sine_differentiates ω r
  have hEq : deriv u=v := funext (fun r=>(sine_differentiates ω r).deriv)
  have hdv (r : ℝ) (_ : r∈Icc 0 t) :
      HasDerivAt v (-(p^2+m)*u r) r := by
    have H := sine_second_order ω r
    change HasDerivAt (deriv u) (-ω^2*u r) r at H
    rw [hEq,hw] at H
    exact H
  have H := mode_duhamel p (fun _=>m) u v ht continuousOn_const
    (by simp [u,sine]) (by simp [v]) hdu hdv
  have hInt : (∫ r in 0..t, sine p (t-r)*m*retarded p m r)=
      ∫ r in 0..t, sine p (t-r)*m*u r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht] at hr
    change sine p (t-r)*m*retarded p m r=sine p (t-r)*m*u r
    rw [retarded,max_eq_left hr.1]
  rw [hInt,retarded,max_eq_left ht]
  exact H

theorem actual_minkowski_fibre_has_spatial_support (m : ℝ) (hm : 0≤m) (f : Space3→ℂ)
    (hfc : Continuous f) (hf : Integrable f) (hF : Integrable (𝓕 f))
    (S : Set Space3) (hS : ∀ x∉S, f x=0) (t : ℝ) (x : Space3)
    (hx : (t,x)∉future S) : spatialImpulse m f t x=0 := by
  by_cases ht : 0≤t
  swap
  · rw [spatialImpulse,spectralProfile,Real.fourierInv_eq']
    simp [spatialFibre,retarded,max_eq_right (le_of_not_ge ht),sine]
  let P := spatialFibre m
  let V : ℝ→ℝ := fun _=>m
  let free := fun s x => 𝓕⁻ (fun p => (sine (frequency p) s:ℂ)*𝓕 f p) x
  have harg : Continuous (fun q : Space3×ℝ=>((frequency q.1,m,q.2):ℝ×ℝ×ℝ)) := by
    unfold frequency
    fun_prop
  have hP : Continuous P := retarded_joint_continuous.comp harg
  have hC (s : ℝ) (hs : s∈Icc 0 t) (p : Space3) : ‖P (p,s)‖≤t := by
    exact (retarded_uniform (frequency p) m s).trans (by rw [max_eq_left hs.1]; exact hs.2)
  have hfC : Continuous (fun z : Space3×ℝ=> sine (frequency z.1) z.2) := by
    unfold sine frequency
    exact continuous_snd.mul (Real.continuous_sinc.comp (by fun_prop))
  have hfree (s : ℝ) (hs : s∈Icc 0 t) (x : Space3) (hx : (s,x)∉future S) : free s x=0 := by
    change 𝓕⁻ (fun p => (sine (frequency p) s:ℂ)*𝓕 f p) x=0
    rw [spatial_free_sine_spherical f hfc hf hF]
    have H (ω : Surface3) : f (x-s • (ω:Space3))=0 := by
      apply hS
      intro h
      apply hx
      refine ⟨_,h,?_⟩
      change ‖x-(x-s • (ω:Space3))‖≤s
      rw [show x-(x-s • (ω:Space3))=s • (ω:Space3) by abel,sphere_displacement s hs.1 ω]
    simp [H]
  have hV (s : ℝ) (_ : s∈Icc 0 t) : ‖V s‖≤m := by
    change ‖m‖≤m
    rw [Real.norm_of_nonneg hm]
  have hEq (s : ℝ) (hs : s∈Icc 0 t) (x : Space3) :
      spectralProfile (𝓕 f) P s x=free s x-spatialDuhamel unitSphereLaw (spectralProfile (𝓕 f) P) V s x := by
    have hD (p : Space3) : P (p,s)=sine (frequency p) s-
        ∫ r in 0..s, sine (frequency p) (s-r)*V r*P (p,r) :=
      constant_mass_duhamel (frequency p) m s hm hs.1
    rw [← spectral_duhamel_exchange (𝓕 f) hF P hP V measurable_const s m t hs.1 hm ht
      (fun r hr=>hV r ⟨hr.1,hr.2.trans hs.2⟩) (fun r hr=>hC r ⟨hr.1,hr.2.trans hs.2⟩) x]
    let a : Space3→ℂ := fun p=>(sine (frequency p) s:ℂ)*𝓕 f p
    let b : Space3→ℂ := fun p=>(P (p,s):ℂ)*𝓕 f p
    let d : Space3→ℂ := fun p=>((∫ r in 0..s, sine (frequency p) (s-r)*V r*P (p,r):ℝ):ℂ)*𝓕 f p
    have hdb : d=fun p=>a p-b p := by
      funext p
      change ((∫ r in 0..s, sine (frequency p) (s-r)*V r*P (p,r):ℝ):ℂ)*𝓕 f p=a p-b p
      rw [show (∫ r in 0..s, sine (frequency p) (s-r)*V r*P (p,r))=
        sine (frequency p) s-P (p,s) by linarith [hD p] ]
      simp only [a,b,Complex.ofReal_sub,sub_mul]
    have ha := spectralProfile_integrable (𝓕 f) hF
      (fun z=>sine (frequency z.1) z.2) hfC s s (fun p=>sine_bound _ _ hs.1)
    have hb := spectralProfile_integrable (𝓕 f) hF P hP s t (hC s hs)
    change 𝓕⁻ b x=𝓕⁻ a x-𝓕⁻ d x
    rw [hdb,Real.fourierInv_eq',Real.fourierInv_eq',Real.fourierInv_eq']
    change (∫ p, planeChar p x • b p)=
      (∫ p, planeChar p x • a p)-∫ p, planeChar p x • (a p-b p)
    have hχ : Continuous (fun p : Space3=>planeChar p x) := by unfold planeChar; fun_prop
    have hχB : ∀ᵐ p : Space3 ∂volume, ‖planeChar p x‖≤1 :=
      ae_of_all _ (fun p=>(norm_planeChar p x).le)
    have ha' := ha.bdd_smul (φ:=fun p=>planeChar p x) 1 hχ.aestronglyMeasurable hχB
    have hb' := hb.bdd_smul (φ:=fun p=>planeChar p x) 1 hχ.aestronglyMeasurable hχB
    change Integrable (fun p=>planeChar p x • a p) at ha'
    change Integrable (fun p=>planeChar p x • b p) at hb'
    simp_rw [smul_sub]
    rw [integral_sub ha' hb']
    abel
  change spectralProfile (𝓕 f) P t x=0
  exact exterior_of_duhamel unitSphereLaw (spectralProfile (𝓕 f) P) free V S t m
    (t*∫ p, ‖𝓕 f p‖) ht hm (mul_nonneg ht (integral_nonneg (fun _=>norm_nonneg _)))
    hV (fun s hs x=>spectralProfile_bound (𝓕 f) hF P hP s t (hC s hs) x)
    hfree hEq ⟨ht,le_rfl⟩ hx

theorem actual_spatial_impulse_measurable (f : Space3→ℂ) (hF : Measurable (𝓕 f))
    (t : ℝ) (x : Space3) : Measurable (fun m=>spatialImpulse m f t x) := by
  let F := fun zp : ℝ×Space3=>planeChar zp.2 x*((spatialFibre zp.1 (zp.2,t):ℂ)*𝓕 f zp.2)
  have hM : Continuous (fun p : ℝ×Space3=>((frequency p.2,p.1,t):ℝ×ℝ×ℝ)) := by
    unfold frequency
    fun_prop
  have hS : Continuous (fun p : ℝ×Space3=>(spatialFibre p.1 (p.2,t):ℂ)) :=
    Complex.continuous_ofReal.comp (retarded_joint_continuous.comp hM)
  have hχ : Continuous (fun p : ℝ×Space3=>planeChar p.2 x) := by unfold planeChar; fun_prop
  have hΦ : Measurable F := hχ.measurable.mul (hS.measurable.mul (hF.comp measurable_snd))
  have H : Measurable (fun m=>∫ p, F (m,p)) :=
    (hΦ.stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure Space3))).measurable
  have he : (fun m=>spatialImpulse m f t x)=(fun m=>∫ p, F (m,p)) := by
    funext m
    simp only [spatialImpulse,spectralProfile,Real.fourierInv_eq',F,smul_eq_mul,planeChar]
  rwa [he]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_minkowski_record_spatial_assembly (S : SpectralPort ι) (δ x a b : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (f : Space3→ℂ)
    (hfc : Continuous f) (hf : Integrable f) (hF : Integrable (𝓕 f))
    (K : Set Space3) (hk : ∀ y∉K, f y=0)
    (t : ℝ) (y : Space3) :
    let P := actualPoleMeasure S x a b δ hd hg
    Integrable (fun m=>spatialImpulse m f t y) P.mu ∧
      ((t,y)∉future K → (∫ m, spatialImpulse m f t y ∂P.mu)=0) := by
  intro P
  let _ : IsFiniteMeasure P.mu := P.finite
  have hFM : Measurable (𝓕 f) :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf).measurable
  have hB (m : ℝ) : ‖spatialImpulse m f t y‖≤max t 0*∫ p, ‖𝓕 f p‖ := by
    have harg : Continuous (fun q : Space3×ℝ=>((frequency q.1,m,q.2):ℝ×ℝ×ℝ)) := by
      unfold frequency
      fun_prop
    have hP : Continuous (spatialFibre m) := retarded_joint_continuous.comp harg
    exact spectralProfile_bound (𝓕 f) hF _ hP t (max t 0)
      (fun p=>retarded_uniform (frequency p) m t) y
  refine ⟨(integrable_const _).mono'
    (actual_spatial_impulse_measurable f hFM t y).aestronglyMeasurable (.of_forall hB),?_⟩
  intro hy
  have hZ : ∀ᵐ m ∂P.mu, spatialImpulse m f t y=0 := P.gap.mono (fun m hm=>
    actual_minkowski_fibre_has_spatial_support m (P.gap_pos.le.trans hm) f hfc hf hF K hk t y hy)
  rw [integral_congr_ae hZ,integral_zero]

/-- Superposition of the same genuine massive spatial impulse
responses against a physical time-local relative drive. -/
def physicalRetardedSuperposition (P : PositiveShearMeasure)
    (src : ℝ→Space3→ℂ) (t : ℝ) (x : Space3) : ℂ :=
  ∫ r in Icc 0 t, ∫ m, spatialImpulse m (src r) (t-r) x ∂P.mu

theorem actual_minkowski_forced_record_exterior (S : SpectralPort ι) (δ x a b : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (src : ℝ→Space3→ℂ)
    (K : ℝ→Set Space3) (t : ℝ) (y : Space3)
    (hfc : ∀ r∈Icc 0 t, Continuous (src r))
    (hf : ∀ r∈Icc 0 t, Integrable (src r))
    (hF : ∀ r∈Icc 0 t, Integrable (𝓕 (src r)))
    (hK : ∀ r∈Icc 0 t, ∀ x∉K r, src r x=0)
    (hFuture : ∀ r∈Icc 0 t, (t-r,y)∉future (K r)) :
    physicalRetardedSuperposition (actualPoleMeasure S x a b δ hd hg) src t y=0 := by
  unfold physicalRetardedSuperposition
  rw [setIntegral_congr_fun measurableSet_Icc (g:=fun _ : ℝ=>(0:ℂ))]
  · exact integral_zero ℝ ℂ
  · intro r hr
    exact (actual_minkowski_record_spatial_assembly S δ x a b hd hg (src r)
      (hfc r hr) (hf r hr) (hF r hr) (K r) (hK r hr) (t-r) y).2 (hFuture r hr)

#print axioms constant_mass_duhamel
#print axioms actual_minkowski_fibre_has_spatial_support
#print axioms actual_spatial_impulse_measurable
#print axioms actual_minkowski_record_spatial_assembly
#print axioms actual_minkowski_forced_record_exterior
end
end SAQG.Full.Dynamics.Section16MinkowskiCausalAssembly
