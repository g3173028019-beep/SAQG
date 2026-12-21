import Dynamics.RingKineticSpectrum

/-! Physical antiperiodic spectra are the odd subseries of the
doubled periodic spectrum. The Poisson image phases are applied only
after absolute convergence, so both boundary conditions have the
same local subtraction with the same normalization. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics

private def kineticIntParity : Bool × ℤ ≃ ℤ where
  toFun q := if q.1 then 2*q.2+1 else 2*q.2
  invFun n := (if n%2=0 then false else true,n/2)
  left_inv := by
    rintro ⟨b,n⟩
    cases b
    · change (if (2*n)%2=0 then false else true,(2*n)/2) = (false,n)
      rw [ite_eq_left (by omega : (2*n)%2=0)]
      congr 1
      omega
    · change (if (2*n+1)%2=0 then false else true,(2*n+1)/2) = (true,n)
      rw [ite_eq_right (by omega : (2*n+1)%2≠0)]
      congr 1
      omega
  right_inv := by
    intro n
    change (if (if n%2=0 then false else true) then 2*(n/2)+1 else 2*(n/2)) = n
    by_cases h : n%2=0 <;> simp [h] <;> omega

private theorem kinetic_tsum_parity (f : ℤ → ℝ) (hf : Summable f) :
    (∑' z : ℤ, f z) = (∑' n : ℤ, f (2*n)) + ∑' n : ℤ, f (2*n+1) := by
  let F := f ∘ kineticIntParity
  have hF : Summable F := hf.comp_injective kineticIntParity.injective
  calc
    _ = ∑' q : Bool × ℤ, F q := (kineticIntParity.tsum_eq f).symm
    _ = ∑' b : Bool, ∑' n : ℤ, F (b,n) := hF.tsum_prod
    _ = _ := by
      rw [tsum_fintype,Fintype.sum_bool]
      simp only [F,Function.comp_apply,kineticIntParity,Equiv.coe_fn_mk,Bool.false_eq_true,↓reduceIte]
      ring

private theorem kinetic_axial_parity (l : ℝ) (n : ℤ) :
    periodicAxialMomentum (2*l) (2*n) = periodicAxialMomentum l n ∧
      periodicAxialMomentum (2*l) (2*n+1) = antiperiodicAxialMomentum l n := by
  unfold periodicAxialMomentum antiperiodicAxialMomentum
  push_cast
  constructor <;> field_simp

theorem kinetic_antiperiodic_from_periodic (f : ℝ → ℝ) (E : ℝ → ℝ) (l : ℝ)
    (hl : 0 < l)
    (H : ∀ r > 0, HasSum (fun n : ℤ => r⁻¹*f (periodicAxialMomentum r n)) (E r)) :
    HasSum (fun n : ℤ => l⁻¹*f (antiperiodicAxialMomentum l n)) (2*E (2*l)-E l) := by
  let F := fun n : ℤ => (2*l)⁻¹*f (periodicAxialMomentum (2*l) n)
  let G := fun n : ℤ => l⁻¹*f (antiperiodicAxialMomentum l n)
  let P := fun n : ℤ => l⁻¹*f (periodicAxialMomentum l n)
  have hf : HasSum F (E (2*l)) := H _ (by positivity)
  have hp : HasSum P (E l) := H _ hl
  have hP (n : ℤ) : P n = 2*F (2*n) := by
    unfold P F
    rw [(kinetic_axial_parity l n).1]
    field_simp [hl.ne']
  have hG (n : ℤ) : G n = 2*F (2*n+1) := by
    unfold G F
    rw [(kinetic_axial_parity l n).2]
    field_simp [hl.ne']
  have hgS : Summable G := by
    change Summable (fun n : ℤ => G n)
    simp_rw [hG]
    exact (hf.summable.comp_injective (show Function.Injective (fun n : ℤ => 2*n+1) by
      intro m n h; change 2*m+1=2*n+1 at h; omega)).mul_left 2
  have heq : (∑' n, G n) = 2*E (2*l)-E l := by
    have J := kinetic_tsum_parity F hf.summable
    have P' : (∑' n, P n) = 2*(∑' n, F (2*n)) := by simp_rw [hP,tsum_mul_left]
    have G' : (∑' n, G n) = 2*(∑' n, F (2*n+1)) := by simp_rw [hG,tsum_mul_left]
    rw [hp.tsum_eq] at P'
    rw [hf.tsum_eq] at J
    linarith
  exact heq ▸ hgS.hasSum

theorem kineticPair_antiperiodic_hasSum (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    HasSum (fun n : ℤ => l⁻¹*kineticPairMode m (antiperiodicAxialMomentum l n))
      (kineticPairRing m hm Real.pi l) := by
  have H := kinetic_antiperiodic_from_periodic (kineticPairMode m) (kineticPairRing m hm 0)
    l hl (fun r hr => kineticPair_periodic_hasSum m r hm hr)
  convert H using 1
  unfold kineticPairRing
  rw [ring_antiperiodic_image_doubling _ l hl]
  ring

theorem kineticScalar_antiperiodic_hasSum (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    HasSum (fun n : ℤ => l⁻¹*kineticScalarMode m (antiperiodicAxialMomentum l n))
      (kineticScalarRing m hm Real.pi l) := by
  have H := kinetic_antiperiodic_from_periodic (kineticScalarMode m) (kineticScalarRing m hm 0)
    l hl (fun r hr => kineticScalar_periodic_hasSum m r hm hr)
  convert H using 1
  unfold kineticScalarRing
  rw [ring_antiperiodic_image_doubling _ l hl]
  ring

theorem kineticMajorana_antiperiodic_hasSum (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    HasSum (fun n : ℤ => l⁻¹*kineticMajoranaMode m (antiperiodicAxialMomentum l n))
      (kineticMajoranaRing m hm Real.pi l) := by
  have H := (kineticPair_antiperiodic_hasSum m l hm hl).sub
    (kineticScalar_antiperiodic_hasSum m l hm hl)
  convert H using 1
  · funext n
    simp only [kineticPairMode_split _ _ hm]
    ring
  · rfl

theorem kineticPair_image_hasSum (m θ l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    HasSum (fun w : ℤ => Real.cos ((w:ℝ)*θ)*kineticPairImage m hm w l)
      (kineticPairRing m hm θ l) := by
  have hs := windingEnergy_summable (kineticPairHeat m hm) θ l hl
  have H := hs.hasSum.mul_left (m^2/(8*Real.pi))
  convert H using 1
  · funext w
    unfold kineticPairImage
    ring
  · unfold kineticPairRing ringImageEnergy
    ring

theorem kineticScalar_image_hasSum (m θ l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    HasSum (fun w : ℤ => Real.cos ((w:ℝ)*θ)*kineticScalarImage m hm w l)
      (kineticScalarRing m hm θ l) := by
  have hs := windingEnergy_summable (kineticScalarHeat m hm) θ l hl
  have H := hs.hasSum.mul_left (m^4/(12*Real.pi))
  convert H using 1
  · funext w
    unfold kineticScalarImage
    ring
  · unfold kineticScalarRing ringImageEnergy
    ring

theorem kineticMajorana_image_hasSum (m θ l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    HasSum (fun w : ℤ => Real.cos ((w:ℝ)*θ)*kineticMajoranaImage m hm w l)
      (kineticMajoranaRing m hm θ l) := by
  have H := (kineticPair_image_hasSum m θ l hm hl).sub (kineticScalar_image_hasSum m θ l hm hl)
  convert H using 1
  · funext w
    unfold kineticMajoranaImage
    ring
  · rfl

private theorem kinetic_remove_zero {f : ℤ → ℝ} {s : ℝ} (H : HasSum f s) :
    HasSum (fun w => if w=0 then 0 else f w) (s-f 0) := by
  have h0 : HasSum (fun w : ℤ => if w=0 then f 0 else 0) (f 0) := hasSum_ite_eq 0 (f 0)
  convert H.sub h0 using 1
  funext w
  by_cases hw : w=0 <;> simp [hw]

theorem kineticScalar_subtracted_hasSum (m θ l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    HasSum (fun w : ℤ => if w=0 then 0 else Real.cos ((w:ℝ)*θ)*kineticScalarImage m hm w l)
      (kineticScalarRing m hm θ l-1/(12*Real.pi)) := by
  simpa only [Int.cast_zero,zero_mul,Real.cos_zero,one_mul,kineticScalarImage_zero] using
    kinetic_remove_zero (kineticScalar_image_hasSum m θ l hm hl)

theorem kineticMajorana_subtracted_hasSum (m θ l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    HasSum (fun w : ℤ => if w=0 then 0 else Real.cos ((w:ℝ)*θ)*kineticMajoranaImage m hm w l)
      (kineticMajoranaRing m hm θ l-1/(24*Real.pi)) := by
  simpa only [Int.cast_zero,zero_mul,Real.cos_zero,one_mul,kineticMajoranaImage_zero] using
    kinetic_remove_zero (kineticMajorana_image_hasSum m θ l hm hl)

/-- Fixed one-plus-three copy weights insert the literal seam
coefficient without changing either sector's mass or contact. -/
theorem kineticQuartet_subtracted_hasSum (f : ℤ → ℝ) (Z₀ Zπ C : ℝ)
    (h₀ : HasSum (fun w : ℤ => if w=0 then 0 else Real.cos ((w:ℝ)*0)*f w) (Z₀-C))
    (hπ : HasSum (fun w : ℤ => if w=0 then 0 else Real.cos ((w:ℝ)*Real.pi)*f w) (Zπ-C)) :
    HasSum (fun w : ℤ => if w=0 then 0 else seamWindingWeight w*f w)
      ((Z₀+3*Zπ)/4-C) := by
  have H := (h₀.add (hπ.mul_left 3)).mul_left (1/4 : ℝ)
  convert H using 1
  · funext w
    by_cases hw : w=0
    · simp [hw]
    · simp only [hw,↓reduceIte,mul_zero,Real.cos_zero,one_mul,seamWindingWeight]
      ring
  · ring

theorem kineticScalarQuartet_subtracted_hasSum (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    HasSum (fun w : ℤ => if w=0 then 0 else seamWindingWeight w*kineticScalarImage m hm w l)
      ((kineticScalarRing m hm 0 l+3*kineticScalarRing m hm Real.pi l)/4-1/(12*Real.pi)) :=
  kineticQuartet_subtracted_hasSum _ _ _ _
    (kineticScalar_subtracted_hasSum m 0 l hm hl) (kineticScalar_subtracted_hasSum m Real.pi l hm hl)

theorem kineticMajoranaQuartet_subtracted_hasSum (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    HasSum (fun w : ℤ => if w=0 then 0 else seamWindingWeight w*kineticMajoranaImage m hm w l)
      ((kineticMajoranaRing m hm 0 l+3*kineticMajoranaRing m hm Real.pi l)/4-1/(24*Real.pi)) :=
  kineticQuartet_subtracted_hasSum _ _ _ _
    (kineticMajorana_subtracted_hasSum m 0 l hm hl) (kineticMajorana_subtracted_hasSum m Real.pi l hm hl)

theorem kineticImageEnergy_physical_atTop (P : PositiveRingHeat) (anti : Bool) :
    Tendsto (ringImageEnergy P (if anti then Real.pi else 0)) atTop
      (𝓝 (infiniteRingDensity P)) := by
  have hJ : Tendsto (ringImageEnergy P 0) atTop (𝓝 (infiniteRingDensity P)) := by
    have hC : Tendsto (fun _ : ℝ => infiniteRingDensity P) atTop
        (𝓝 (infiniteRingDensity P)) := tendsto_const_nhds
    have H := hC.add (periodicImageExcess_atTop P)
    simp only [add_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
    exact (periodicEnergy_split P l hl).symm
  cases anti
  · exact hJ
  · have h2 := hJ.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
    have H := (h2.const_mul 2).sub hJ
    rw [show 2*infiniteRingDensity P-infiniteRingDensity P = infiniteRingDensity P by ring] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
    exact (ring_antiperiodic_image_doubling P l hl).symm

theorem kineticScalarRing_physical_atTop (m : ℝ) (hm : 0 < m) (anti : Bool) :
    Tendsto (kineticScalarRing m hm (if anti then Real.pi else 0)) atTop
      (𝓝 (1/(12*Real.pi))) := by
  have H := (kineticImageEnergy_physical_atTop (kineticScalarHeat m hm) anti).const_mul (2*m^4/3)
  have h0 : (2*m^4/3)*infiniteRingDensity (kineticScalarHeat m hm) = kineticScalarImage m hm 0 0 := by
    unfold infiniteRingDensity kineticScalarImage ringImage ringImageBody ringRadius
    simp only [Int.cast_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,neg_zero,Real.exp_zero,mul_one]
    ring
  rw [h0,kineticScalarImage_zero] at H
  exact H

theorem kineticMajoranaRing_physical_atTop (m : ℝ) (hm : 0 < m) (anti : Bool) :
    Tendsto (kineticMajoranaRing m hm (if anti then Real.pi else 0)) atTop
      (𝓝 (1/(24*Real.pi))) := by
  have H := (kineticImageEnergy_physical_atTop (kineticPairHeat m hm) anti).const_mul (m^2)
  have h0 : m^2*infiniteRingDensity (kineticPairHeat m hm) = kineticPairImage m hm 0 0 := by
    unfold infiniteRingDensity kineticPairImage ringImage ringImageBody ringRadius
    simp only [Int.cast_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,neg_zero,Real.exp_zero,mul_one]
    ring
  rw [h0,kineticPairImage_zero] at H
  have H' := H.sub (kineticScalarRing_physical_atTop m hm anti)
  rw [show (1:ℝ)/(8*Real.pi)-1/(12*Real.pi) = 1/(24*Real.pi) by ring] at H'
  exact H'

/-- The fixed proper-mass channel of an actual loaded eigenlevel;
the preceding `loadedPort.mass` is a squared-mass eigenvalue. This
does not replace the shear pair weights by kinetic multiplicities. -/
def loadedKineticMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i : ι) : ℝ :=
  Real.sqrt ((loadedPort S c hc).mass i)

theorem loadedKineticMass_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i : ι) :
    0 < loadedKineticMass S c hc i :=
  Real.sqrt_pos.2 ((loadedPort S c hc).positive i)

theorem loadedKineticMass_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i : ι) :
    loadedKineticMass S c hc i ^2 = (loadedPort S c hc).mass i :=
  Real.sq_sqrt ((loadedPort S c hc).positive i).le

def kineticTwistedMomentum (anti : Bool) (l : ℝ) : ℤ → ℝ :=
  if anti then antiperiodicAxialMomentum l else periodicAxialMomentum l

def kineticTwistAngle (anti : Bool) : ℝ := if anti then Real.pi else 0

/-- For each actual distinct loaded level, the level's own fixed
mass enters the original normalizations and both uncut sums. The
physical input decides which level and species occupy this circle. -/
theorem loadedKineticLevel_hasSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SpectralPort ι) (c l : ℝ) (hc : 0 ≤ c) (i : ι) (hl : 0 < l) (anti : Bool) :
    let m := loadedKineticMass S c hc i
    let hm := loadedKineticMass_pos S c hc i
    let θ := kineticTwistAngle anti
    HasSum (fun n : ℤ => l⁻¹*kineticScalarMode m (kineticTwistedMomentum anti l n))
        (kineticScalarRing m hm θ l) ∧
      HasSum (fun n : ℤ => l⁻¹*kineticMajoranaMode m (kineticTwistedMomentum anti l n))
        (kineticMajoranaRing m hm θ l) := by
  dsimp only
  cases anti
  · constructor
    · exact kineticScalar_periodic_hasSum _ l (loadedKineticMass_pos S c hc i) hl
    · exact kineticMajorana_periodic_hasSum _ l (loadedKineticMass_pos S c hc i) hl
  · constructor
    · exact kineticScalar_antiperiodic_hasSum _ l (loadedKineticMass_pos S c hc i) hl
    · exact kineticMajorana_antiperiodic_hasSum _ l (loadedKineticMass_pos S c hc i) hl

#print axioms kineticScalar_antiperiodic_hasSum
#print axioms kineticMajorana_antiperiodic_hasSum
#print axioms loadedKineticLevel_hasSum
#print axioms kineticScalar_subtracted_hasSum
#print axioms kineticMajorana_subtracted_hasSum
#print axioms kineticMajoranaQuartet_subtracted_hasSum
#print axioms kineticMajoranaRing_physical_atTop
end SAQG.Full.Dynamics
