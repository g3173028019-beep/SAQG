import Foundation.WessZuminoRegularSheets
import Foundation.WessZuminoSignedSheet

/-! Combining actual compact regular preimage geometry with the signed
Jacobian. This gives the genuine integer localized integral of a
normalized smooth test form over the entire original compact set,
not only a selected collection of sheets. Replacing a general
Cartan density by this bump on a joined closed cycle is separate. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory Function
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem wzCompactRegular_uniformInteger (f : Real3 → Real3) (D K : Set Real3)
    (hD : IsOpen D) (hKD : K ⊆ D) (hK : IsCompact K) (hf : ContDiffOn ℝ 1 f D)
    (y : Real3) (B₀ : Set Real3) (hB₀ : IsOpen B₀) (hy₀ : y ∈ B₀)
    (hreg : ∀ x ∈ K, f x = y → x ∈ interior K ∧ (fderiv ℝ f x).det ≠ 0) :
    ∃ B : Set Real3, IsOpen B ∧ y ∈ B ∧ B ⊆ B₀ ∧
      ∃ m : ℤ, ∀ g : Real3 → ℝ, Continuous g → Function.support g ⊆ B →
        (∫ z in B,g z) = 1 →
        (∫ x in K,(fderiv ℝ f x).det * g (f x)) = (m : ℝ) := by
  classical
  obtain ⟨hP,B,hB,hy,hBsub,S,ε,hS,hDisj,hCover⟩ :=
    wzRegularCompact_exactSheets f D K hD hKD hK hf y B₀ hB₀ hy₀ hreg
  letI : Fintype (wzRegularPreimage f K y) := hP.fintype
  refine ⟨B,hB,hy,hBsub,∑ a, ε a,?_⟩
  intro g hg hgs hg1
  let L (x : Real3) := fderiv ℝ f x
  let Q (x : Real3) := (L x).det * g (f x)
  have hdet : ContinuousOn (fun x => (L x).det) D :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hf.fderiv_of_isOpen (m := 0) hD (by decide)).continuousOn)
  have hQ : IntegrableOn Q K :=
    (((hdet.mul (hg.comp_continuousOn hf.continuousOn)).mono hKD).integrableOn_compact hK)
  have hSheet (a : wzRegularPreimage f K y) : IntegrableOn Q (S a) :=
    hQ.mono_set ((hS a).2.2.1.trans interior_subset)
  have hDer (a : wzRegularPreimage f K y) (x : Real3) (hx : x ∈ S a) :
      HasFDerivWithinAt f (L x) (S a) x := by
    have hdx := hKD (interior_subset ((hS a).2.2.1 hx))
    exact ((hf.contDiffAt (hD.mem_nhds hdx)).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt
  have hJac := wzFiniteSignedSheets_integral f L g S B
    (fun a => (hS a).1.measurableSet) hDisj hDer
    (fun a => (hS a).2.2.2.1) (fun a => (hS a).2.2.2.2.1) ε
    (fun a => (hS a).2.2.2.2.2.2) hSheet hg1
  let P := D ∩ f ⁻¹' B
  have hPopen : IsOpen P := hf.continuousOn.isOpen_inter_preimage hD hB
  have hPk : K ∩ P = K ∩ f ⁻¹' B := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hKD h.1,h.2⟩⟩
  have hp : (∫ x in K,Q x) = ∫ x in K,P.indicator Q x := by
    apply setIntegral_congr_fun hK.isClosed.measurableSet
    intro x hx
    by_cases hfx : f x ∈ B
    · rw [indicator_of_mem (show x ∈ P from ⟨hKD hx,hfx⟩)]
    · have hz : g (f x) = 0 := by
         by_contra hn
         exact hfx (hgs hn)
      rw [indicator_of_notMem (fun h : x ∈ P => hfx h.2)]
      change (L x).det * g (f x) = 0
      rw [hz,mul_zero]
  rw [setIntegral_indicator hPopen.measurableSet,hPk,hCover] at hp
  exact hp.trans hJac

/-- One normalized test form works on the same genuine regular target
neighborhood for *all* pieces: arbitrary independent choices of bumps
cannot substitute for this common localization. -/
theorem wzCompactRegular_familyWeightedInteger {ι : Type*} [Fintype ι]
    (f : ι → Real3 → Real3) (D K : ι → Set Real3)
    (hD : ∀ i, IsOpen (D i)) (hKD : ∀ i, K i ⊆ D i) (hK : ∀ i, IsCompact (K i))
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) (D i)) (y : Real3)
    (B₀ : Set Real3) (hB₀ : IsOpen B₀) (hy₀ : y ∈ B₀)
    (hreg : ∀ i x, x ∈ K i → f i x = y →
      x ∈ interior (K i) ∧ (fderiv ℝ (f i) x).det ≠ 0)
    (c : ι → ℤ) :
    ∃ B : Set Real3, IsOpen B ∧ y ∈ B ∧ B ⊆ B₀ ∧
      ∃ g : Real3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
        Function.support g ⊆ B ∧ (∫ z in B,g z) = 1 ∧
        ∃ m : ℤ, (∑ i,(c i : ℝ)*∫ x in K i,(fderiv ℝ (f i) x).det*g (f i x)) = (m : ℝ) := by
  classical
  have hex i := wzCompactRegular_uniformInteger (f i) (D i) (K i)
    (hD i) (hKD i) (hK i) (hf i) y B₀ hB₀ hy₀ (hreg i)
  choose A hA hyA _hA0 m hm using hex
  let B := B₀ ∩ ⋂ i, A i
  have hB : IsOpen B := hB₀.inter (isOpen_iInter_of_finite hA)
  have hy : y ∈ B := ⟨hy₀,mem_iInter.2 hyA⟩
  obtain ⟨g,hg,hgc,hgs,hg1⟩ := wzNormalizedBump_in_open B hB y hy
  have hgis (C : Set Real3) (hC : Function.support g ⊆ C) : (∫ x in C,g x) = ∫ x,g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      by_contra hn
      exact hx (hC hn))
  have hgGlobal : (∫ x,g x) = 1 := (hgis B hgs).symm.trans hg1
  have hsub (i : ι) : Function.support g ⊆ A i :=
    hgs.trans (fun _ hx => mem_iInter.mp hx.2 i)
  have hI (i : ι) : (∫ x in K i,(fderiv ℝ (f i) x).det*g (f i x)) = (m i : ℝ) :=
    hm i g hg.continuous (hsub i) ((hgis (A i) (hsub i)).trans hgGlobal)
  refine ⟨B,hB,hy,inter_subset_left,g,hg,hgc,hgs,hg1,∑ i,c i*m i,?_⟩
  simp only [hI,Int.cast_sum,Int.cast_mul]

end SAQG.Foundation.WessZumino
