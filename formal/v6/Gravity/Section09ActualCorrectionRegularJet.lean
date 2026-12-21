import Gravity.MaterialActualTameNativeAxial
import Gravity.MaterialActualNativeJointComputed
import Gravity.MaterialActualTameMetricCoefficients

/-! The actual six denominators of the ten-row plus axial correction. We
leave matrix entries as real output coordinates; no compact inverse bound
is imposed as new physical data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Filter Matrix
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.Elementwise
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark
  actualMaterialGramArray actualMaterialNineNormalMatrix offsetDecodedMatrix
  nativeComputedMissing actualMaterialRaisedSymbols actualMaterialDensityOmega
abbrev NativeCorrectionRegularJet :=
  MaterialSmallMatrix × (MaterialSmallMatrix × (Matrix (Fin 9) (Fin 9) ℝ ×
    (Matrix (Fin 13) (Fin 13) ℝ × ((Fin 3→ℝ) × (Fin 2→Fin 2→ℝ)))))

def correctionAbsoluteCurl (u : NativeCorrectionRegularJet) : ℝ :=
  ∑ j, u.2.2.2.2.1 j ^ 2

def correctionAxialDet (u : NativeCorrectionRegularJet) : ℝ :=
  u.2.2.2.2.2 0 0 * u.2.2.2.2.2 1 1 - u.2.2.2.2.2 0 1 * u.2.2.2.2.2 1 0

def correctionDenominator (u : NativeCorrectionRegularJet) : Fin 6→ℝ :=
  ![u.1.det, u.2.1.det, u.2.2.1.det, u.2.2.2.1.det,
    correctionAbsoluteCurl u, correctionAxialDet u]

def nativeCorrectionRegularTube : Set NativeCorrectionRegularJet :=
  {u | ∀ j, correctionDenominator u j ≠ 0}

def actualNativeCorrectionRegularJet (p : ChartParameters)
    (d : Fin 4→MovingInput) (N : MovingInput→Fin 9→Tangent)
    (z : MovingInput→MovingInput×MovingInput) (dy : MovingInput)
    (Xt Xz : MovingInput→MovingInput) (q : MovingInput) : NativeCorrectionRegularJet :=
  let C := nativeComputedMissing p d N
  let Γ := actualMaterialRaisedSymbols p.κ (movingLaboratory p) (movingU p) (movingInv p) d
  let Ω := actualMaterialDensityOmega d C Γ
  let P := covectorP (movingActualMark p) (z q)
  let Q := actualTameNativeAngularQ p z dy q
  (actualMaterialGramArray p.κ (movingLaboratory p) (movingU p) (movingInv p) d q,
    C q, actualMaterialNineNormalMatrix p.κ (movingLaboratory p) (movingU p)
      (movingInv p) q d (N q), offsetDecodedMatrix p q,
    fun j => materialActualCurl (d 0) (d j.succ) (fun x=>Ω x 0) (fun x=>Ω x j.succ) q,
    ![![P (Xt q), P (Xz q)], ![Q (Xt q), Q (Xz q)]])

theorem original_actual_native_correction_denominators_exact
    (p : ChartParameters) (d : Fin 4→MovingInput) (N : MovingInput→Fin 9→Tangent)
    (z : MovingInput→MovingInput×MovingInput) (dy : MovingInput)
    (Xt Xz : MovingInput→MovingInput) (q : MovingInput) :
    let u := actualNativeCorrectionRegularJet p d N z dy Xt Xz q
    correctionDenominator u =
      ![(actualMaterialGramArray p.κ (movingLaboratory p) (movingU p) (movingInv p) d q).det,
        (nativeComputedMissing p d N q).det,
        (actualMaterialNineNormalMatrix p.κ (movingLaboratory p) (movingU p) (movingInv p)
          q d (N q)).det, (offsetDecodedMatrix p q).det,
        actualMetricCurlDenominator d (nativeComputedMissing p d N)
          (actualMaterialRaisedSymbols p.κ (movingLaboratory p) (movingU p) (movingInv p) d) q,
        actualTameNativeAxialDet p z dy Xt Xz q] := by
  rfl

private theorem six_nonzero_rows (a b c d e f : ℝ)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0) (he : e≠0) (hf : f≠0) :
    ∀ j : Fin 6, ![a,b,c,d,e,f] j≠0 := by
  intro j
  fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf

theorem original_actual_native_correction_regular_jet
    (p : ChartParameters) (d : Fin 4→MovingInput) (N : MovingInput→Fin 9→Tangent)
    (z : MovingInput→MovingInput×MovingInput) (dy : MovingInput)
    (Xt Xz : MovingInput→MovingInput) (q : MovingInput)
    (A : OriginalNativeAxialCollarData p d N q)
    (axial : actualTameNativeAxialDet p z dy Xt Xz q≠0) :
    actualNativeCorrectionRegularJet p d N z dy Xt Xz q ∈ nativeCorrectionRegularTube := by
  change ∀ j, correctionDenominator (actualNativeCorrectionRegularJet p d N z dy Xt Xz q) j≠0
  rw [original_actual_native_correction_denominators_exact]
  exact six_nonzero_rows _ _ _ _ _ _ A.gramRegular.self_of_nhds A.CRegular.self_of_nhds
    A.normalRank.self_of_nhds A.decoderRegular.self_of_nhds A.curlRegular axial

private theorem correction_det_contDiff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : NativeCorrectionRegularJet→Matrix ι ι ℝ)
    (hA : ∀ i k,ContDiff ℝ ∞ (fun x=>A x i k)) :
    ContDiff ℝ ∞ (fun x=>(A x).det) :=
  contDiff_iff_contDiffAt.mpr (fun u=>MaterialSmoothRows.det (A:=A) (q:=u)
    (fun i k=>(hA i k).contDiffAt))

private theorem correction_vec_contDiff_cons {n : ℕ}
    {a : NativeCorrectionRegularJet→ℝ} {b : NativeCorrectionRegularJet→Fin n→ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ∀ j,ContDiff ℝ ∞ (fun x=>b x j)) (j : Fin (n+1)) :
    ContDiff ℝ ∞ (fun x=>Fin.cons (α:=fun _ : Fin (n+1)=>ℝ) (a x) (b x) j) := by
  cases j using Fin.cases with
  | zero => exact ha
  | succ j => exact hb j

theorem original_native_correction_denominator_smooth (j : Fin 6) :
    ContDiff ℝ ∞ (fun u=>correctionDenominator u j) := by
  have A : ContDiff ℝ ∞ (fun u : NativeCorrectionRegularJet=>u.1.det) :=
    correction_det_contDiff Prod.fst (fun i k=>(contDiff_apply_apply ℝ i k).comp contDiff_fst)
  have B : ContDiff ℝ ∞ (fun u : NativeCorrectionRegularJet=>u.2.1.det) :=
    correction_det_contDiff (fun x=>x.2.1) (fun i k=>(contDiff_apply_apply ℝ i k).comp contDiff_snd.fst)
  have C : ContDiff ℝ ∞ (fun u : NativeCorrectionRegularJet=>u.2.2.1.det) :=
    correction_det_contDiff (fun x=>x.2.2.1)
      (fun i k=>(contDiff_apply_apply ℝ i k).comp contDiff_snd.snd.fst)
  have D : ContDiff ℝ ∞ (fun u : NativeCorrectionRegularJet=>u.2.2.2.1.det) :=
    correction_det_contDiff (fun x=>x.2.2.2.1)
      (fun i k=>(contDiff_apply_apply ℝ i k).comp contDiff_snd.snd.snd.fst)
  have E : ContDiff ℝ ∞ correctionAbsoluteCurl :=
    ContDiff.sum (s:=Finset.univ) (fun k _=>
      ((contDiff_apply ℝ (fun _ : Fin 3=>ℝ) k).comp contDiff_snd.snd.snd.snd.fst).pow 2)
  have V (i k : Fin 2) : ContDiff ℝ ∞ (fun x : NativeCorrectionRegularJet=>x.2.2.2.2.2 i k) :=
    (contDiff_apply_apply ℝ i k).comp contDiff_snd.snd.snd.snd.snd
  have F : ContDiff ℝ ∞ correctionAxialDet := ((V 0 0).mul (V 1 1)).sub ((V 0 1).mul (V 1 0))
  exact correction_vec_contDiff_cons A (correction_vec_contDiff_cons B
    (correction_vec_contDiff_cons C (correction_vec_contDiff_cons D
      (correction_vec_contDiff_cons E (correction_vec_contDiff_cons F (fun i=>i.elim0)))))) j

theorem original_native_correction_regular_tube_open : IsOpen nativeCorrectionRegularTube := by
  have E : nativeCorrectionRegularTube =
      (⋂ j : Fin 6, (fun u=>correctionDenominator u j) ⁻¹' ({0}ᶜ : Set ℝ)) := by
    ext u
    simp [nativeCorrectionRegularTube]
  rw [E]
  exact isOpen_iInter_of_finite (fun j=>isClosed_singleton.isOpen_compl.preimage
    (original_native_correction_denominator_smooth j).continuous)

/-- A single positive physical margin for every point of the compact
regular jet image and for every one of its six true denominators. The
margin persists on a common open jet neighborhood. -/
theorem original_native_correction_regular_compact_margin
    (K : Set NativeCorrectionRegularJet) (hK : IsCompact K) (regular : K⊆nativeCorrectionRegularTube) :
    ∃ δ : ℝ, 0<δ ∧ ∃ U, IsOpen U ∧ K⊆U ∧
      ∀ u∈U, ∀ j, δ < |correctionDenominator u j| := by
  let V (n : ℕ) : Set NativeCorrectionRegularJet :=
    ⋂ j : Fin 6, (fun u=>|correctionDenominator u j|) ⁻¹' Ioi (1/(n+1:ℝ))
  have HO (n : ℕ) : IsOpen (V n) := isOpen_iInter_of_finite (fun j=>isOpen_Ioi.preimage
    (original_native_correction_denominator_smooth j).continuous.abs)
  have mono : Monotone V := by
    intro m n hm u hu
    simp only [V, mem_iInter, mem_preimage, mem_Ioi] at hu ⊢
    have Hmn : (m:ℝ)+1≤(n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hm
    exact fun j=>(one_div_le_one_div_of_le (by positivity) Hmn).trans_lt (hu j)
  have cover : K⊆⋃ n,V n := by
    intro u hu
    have H (j) : ∃ n : ℕ, (1/(n+1:ℝ)) < |correctionDenominator u j| := by
      have p := abs_pos.mpr (regular hu j)
      obtain ⟨n,hn⟩ := exists_nat_gt (1 / |correctionDenominator u j|)
      refine ⟨n, (div_lt_iff₀ (by positivity)).mpr ?_⟩
      have S := (div_lt_iff₀ p).mp hn
      nlinarith
    choose n hn using H
    let N := Finset.univ.sup n
    refine mem_iUnion.mpr ⟨N, ?_⟩
    simp only [V, mem_iInter, mem_preimage, mem_Ioi]
    intro j
    have Q : n j≤N := Finset.le_sup (f:=n) (Finset.mem_univ j)
    have HQ : (n j:ℝ)+1≤(N:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ Q
    exact (one_div_le_one_div_of_le (by positivity) HQ).trans_lt (hn j)
  obtain ⟨n,hn⟩ := hK.elim_directed_cover V HO cover
    (fun i j=>⟨max i j,mono (le_max_left _ _),mono (le_max_right _ _)⟩)
  exact ⟨1/(n+1:ℝ), by positivity, V n, HO n, hn, fun _ hu j=>(mem_iInter.mp hu j)⟩

#print axioms original_actual_native_correction_denominators_exact
#print axioms original_actual_native_correction_regular_jet
#print axioms original_native_correction_denominator_smooth
#print axioms original_native_correction_regular_tube_open
#print axioms original_native_correction_regular_compact_margin
end SAQG.Sections.Gravity.MaterialGramConnection
