import Foundation.ReverseLongitudinalStress
import Foundation.CartanOpenFlux
import Foundation.NullEmbeddingPolyakov

/-! Source §3, lines 631–649. Reconstruction on the actual intrinsic
auxiliary-null chart. The Christoffel term comes from the same metric's
torsion-free metric-compatible connection. A local chart is supplied;
this file does not purport to establish smooth null-chart existence. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino
noncomputable section

def intrinsicNullQ (Q : NullTargetMetric NullEmbedChart) (p : NullEmbedChart) : Sym2 ℝ :=
  nullEmbedMetricGram Q id p

theorem intrinsicNullQ_entries (Q : NullTargetMetric NullEmbedChart) (p : NullEmbedChart) :
    intrinsicNullQ Q p =
      ⟨Q.metric p nullU nullU,Q.metric p nullU nullV,Q.metric p nullV nullV⟩ := by
  simp [intrinsicNullQ,nullEmbedMetricGram,nullEmbedJet]

def reverseDensitizedDivergence (Q : NullTargetMetric NullEmbedChart)
    (M : NullEmbedChart→Sym2 ℝ) (p : NullEmbedChart) : NullEmbedChart :=
  (dR (fun x=>(M x).tt) p nullU+dR (fun x=>(M x).ts) p nullV) • nullU +
    (dR (fun x=>(M x).ts) p nullU+dR (fun x=>(M x).ss) p nullV) • nullV +
    (M p).tt • Q.conn p nullU nullU +
    (2*(M p).ts) • Q.conn p nullU nullV +
    (M p).ss • Q.conn p nullV nullV

theorem reverse_conservation_is_identity_wave (Q : NullTargetMetric NullEmbedChart)
    (M : NullEmbedChart→Sym2 ℝ) (hM : ∀ p, M p=regularNullAuxiliary)
    (p : NullEmbedChart) :
    reverseDensitizedDivergence Q M p =
      -(2:ℝ) • nullEmbedCov Q id (fun x=>nullEmbedJet id x nullU) p nullV := by
  have E : M=fun _=>regularNullAuxiliary := funext hM
  rw [E,reverseDensitizedDivergence]
  rw [Q.torsionFree p nullU nullV]
  simp [reverseDensitizedDivergence,regularNullAuxiliary,dR,
    nullEmbedCov,nullEmbedJet]

theorem real_intrinsic_null_profiles_separate (Q : NullTargetMetric NullEmbedChart)
    (H : ∀ p, Q.conn p nullU nullV=0) :
    (∀ u v, (intrinsicNullQ Q (u,v)).tt=(intrinsicNullQ Q (u,0)).tt) ∧
      (∀ u v, (intrinsicNullQ Q (u,v)).ss=(intrinsicNullQ Q (0,v)).ss) := by
  have dU (p : NullEmbedChart) : dR (fun z=>(intrinsicNullQ Q z).tt) p nullV=0 := by
    change dR (nullEmbeddingSquare Q id nullU) p nullV=0
    rw [nullEmbeddingSquare_derivative Q id contDiff_id]
    simp [nullEmbedCov,nullEmbedJet,Q.torsionFree p nullV nullU,H p]
  have dV (p : NullEmbedChart) : dR (fun z=>(intrinsicNullQ Q z).ss) p nullU=0 := by
    change dR (nullEmbeddingSquare Q id nullV) p nullU=0
    rw [nullEmbeddingSquare_derivative Q id contDiff_id]
    simp [nullEmbedCov,nullEmbedJet,H p]
  constructor
  · intro u v
    have hLine (w : ℝ) : HasDerivAt (fun s : ℝ=>(u,s)) nullV w := by
      simpa [nullV] using (hasDerivAt_const w u).prodMk (hasDerivAt_id w)
    have h (w : ℝ) : HasDerivAt (fun s=>(intrinsicNullQ Q (u,s)).tt) 0 w := by
      have H₀ := (nullEmbeddingSquare_diff Q id contDiff_id nullU (u,w)).hasFDerivAt.comp_hasDerivAt w (hLine w)
      change HasDerivAt _ (dR (fun z=>(intrinsicNullQ Q z).tt) (u,w) nullV) w at H₀
      rwa [dU] at H₀
    exact is_const_of_deriv_eq_zero (fun p=>(h p).differentiableAt) (fun p=>(h p).deriv) v 0
  · intro u v
    have hLine (w : ℝ) : HasDerivAt (fun s : ℝ=>(s,v)) nullU w := by
      simpa [nullU] using (hasDerivAt_id w).prodMk (hasDerivAt_const w v)
    have h (w : ℝ) : HasDerivAt (fun s=>(intrinsicNullQ Q (s,v)).ss) 0 w := by
      have H₀ := (nullEmbeddingSquare_diff Q id contDiff_id nullV (w,v)).hasFDerivAt.comp_hasDerivAt w (hLine w)
      change HasDerivAt _ (dR (fun z=>(intrinsicNullQ Q z).ss) (w,v) nullU) w at H₀
      rwa [dV] at H₀
    exact is_const_of_deriv_eq_zero (fun p=>(h p).differentiableAt) (fun p=>(h p).deriv) u 0

def intrinsicNullQCoefficients (Q : NullTargetMetric NullEmbedChart) :
    C1FaceCoefficients NullEmbedChart := by
  have smooth (a b : NullEmbedChart) : ContDiff ℝ 1 (fun p=>Q.metric p a b) :=
    (Q.smooth.clm_apply contDiff_const).clm_apply contDiff_const
  refine ⟨intrinsicNullQ Q,?_,?_,?_⟩
  · simpa only [intrinsicNullQ_entries] using smooth nullU nullU
  · simpa only [intrinsicNullQ_entries] using smooth nullU nullV
  · simpa only [intrinsicNullQ_entries] using smooth nullV nullV

theorem reverse_source_stress_conformal (T : ℝ) (q Γ : Sym2 ℝ) (b : ℝ) (hb : 0<b)
    (hq : q.det<0) (hΓ : Γ.det<0) :
    ribbonSheetContravariantStress T q (rescaleAuxiliary b Γ)=
      ribbonSheetContravariantStress T q Γ := by
  let ρ := Real.sqrt (-q.det)
  have ρ0 : ρ≠0 := (Real.sqrt_pos.2 (neg_pos.mpr hq)).ne'
  let t := ribbonSheetContravariantStress T q (rescaleAuxiliary b Γ)
  let s := ribbonSheetContravariantStress T q Γ
  have E : auxScale ρ t=auxScale ρ s := by
    rw [show ρ=Real.sqrt (-q.det) from rfl]
    rw [ribbonSheetContravariantStress_volume_factor T q _ hq
      (rescaleAuxiliary_lorentzian b hb Γ hΓ),
      ribbonSheetContravariantStress_volume_factor T q Γ hq hΓ,
      auxKineticValues_positive_conformal T 1 b hb Γ hΓ]
  have p := mul_left_cancel₀ ρ0 (congrArg Sym2.tt E)
  have r := mul_left_cancel₀ ρ0 (congrArg Sym2.ts E)
  have z := mul_left_cancel₀ ρ0 (congrArg Sym2.ss E)
  have hEq {a b : Sym2 ℝ} (h₁ : a.tt=b.tt) (h₂ : a.ts=b.ts) (h₃ : a.ss=b.ss) : a=b := by
    cases a; cases b
    simp_all
  exact hEq p r z

theorem original_conserved_local_stress_actual_Cartan (Q : NullTargetMetric NullEmbedChart)
    (T κ : ℝ) (hT : 0<T) (hκ : 0<κ) (t : NullEmbedChart→Sym2 ℝ)
    (hD : ∀ p, (intrinsicNullQ Q p).det<0)
    (hQ : ∀ p, (intrinsicNullQ Q p).tt<0 ∧ (intrinsicNullQ Q p).ss<0 ∧ (intrinsicNullQ Q p).ts<0)
    (hM : ∀ p, macroDensitizedStress T (intrinsicNullQ Q p) (t p)=regularNullAuxiliary)
    (hbar : ∀ p, (t p).det*(intrinsicNullQ Q p).det=T^2)
    (hCon : ∀ p, reverseDensitizedDivergence Q
      (fun x=>macroDensitizedStress T (intrinsicNullQ Q x) (t x)) p=0) :
    ∃ U : SmoothSU3 NullEmbedChart, ∀ p,
      let q := intrinsicNullQ Q p
      let Γ := loadedCompactGamma κ q (current U p nullU) (current U p nullV)
      Q.conn p nullU nullV=0 ∧ Γ.tt=0 ∧ Γ.ss=0 ∧ Γ.ts=q.ts ∧ Γ.det<0 ∧
      ribbonSheetContravariantStress T q Γ=t p ∧
      localCompactFieldCoefficient U ungaugedChart (auxKineticValues T κ Γ)
        ((T*κ)/3) p nullU nullV=0 := by
  let q := intrinsicNullQ Q
  have hN (p : NullEmbedChart) : Q.conn p nullU nullV=0 := by
    have z := hCon p
    rw [reverse_conservation_is_identity_wave Q _ hM] at z
    have Z : -(2:ℝ) • Q.conn p nullV nullU=0 := by simpa [nullEmbedCov,nullEmbedJet] using z
    rw [Q.torsionFree p nullV nullU] at Z
    exact (smul_eq_zero.mp Z).resolve_left (by norm_num)
  obtain ⟨hU,hV⟩ := real_intrinsic_null_profiles_separate Q hN
  let Φ (u : ℝ) := -T*(q (u,0)).tt
  let Ψ (v : ℝ) := -T*(q (0,v)).ss
  let B := intrinsicNullQCoefficients Q
  have FU : ContDiff ℝ 1 Φ :=
    contDiff_const.mul (B.tt_smooth.comp (contDiff_id.prodMk contDiff_const))
  have FV : ContDiff ℝ 1 Ψ :=
    contDiff_const.mul (B.ss_smooth.comp (contDiff_const.prodMk contDiff_id))
  obtain ⟨U,hC⟩ := openCartanField_openProfiles_exist (T*κ) (mul_pos hT hκ) Φ Ψ FU FV
    (fun u=>mul_pos_of_neg_of_neg (neg_neg_of_pos hT) (hQ (u,0)).1)
    (fun v=>mul_pos_of_neg_of_neg (neg_neg_of_pos hT) (hQ (0,v)).2.1)
  refine ⟨U,fun p=>?_⟩
  obtain ⟨u,v,w,z⟩ := hC p
  change T*κ*cutTracePair (current U p nullU) (current U p nullU)=Φ p.1 at u
  change T*κ*cutTracePair (current U p nullV) (current U p nullV)=Ψ p.2 at v
  change cutTracePair (current U p nullU) (current U p nullV)=0 at w
  have F₁ : (q p).tt+κ*cutTracePair (current U p nullU) (current U p nullU)=0 := by
    apply mul_left_cancel₀ hT.ne'
    dsimp [Φ] at u
    rw [←hU p.1 p.2] at u
    linear_combination u
  have F₂ : (q p).ss+κ*cutTracePair (current U p nullV) (current U p nullV)=0 := by
    apply mul_left_cancel₀ hT.ne'
    dsimp [Ψ] at v
    rw [←hV p.1 p.2] at v
    linear_combination v
  have L := loadedCompactGamma_regularNull κ (q p) _ _ F₁ F₂ w
  have hNeg : 0 < -(q p).ts := neg_pos.mpr (hQ p).2.2
  have γNeg : regularNullAuxiliary.det<0 := by rw [regularNullAuxiliary_det]; norm_num
  have A : macroAuxiliary T (q p) (t p)=regularNullAuxiliary := by
    rw [macroAuxiliary,hM]
    norm_num [auxiliaryInverse,regularNullAuxiliary,Sym2.det]
  dsimp only
  rw [L]
  refine ⟨hN p,?_,?_,?_,rescaleAuxiliary_lorentzian _ hNeg _ γNeg,?_,?_⟩
  · simp [rescaleAuxiliary,regularNullAuxiliary,q]
  · simp [rescaleAuxiliary,regularNullAuxiliary,q]
  · simp [rescaleAuxiliary,regularNullAuxiliary,q]
  · rw [reverse_source_stress_conformal T (q p) regularNullAuxiliary _ hNeg (hD p) γNeg,←A]
    exact original_macroAuxiliary_gives_source_stress T (q p) (t p) hT.ne' (hD p) (hbar p)
  · rw [auxKineticValues_positive_conformal T κ _ hNeg _ γNeg,
      auxKineticValues_regularNull]
    exact z

#print axioms reverse_conservation_is_identity_wave
#print axioms real_intrinsic_null_profiles_separate
#print axioms original_conserved_local_stress_actual_Cartan
end
end SAQG.Foundation.WessZumino
