import Dynamics.MovingShearUVCutoffSign

/-! Fit the abstract ordered probe argument to an almost-everywhere
physical early density without returning a witness on a filled null set. -/
namespace SAQG.Full.Dynamics.MovingShearUVCutoffSignAE
open MovingShearUVCutoffSign MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 580000

theorem true_ae_cutoff_moments_force_three_probe_sign_changes
    (g : ℝ→ℝ) (l r : ℝ) (hlr : l<r)
    (hI : Integrable g)
    (hLocal : ∀ R : ℝ, IntegrableOn (fun s=>s*g s) (Iic R))
    (h0 : (∫ s, g s)=0)
    (h1 : Tendsto (cumulative g) atTop (𝓝 0))
    (hEarly : ∀ s≤r, 0≤g s)
    (hOpen : ∀ᵐ s ∂volume.restrict (Ioo l r), 0<g s)
    (hCut : ∀ᶠ R in atTop, 0<cumulative g R) :
    ∃ a b c d : ℝ, a<b ∧ b<c ∧ c<d ∧ 0<g a ∧ g b<0 ∧ 0<g c ∧ g d<0 := by
  let g' := fun s : ℝ => if s∈Ioo l r ∧ ¬0<g s then 1 else g s
  have E : g =ᵐ[volume] g' := by
    have H := (ae_restrict_iff' measurableSet_Ioo).1 hOpen
    filter_upwards [H] with s hs
    unfold g'
    rw [ite_eq_right (fun h => h.2 (hs h.1))]
  have I' := hI.congr E
  have Local' (R : ℝ) : IntegrableOn (fun s=>s*g' s) (Iic R) :=
    (hLocal R).congr (ae_restrict_of_ae (E.mono fun s h => congrArg (fun y=>s*y) h))
  have h0' : (∫ s, g' s)=0 := (integral_congr_ae E).symm.trans h0
  have C : cumulative g=cumulative g' := by
    funext R
    unfold cumulative
    exact integral_congr_ae (ae_restrict_of_ae (E.mono fun s h => congrArg (fun y=>s*y) h))
  have H' (s : ℝ) (h : s≤r) : 0≤g' s := by
    unfold g'
    split
    · exact zero_le_one
    · exact hEarly s h
  have O' (s : ℝ) (h : s∈Ioo l r) : 0<g' s := by
    unfold g'
    by_cases t : 0<g s
    · rw [ite_eq_right (fun h'=>h'.2 t)]; exact t
    · rw [ite_eq_left ⟨h,t⟩]; exact zero_lt_one
  have h1' : Tendsto (cumulative g') atTop (𝓝 0) := C ▸ h1
  have hCut' : ∀ᶠ R in atTop, 0<cumulative g' R := C ▸ hCut
  obtain ⟨_,b,c,d,_,hbc,hcd,_,hb,hc,hd⟩ :=
    two_true_cutoff_moments_force_three_probe_sign_changes g' l r hlr I' Local' h0'
      h1' H' O' hCut'
  have RB : r<b := lt_of_not_ge (fun hr => (not_lt_of_ge (H' b hr)) hb)
  have G (s : ℝ) (hs : r≤s) : g' s=g s := by
    unfold g'
    rw [ite_eq_right (fun h => (not_lt_of_ge hs) h.1.2)]
  rw [G b RB.le] at hb
  rw [G c (RB.trans hbc).le] at hc
  rw [G d ((RB.trans hbc).trans hcd).le] at hd
  let _ : (ae (volume.restrict (Ioo l r))).NeBot := ae_neBot.2
    (fun h => by
      have Q := (Measure.restrict_eq_zero).1 h
      rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at Q
      linarith)
  obtain ⟨a,ha,haG⟩ := (eventually_and.2 ⟨ae_restrict_mem measurableSet_Ioo,hOpen⟩).exists
  exact ⟨a,b,c,d,ha.2.trans RB,hbc,hcd,haG,hb,hc,hd⟩

#print axioms true_ae_cutoff_moments_force_three_probe_sign_changes
end
end SAQG.Full.Dynamics.MovingShearUVCutoffSignAE
