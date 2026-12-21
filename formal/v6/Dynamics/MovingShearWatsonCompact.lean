import Dynamics.MovingShearWatsonAssemble
import Dynamics.MovingShearWatsonRealReadout
import Dynamics.MovingShearWatsonCutoffTail

noncomputable section
open MeasureTheory Set Filter Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace SAQG.Full.Dynamics.Section30.Watson

theorem smooth_right_compact_sine_asymptotic
    (n : ℕ) (centerFreq U : ℝ) (g : ℝ → ℝ)
    (hg : ∀ m : ℕ, ContDiffOn ℝ m g (Ici 0))
    (ht : ∀ x≥U, g x=0) :
    (fun T : ℝ => (∫ x in Ioi (0:ℝ), x^((n:ℝ)-1/2)*g x*Real.sin ((centerFreq+x)*T)) -
      (g 0*realMomentScale n*Real.sqrt Real.pi*T^(-(n:ℝ)-1/2))*Real.sin (centerFreq*T+phaseAngle n))
      =O[atTop] (fun T : ℝ => T^(-(n:ℝ)-3/2)) := by
  let gC : ℝ → ℂ := fun x => (g x:ℂ)
  have hgc (m : ℕ) : ContDiffOn ℝ m gC (Ici 0) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hg m)
  have hgt (x : ℝ) (hx : U≤x) : gC x=0 := by simp [gC,ht x hx]
  obtain ⟨A,dA,C,hC,hB,hB0,hDeriv,hStep,hCont,hSmall,hTail⟩ :=
    actual_watson_right_cutoff_ladder (weightedOrder (n+1)) gC U (n+2) (n+2) hgc hgt
  let F : ℝ → ℂ := fun x => (x^((n:ℝ)-1/2)*g x:ℝ)
  let J : ℝ → ℂ := weightedPower (weightedOrder (n+1) 0) (A 0)
  let D : ℝ → ℂ := dampedModel n
  have hsplit (x : ℝ) (hx : 0<x) : F x = gC 0*D x+J x := by
    have hp : weightedOrder (n+1) 0=((n:ℝ)-1/2)+1 := by
      unfold weightedOrder
      push_cast
      ring
    have hfactor : (x^(((n:ℝ)-1/2)+1):ℝ)=x^((n:ℝ)-1/2)*x := by
      rw [Real.rpow_add hx, Real.rpow_one]
    unfold F D gC J dampedModel weightedPower
    have he : Complex.exp (-(x:ℂ)) = (Real.exp (-x):ℂ) := by
      rw [Complex.ofReal_exp,Complex.ofReal_neg]
    rw [hp,hfactor,Complex.ofReal_mul,Complex.ofReal_mul,he]
    have hB' := hB x hx.le
    change (x:ℂ)*A 0 x = (g x:ℂ)-(g 0:ℂ)*(Real.exp (-x):ℂ) at hB'
    rw [mul_assoc, hB']
    ring
  have hJ (T : ℝ) : IntegrableOn (fun x => J x*phase T x) (Ioi 0) := by
    unfold J
    apply weighted_power_integrable hC _ _ ((hCont 0 (by omega)).continuousOn)
      (hSmall 0 (by omega)) (hTail 0 (by omega))
    · have hn : (0:ℝ)≤n := Nat.cast_nonneg _
      unfold weightedOrder
      push_cast
      linarith
    · unfold weightedOrder
      push_cast
      linarith
  have hf (T : ℝ) (hT : 0<T) : IntegrableOn (fun x => F x*phase T x) (Ioi 0) := by
    have hd0 : IntegrableOn (dampedPower (modelFrequency T) ((n:ℝ)-1/2)) (Ioi 0) :=
      damped_power_integrable _ (by simp [modelFrequency,Complex.mul_re]) _
        (by have hn : (0:ℝ)≤n := Nat.cast_nonneg _; linarith)
    have hd1 : IntegrableOn (fun x => gC 0*dampedPower (modelFrequency T) ((n:ℝ)-1/2) x) (Ioi 0) :=
      hd0.const_mul (gC 0)
    have hd : IntegrableOn (fun x => gC 0*(D x*phase T x)) (Ioi 0) := by
      refine IntegrableOn.congr_fun hd1 (fun x hx => ?_) measurableSet_Ioi
      have he : Complex.exp (-(modelFrequency T)*(x:ℂ)) =
          Complex.exp (-(x:ℂ))*phase T x := by
        unfold phase carrier modelFrequency
        rw [← Complex.exp_add]
        congr 1; ring
      unfold D dampedPower dampedModel
      rw [he]
      ring
    have ha : IntegrableOn (fun x => gC 0*(D x*phase T x)+J x*phase T x) (Ioi 0) := hd.add (hJ T)
    refine IntegrableOn.congr_fun ha (fun x hx => ?_) measurableSet_Ioi
    rw [hsplit x hx]
    ring
  apply physical_sine_asymptotic_from_complex n centerFreq (g 0) (fun x => x^((n:ℝ)-1/2)*g x) hf
  apply smoothed_weighted_ladder_asymptotic n F (gC 0) A dA C hC
  · exact hsplit
  · exact fun k hk x _ => hDeriv k (by omega) x
  · exact fun k hk x _ => hStep k x
  · exact (hCont (n+2) le_rfl).continuousOn
  · exact hSmall
  · intro k hk x hx
    have hh := hTail k hk x hx
    rw [show -((n+2+1:ℕ):ℝ)=-((n:ℝ)+3) by push_cast; ring] at hh
    exact hh

#print axioms smooth_right_compact_sine_asymptotic
end SAQG.Full.Dynamics.Section30.Watson
