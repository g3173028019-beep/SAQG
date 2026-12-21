import S09Limit
import Gravity.MaterialActualHarmonicNativeMatrix

/-! From a spatially varying lifted launch to the actual covariant
mixed derivative. The identity also explains which spatial directions
must annihilate the width displacement. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200


theorem variable_direction {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E × E → G) (q s : E) (D : E → E) (L : E →L[ℝ] G)
    (hf : AnalyticAt ℝ f (q,D q)) (hd : DifferentiableAt ℝ D q)
    (lin : ∀ v, f (q,v) = L v) :
    fderiv ℝ (fun x => f (x,D x)) q s =
      L (fderiv ℝ D q s) + fderiv ℝ (fun x => f (x,D q)) q s := by
  let z := (q,D q)
  let J := fderiv ℝ f z
  have a := hf.differentiableAt.hasFDerivAt
  have h₁ := (a.comp q ((hasFDerivAt_id q).prodMk hd.hasFDerivAt)).fderiv
  have h₂ := (a.comp q ((hasFDerivAt_id q).prodMk
    (hasFDerivAt_const (𝕜:=ℝ) (D q) q))).fderiv
  have h₃ := (a.comp (D q) ((hasFDerivAt_const (𝕜:=ℝ) q (D q)).prodMk
    (hasFDerivAt_id (D q)))).fderiv
  have E₁ : fderiv ℝ (fun x => f (x,D x)) q s = J (s,fderiv ℝ D q s) :=
    congrArg (fun R : E →L[ℝ] G => R s) h₁
  have E₂ : fderiv ℝ (fun x => f (x,D q)) q s = J (s,0) :=
    congrArg (fun R : E →L[ℝ] G => R s) h₂
  have E₃ : fderiv ℝ (fun x => f (q,x)) (D q) (fderiv ℝ D q s) =
      J (0,fderiv ℝ D q s) :=
    congrArg (fun R : E →L[ℝ] G => R (fderiv ℝ D q s)) h₃
  rw [show (fun x => f (q,x)) = L from funext lin, L.hasFDerivAt.fderiv] at E₃
  rw [E₁,E₂,E₃,←map_add]
  simp

theorem decoded_spatial_derivative (p : ChartParameters) (q s : MI) (D : MI → MI)
    (h : field p q) (hD : DifferentiableAt ℝ D q) :
    covariant (movingU p) (movingInv p) (fun x => vel p x (D x)) s q =
      vel p q (fderiv ℝ D q s) + form p q (D q) s := by
  let V : MI2 → Tangent := fun z => vel p z.1 z.2
  have H : AnalyticTangent V (q,D q) :=
    targetVelocity_of_analytic_jet (q:=Prod.fst) (v:=Prod.snd) h analyticAt_fst analyticAt_snd
  let B := (vel p q).toContinuousLinearMap
  rw [symmForm p h]
  apply Prod.ext
  · funext i
    let R := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 5=>ℝ) i).comp
      (ContinuousLinearMap.fst ℝ Laboratory M3)
    exact variable_direction (fun z => (V z).1 i) q s D (R.comp B) (H.1 i) hD (fun _ => rfl)
  · let R := ContinuousLinearMap.snd ℝ Laboratory M3
    have E := variable_direction (fun z => (V z).2) q s D (R.comp B) H.2 hD (fun _ => rfl)
    change compactCovRate _ (V (q,D q)).2 (fderiv ℝ (fun x => (V (x,D x)).2) q s) =
      (R.comp B) (fderiv ℝ D q s) + compactCovRate _ (V (q,D q)).2
        (fderiv ℝ (fun x => (V (x,D q)).2) q s)
    refine (congrArg (compactCovRate (lieRate (movingU p) (movingInv p) s q) (V (q,D q)).2) E).trans ?_
    exact add_assoc _ _ _

theorem width_free_spatial_jet (p : ChartParameters) (x : Spacetime) (s : MI) (D : MI → MI)
    (hs : s.2=0) (hD : DifferentiableAt ℝ D (x,0))
    (hp : AnalyticAt ℝ (actualCircularArcPhase p) (x,0))
    (hY : ∀ᶠ z in 𝓝 x, targetPair p.κ (vel p (z,0) (D (z,0))) (N p (z,0)) = 0) :
    (D (x,0)).2 2 = 0 ∧ (fderiv ℝ D (x,0) s).2 2 = 0 := by
  let W : MI →L[ℝ] ℝ := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 13=>ℝ) 2).comp
      (ContinuousLinearMap.snd ℝ Spacetime FieldOffsets)
  let I := ContinuousLinearMap.inl ℝ Spacetime FieldOffsets
  have J : ∀ᶠ a in 𝓝 x, AnalyticAt ℝ (actualCircularArcPhase p) (a,0) :=
    (I.continuous.tendsto x).eventually hp.eventually_analyticAt
  have Z : W ∘ D ∘ I =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [J,hY] with a j y
    exact (arc_velocity p (a,0) j _).1.symm.trans y
  have d := W.hasFDerivAt.comp x (hD.hasFDerivAt.comp x I.hasFDerivAt)
  have eq := d.congr_of_eventuallyEq Z.symm
  have k := congrArg (fun L : Spacetime →L[ℝ] ℝ => L s.1) (eq.unique (hasFDerivAt_const _ _))
  have hS : I s.1 = s := Prod.ext rfl hs.symm
  change W (fderiv ℝ D (x,0) (I s.1)) = 0 at k
  rw [hS] at k
  exact ⟨Z.eq_of_nhds,k⟩

namespace Launch
variable {p : ChartParameters} (b : Launch p)

theorem mixed_derivative (D : MI → MI) (hD : DifferentiableAt ℝ D b.q)
    (h₀ : D b.q = b.d) (hm : ∀ i, fderiv ℝ D b.q (b.s i) = b.dm i)
    (Y : MI → Tangent) (hY : Y =ᶠ[𝓝 b.q] fun x => vel p x (D x)) (i : Fin 3) :
    covariant (movingU p) (movingInv p) Y (b.s i) b.q = b.M' i := by
  have E := decoded_spatial_derivative p b.q (b.s i) D b.hF hD
  rw [hm,h₀] at E
  have G : covariant (movingU p) (movingInv p) Y (b.s i) b.q =
      covariant (movingU p) (movingInv p) (fun x => vel p x (D x)) (b.s i) b.q := by
    apply Prod.ext
    · funext k
      have h := hY.mono (fun x e => congrArg (fun v : Tangent => v.1 k) e)
      exact congrArg (fun L : MI →L[ℝ] ℝ => L (b.s i)) (Filter.EventuallyEq.fderiv_eq h)
    · have h : (fun x => (Y x).2) =ᶠ[𝓝 b.q] fun x => (vel p x (D x)).2 :=
        hY.mono (fun x e => congrArg Prod.snd e)
      change compactCovRate _ (Y b.q).2 (fderiv ℝ (fun x => (Y x).2) b.q (b.s i)) = _
      rw [hY.eq_of_nhds,h.fderiv_eq]
      rfl
  exact G.trans E

#print axioms mixed_derivative
#print axioms width_free_spatial_jet
end Launch
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
