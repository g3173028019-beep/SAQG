import Gravity.MaterialGramCurvature

/-! Derived full-target Gram acceleration block of §9. All rows below are
computed from the induced metric of the actual field, not asserted as
equations on its Taylor coefficients. -/

open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1550000
set_option linter.constructorNameAsVariable false

section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

structure AnalyticFieldAt (F : H→Laboratory) (U C : H→M3) (x : H) : Prop where
  lab : ∀ i, AnalyticAt ℝ (fun q => F q i) x
  compact : AnalyticAt ℝ U x
  inverse : AnalyticAt ℝ C x
  inverseOn : ∀ᶠ q in 𝓝 x, C q*U q=1

theorem AnalyticFieldAt.eventually {F : H→Laboratory} {U C : H→M3} {x : H}
    (h : AnalyticFieldAt F U C x) : ∀ᶠ q in 𝓝 x, AnalyticFieldAt F U C q := by
  have hF : ∀ᶠ q in 𝓝 x, ∀ i, AnalyticAt ℝ (fun q => F q i) q :=
    eventually_all.2 fun i => (h.lab i).eventually_analyticAt
  filter_upwards [hF,h.compact.eventually_analyticAt,h.inverse.eventually_analyticAt,
    eventually_eventually_nhds.mpr h.inverseOn] with q hf hu hc hi
  exact ⟨hf,hu,hc,hi⟩

def scalarPartial (g : H→ℝ) (u : H) (x : H) : ℝ := fderiv ℝ g x u

def inducedGram (κ : ℝ) (F : H→Laboratory) (U C : H→M3) (u v : H) (x : H) : ℝ :=
  targetPair κ (targetVelocity F U C u x) (targetVelocity F U C v x)

private def traceWeight (κ : ℝ) : M3 →L[ℝ] ℝ :=
  (-κ) • (Complex.reCLM.comp (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap)

private theorem traceWeight_apply (κ : ℝ) (X : M3) : traceWeight κ X=-κ*X.trace.re := rfl

theorem targetPair_analytic (κ : ℝ) {X Y : H→Tangent} {x : H}
    (hX : AnalyticTangent X x) (hY : AnalyticTangent Y x) :
    AnalyticAt ℝ (fun q => targetPair κ (X q) (Y q)) x := by
  have hc := ((traceWeight κ).analyticAt _).comp (hX.2.mul hY.2)
  change AnalyticAt ℝ (fun q => traceWeight κ ((X q).2*(Y q).2)) x at hc
  simp only [traceWeight_apply] at hc
  change AnalyticAt ℝ (fun q => pair κ (X q).2 (Y q).2) x at hc
  exact ((((((hX.1 0).mul (hY.1 0)).neg.add ((hX.1 1).mul (hY.1 1))).add
    ((hX.1 2).mul (hY.1 2))).add ((hX.1 3).mul (hY.1 3))).add
    ((hX.1 4).mul (hY.1 4))).add hc

private theorem path_deriv' (x u : H) : HasDerivAt (straight x u) u 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add x
  change HasDerivAt (straight x u) (1 • u) 0 at h
  simpa only [one_smul] using h

theorem target_pair_partial (κ : ℝ) {U C : H→M3}
    {X Y : H→Tangent} {x : H} (hX : AnalyticTangent X x) (hY : AnalyticTangent Y x) (u : H) :
    scalarPartial (fun q => targetPair κ (X q) (Y q)) u x=
      targetPair κ (covariant U C X u x) (Y x)+targetPair κ (X x) (covariant U C Y u x) := by
  have h := (targetPair_analytic κ hX hY).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (path_deriv' x u) (by simp [straight])
  exact h.unique (target_covariant_metric_compatible (U:=U) (C:=C) κ hX hY u)

theorem inducedGram_partial (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {x : H}
    (h : AnalyticFieldAt F U C x) (u v w : H) :
    scalarPartial (inducedGram κ F U C u v) w x=
      targetPair κ (secondForm F U C w u x) (targetVelocity F U C v x)+
      targetPair κ (targetVelocity F U C u x) (secondForm F U C w v x) :=
  target_pair_partial κ (targetVelocity_analytic h.lab h.compact h.inverse u)
    (targetVelocity_analytic h.lab h.compact h.inverse v) w

theorem inducedGram_twice_same (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {x : H}
    (h : AnalyticFieldAt F U C x) (u v s : H) :
    let X := targetVelocity F U C
    let B := secondForm F U C
    scalarPartial (scalarPartial (inducedGram κ F U C u v) s) s x=
      targetPair κ (covariant U C (B s u) s x) (X v x)+
      2*targetPair κ (B s u x) (B s v x)+
      targetPair κ (X u x) (covariant U C (B s v) s x) := by
  dsimp only
  let X := targetVelocity F U C
  let B := secondForm F U C
  have he : scalarPartial (inducedGram κ F U C u v) s =ᶠ[𝓝 x]
      fun q => targetPair κ (B s u q) (X v q)+targetPair κ (X u q) (B s v q) :=
    h.eventually.mono fun q hq => inducedGram_partial κ hq u v s
  have hu := targetVelocity_analytic h.lab h.compact h.inverse u
  have hv := targetVelocity_analytic h.lab h.compact h.inverse v
  have hsu := secondForm_analytic h.lab h.compact h.inverse s u
  have hsv := secondForm_analytic h.lab h.compact h.inverse s v
  have h1 := target_pair_partial (U:=U) (C:=C) κ hsu hv s
  have h2 := target_pair_partial (U:=U) (C:=C) κ hu hsv s
  have hm := fderiv_add (targetPair_analytic κ hsu hv).differentiableAt
    (targetPair_analytic κ hu hsv).differentiableAt
  unfold scalarPartial at h1 h2
  change fderiv ℝ (scalarPartial (inducedGram κ F U C u v) s) x s=_
  rw [he.fderiv_eq]
  erw [hm]
  change fderiv ℝ (fun q => targetPair κ (B s u q) (X v q)) x s+
    fderiv ℝ (fun q => targetPair κ (X u q) (B s v q)) x s=_
  rw [h1,h2]
  change _=targetPair κ (covariant U C (B s u) s x) (X v x)+
    2*targetPair κ (B s u x) (B s v x)+targetPair κ (X u x) (covariant U C (B s v) s x)
  unfold B X secondForm
  ring

def derivedAi (κ : ℝ) (F : H→Laboratory) (U C : H→M3) (s i : H) (x : H) : ℝ :=
  scalarPartial (inducedGram κ F U C s i) s x-
    scalarPartial (inducedGram κ F U C s s) i x/2

/-- Temporal and mixed rows of the genuine ambient acceleration. -/
theorem length_and_mixed_acceleration (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {x : H}
    (h : AnalyticFieldAt F U C x) (s i : H) :
    let A := secondForm F U C s s x
    targetPair κ A (targetVelocity F U C s x)=
        scalarPartial (inducedGram κ F U C s s) s x/2 ∧
    targetPair κ A (targetVelocity F U C i x)=derivedAi κ F U C s i x := by
  dsimp only
  rw [derivedAi,inducedGram_partial κ h s i s,inducedGram_partial κ h s s s,
    inducedGram_partial κ h s s i]
  rw [raised_connection_torsion_free h.lab h.compact h.inverse h.inverseOn i s]
  let V := targetVelocity F U C s x
  let A := secondForm F U C s s x
  let B := secondForm F U C s i x
  rw [targetPair_symm κ V A,targetPair_symm κ V B]
  constructor <;> ring

private theorem covariant_congr {U C : H→M3} {X Y : H→Tangent} {x : H}
    (h : X =ᶠ[𝓝 x] Y) (u : H) : covariant U C X u x=covariant U C Y u x := by
  apply Prod.ext
  · funext i
    have ht : (fun q => (X q).1 i) =ᶠ[𝓝 x] (fun q => (Y q).1 i) :=
      h.mono fun q he => congrArg (fun W : Tangent => W.1 i) he
    change fderiv ℝ (fun q => (X q).1 i) x u=fderiv ℝ (fun q => (Y q).1 i) x u
    rw [ht.fderiv_eq]
  · have ht : (fun q => (X q).2) =ᶠ[𝓝 x] (fun q => (Y q).2) :=
      h.mono fun q he => congrArg Prod.snd he
    unfold covariant
    rw [ht.fderiv_eq,h.eq_of_nhds]

theorem derivative_of_mixed_form (κ : ℝ) {F : H→Laboratory}
    {U C : H→M3} {x : H} (h : AnalyticFieldAt F U C x) (s i : H) :
    let X := targetVelocity F U C
    let B := secondForm F U C
    covariant U C (B s i) s x =
      covariant U C (B s s) i x+targetCurvature (X s x) (X i x) (X s x) := by
  dsimp only
  have he : secondForm F U C s i =ᶠ[𝓝 x] secondForm F U C i s :=
    h.eventually.mono fun q hq => raised_connection_torsion_free hq.lab hq.compact hq.inverse
      hq.inverseOn s i
  rw [covariant_congr he s]
  have hc := raised_target_curvature h.compact h.inverse h.inverseOn
    (targetVelocity_analytic h.lab h.compact h.inverse s) s i
  have cancel (a b c : Tangent) (hh : a-b=c) : a=b+c := by
    calc
      a=(a-b)+b := (sub_add_cancel a b).symm
      _=b+c := by rw [hh,add_comm]
  exact cancel _ _ _ hc

theorem derivedAi_partial (κ : ℝ) {F : H→Laboratory}
    {U C : H→M3} {x : H} (h : AnalyticFieldAt F U C x) (s i j : H) :
    let X := targetVelocity F U C
    let B := secondForm F U C
    scalarPartial (derivedAi κ F U C s j) i x=
      targetPair κ (covariant U C (B s s) i x) (X j x)+targetPair κ (B s s x) (B i j x) := by
  dsimp only
  have he : derivedAi κ F U C s j =ᶠ[𝓝 x]
      fun q => targetPair κ (secondForm F U C s s q) (targetVelocity F U C j q) :=
    h.eventually.mono fun q hq => (length_and_mixed_acceleration κ hq s j).2.symm
  unfold scalarPartial
  rw [he.fderiv_eq]
  exact target_pair_partial κ
    (secondForm_analytic h.lab h.compact h.inverse s s)
    (targetVelocity_analytic h.lab h.compact h.inverse j) i

/-- The actual six symmetric spatial acceleration equations, with the
curvature sign of the source convention \([D_s,D_i]\). -/
theorem full_target_Gram_acceleration (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {x : H}
    (h : AnalyticFieldAt F U C x) (s i j : H) :
    let X := targetVelocity F U C
    let B := secondForm F U C
    2*targetPair κ (B s s x) (B i j x)=
      scalarPartial (derivedAi κ F U C s j) i x+
      scalarPartial (derivedAi κ F U C s i) j x-
      scalarPartial (scalarPartial (inducedGram κ F U C i j) s) s x+
      2*targetPair κ (B s i x) (B s j x)+
      2*targetPair κ (targetCurvature (X s x) (X i x) (X s x)) (X j x) := by
  dsimp only
  rw [derivedAi_partial κ h s i j,derivedAi_partial κ h s j i,inducedGram_twice_same κ h i j s,
    derivative_of_mixed_form κ h s i,derivative_of_mixed_form κ h s j,
    targetPair_add_left,targetPair_add_right]
  rw [raised_connection_torsion_free h.lab h.compact h.inverse h.inverseOn j i]
  let X := targetVelocity F U C
  let B := secondForm F U C
  let Rᵢ := targetCurvature (X s x) (X i x) (X s x)
  let Rⱼ := targetCurvature (X s x) (X j x) (X s x)
  rw [targetPair_symm κ (X i x) (covariant U C (B s s) j x),
    targetPair_symm κ (X i x) Rⱼ,←curvature_pair_exchange κ (X s x) (X i x) (X j x)]
  ring


theorem initial_spatial_Gram_rows (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {x : H}
    (h : AnalyticFieldAt F U C x) (s i j : H) :
    2*targetPair κ (targetVelocity F U C s x) (secondForm F U C i j x)=
      scalarPartial (inducedGram κ F U C s j) i x+
      scalarPartial (inducedGram κ F U C s i) j x-
      scalarPartial (inducedGram κ F U C i j) s x := by
  rw [inducedGram_partial κ h s j i,inducedGram_partial κ h s i j,inducedGram_partial κ h i j s,
    raised_connection_torsion_free h.lab h.compact h.inverse h.inverseOn i s,
    raised_connection_torsion_free h.lab h.compact h.inverse h.inverseOn j s,
    raised_connection_torsion_free h.lab h.compact h.inverse h.inverseOn j i]
  rw [targetPair_symm κ (secondForm F U C s j x) (targetVelocity F U C i x)]
  ring

def threeSpatialPairs : Fin 6 → Fin 3 × Fin 3 :=
  ![(0,0),(1,0),(1,1),(0,2),(1,2),(2,2)]

/-- The ten exact acceleration contractions in the temporal step:
one temporal, three mixed, six symmetric spatial. -/
def accelerationGramRows (κ : ℝ) (F : H→Laboratory) (U C : H→M3)
    (x s : H) (idir : Fin 3→H) (A : Tangent) : Fin (4+6)→ℝ :=
  let X := targetVelocity F U C
  let B := secondForm F U C
  Fin.addCases (Fin.cases (targetPair κ A (X s x))
    (fun i => targetPair κ A (X (idir i) x)))
    (fun ⟨i,hi⟩ => 2*targetPair κ A
      (B (idir (threeSpatialPairs ⟨i,hi⟩).1) (idir (threeSpatialPairs ⟨i,hi⟩).2) x))

theorem actual_acceleration_Gram_rows (κ : ℝ) {F : H→Laboratory} {U C : H→M3}
    {x : H} (h : AnalyticFieldAt F U C x) (s : H) (idir : Fin 3→H) :
    let X := targetVelocity F U C
    let B := secondForm F U C
    let A := B s s x
    accelerationGramRows κ F U C x s idir A =
      Fin.addCases (Fin.cases (scalarPartial (inducedGram κ F U C s s) s x/2)
        (fun i=>derivedAi κ F U C s (idir i) x))
      (fun k : Fin 6 =>
        let i := idir (threeSpatialPairs k).1
        let j := idir (threeSpatialPairs k).2
        scalarPartial (derivedAi κ F U C s j) i x+
        scalarPartial (derivedAi κ F U C s i) j x-
        scalarPartial (scalarPartial (inducedGram κ F U C i j) s) s x+
        2*targetPair κ (B s i x) (B s j x)+
        2*targetPair κ (targetCurvature (X s x) (X i x) (X s x)) (X j x)) := by
  dsimp only
  funext k
  induction k using Fin.addCases with
  | left m =>
    simp only [accelerationGramRows,Fin.addCases_left]
    induction m using Fin.cases with
    | zero => exact (length_and_mixed_acceleration κ h s s).1
    | succ i => exact (length_and_mixed_acceleration κ h s (idir i)).2
  | right m =>
    simp only [accelerationGramRows,Fin.addCases_right]
    exact full_target_Gram_acceleration κ h s (idir (threeSpatialPairs m).1)
      (idir (threeSpatialPairs m).2)


end

#print axioms initial_spatial_Gram_rows
#print axioms actual_acceleration_Gram_rows
#print axioms inducedGram_partial
#print axioms inducedGram_twice_same
#print axioms length_and_mixed_acceleration
#print axioms full_target_Gram_acceleration

end
end SAQG.Sections.Gravity.MaterialGramConnection

