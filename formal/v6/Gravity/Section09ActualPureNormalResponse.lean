import Gravity.Section09ActualPairedCutJets
import Gravity.Section09NativeTemporalBttControl
import Gravity.MaterialCKPrincipalLinear

/-! A genuine second derivative of the moving normal pairing. Matching the
two measured lower jets leaves only the projection of the B_tt second jet;
no frozen normal is required, only matching of its jets through order two. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.AnalyticCK SAQG.Quantum.CompactReference
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000

private theorem normal_pair_function_analytic (κ : ℝ) (z : Tangent×Tangent) :
    AnalyticAt ℝ (fun p : Tangent×Tangent=> -2*targetPair κ p.1 p.2) z := by
  have K {G : Tangent×Tangent→Tangent} (h : AnalyticAt ℝ G z) : AnalyticTangent G z := by
    have lab : AnalyticAt ℝ (fun x=>(G x).1) z := analyticAt_fst.comp h
    refine ⟨?_,analyticAt_snd.comp h⟩
    intro i
    let L : Laboratory→L[ℝ]ℝ := ContinuousLinearMap.proj i
    exact (L.analyticAt _).comp lab
  exact (analyticAt_const (v:=(-2:ℝ))).mul
    (targetPair_analytic κ (K analyticAt_fst) (K analyticAt_snd))

private theorem actual_normal_pair_derivative_vertical (κ : ℝ) (N B Z : Tangent) :
    fderiv ℝ (fun p : Tangent×Tangent=> -2*targetPair κ p.1 p.2) (N,B) (0,Z)=
      -2*targetPair κ Z N := by
  let f := fun p : Tangent×Tangent=> -2*targetPair κ p.1 p.2
  let l : Tangent→L[ℝ]ℝ := (-2:ℝ) • (targetLowering κ N).toContinuousLinearMap
  let j := fun t : ℝ=>B+t • Z
  let K : ℝ→L[ℝ]Tangent := (ContinuousLinearMap.id ℝ ℝ).smulRight Z
  have k : HasDerivAt (fun t : ℝ=>K t) (K 1) 0 := K.hasDerivAt
  have kz : K 1=Z := one_smul ℝ Z
  rw [kz] at k
  have b : HasDerivAt j Z 0 := k.const_add B
  have n : HasDerivAt (fun t : ℝ=>(N,j t)) (0,Z) 0 := (hasDerivAt_const 0 N).prodMk b
  have N0 : (N,j 0)=(N,B) := by simp [j]
  have D : HasDerivAt (fun t : ℝ=>f (N,j t))
      (fderiv ℝ f (N,B) (0,Z)) 0 :=
    (normal_pair_function_analytic κ (N,B)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 n N0.symm
  have E : (fun t : ℝ=>f (N,j t))=(fun t=>l (j t)) := by
    funext t
    change -2*targetPair κ N (j t)= -2*targetPair κ (j t) N
    rw [targetPair_symm κ N]
  rw [E] at D
  exact D.unique (l.hasFDerivAt.comp_hasDerivAt 0 b)

theorem original_actual_time_normal_second_response (κ : ℝ)
    (N N' B B' : ℝ→Tangent) (q : ℝ) (Z : Tangent)
    (hN : ContDiffAt ℝ 2 N q) (hN' : ContDiffAt ℝ 2 N' q)
    (hB : ContDiffAt ℝ 2 B q) (hB' : ContDiffAt ℝ 2 B' q)
    (nLow : ∀ k≤2,iteratedDeriv k N' q=iteratedDeriv k N q)
    (bLow : ∀ k≤1,iteratedDeriv k B' q=iteratedDeriv k B q)
    (bTop : iteratedDeriv 2 B' q-iteratedDeriv 2 B q=Z) :
    iteratedDeriv 2 (fun t=>-2*targetPair κ (N' t) (B' t)) q-
      iteratedDeriv 2 (fun t=>-2*targetPair κ (N t) (B t)) q=
        -2*targetPair κ Z (N q) := by
  let f := fun p : Tangent×Tangent=> -2*targetPair κ p.1 p.2
  let g := fun t=>(N t,B t)
  let g' := fun t=>(N' t,B' t)
  have G : ContDiffAt ℝ 2 g q := hN.prodMk hB
  have G' : ContDiffAt ℝ 2 g' q := hN'.prodMk hB'
  have P (A C : ℝ→Tangent) (HA : ContDiffAt ℝ 2 A q) (HC : ContDiffAt ℝ 2 C q)
      (k : ℕ) (hk : k≤2) :
      iteratedDeriv k (fun t=>(A t,C t)) q=(iteratedDeriv k A q,iteratedDeriv k C q) := by
    have hk' : (k:ℕ∞ω)≤2 := by exact_mod_cast hk
    simpa only [jet,iteratedDeriv_eq_iteratedFDeriv] using
      (jet_prod (1:ℝ) k (HA.of_le hk') (HC.of_le hk'))
  have L (k : ℕ) (hk : k<2) : iteratedDeriv k g' q=iteratedDeriv k g q := by
    have h1 : k≤1 := by omega
    change iteratedDeriv k (fun t=>(N' t,B' t)) q=iteratedDeriv k (fun t=>(N t,B t)) q
    rw [P N' B' hN' hB' k hk.le,P N B hN hB k hk.le,nLow k hk.le,bLow k h1]
  have T : iteratedDeriv 2 g' q-iteratedDeriv 2 g q=(0,Z) := by
    change iteratedDeriv 2 (fun t=>(N' t,B' t)) q-iteratedDeriv 2 (fun t=>(N t,B t)) q=_
    rw [P N' B' hN' hB' 2 le_rfl,P N B hN hB 2 le_rfl,nLow 2 le_rfl]
    exact Prod.ext (sub_self _) bTop
  have R := original_native_composition_highest_temporal_jet f g g' q 2 (by decide)
    (normal_pair_function_analytic κ (g q)).contDiffAt G G' L
  rw [T] at R
  exact R.trans (actual_normal_pair_derivative_vertical κ (N q) (B q) Z)

#print axioms original_actual_time_normal_second_response
end
end SAQG.Sections.Gravity.MaterialGramConnection
