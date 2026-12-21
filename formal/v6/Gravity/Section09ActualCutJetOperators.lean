import CK.Uniqueness
import Gravity.MaterialGramConnection

/-! Finite temporal-jet matching as actual identities on the open material
initial cut. Spatial Fréchet partials preserve the temporal order and
a temporal partial consumes exactly one order. This preserves the
correct transverse terms independently of pure fourth-time excitation. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.AnalyticCK
open Set Filter
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

variable {W A B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

def MaterialSameCutJets (S : Set W) (F G : TX W→A) (r : ℕ) : Prop :=
  ∀ n≤r,∀ x∈S,jet eₜ n F (0,x)=jet eₜ n G (0,x)

theorem MaterialSameCutJets.comp {S : Set W} {F G : TX W→A} {r : ℕ}
    (low : MaterialSameCutJets S F G r) (φ : A→B)
    (aF : ∀ x∈S,AnalyticAt ℝ F (0,x)) (aG : ∀ x∈S,AnalyticAt ℝ G (0,x))
    (aφ : ∀ x∈S,AnalyticAt ℝ φ (F (0,x))) :
    MaterialSameCutJets S (φ ∘ F) (φ ∘ G) r := by
  intro n hn x hx
  exact jet_comp_congr eₜ n (aφ x hx).contDiffAt (aF x hx).contDiffAt
    (aG x hx).contDiffAt (fun k hk=>low k (hk.trans hn) x hx)

theorem MaterialSameCutJets.temporal {S : Set W} {F G : TX W→A} {r : ℕ}
    (low : MaterialSameCutJets S F G (r+1))
    (aF : ∀ x∈S,AnalyticAt ℝ F (0,x)) (aG : ∀ x∈S,AnalyticAt ℝ G (0,x)) :
    MaterialSameCutJets S (fun q=>fderiv ℝ F q eₜ) (fun q=>fderiv ℝ G q eₜ) r := by
  intro n hn x hx
  rw [jet_fderiv_time eₜ n (aF x hx).contDiffAt,jet_fderiv_time eₜ n (aG x hx).contDiffAt]
  exact low (n+1) (Nat.succ_le_succ hn) x hx

theorem MaterialSameCutJets.spatial [CompleteSpace W]
    {S : Set W} (oS : IsOpen S) {F G : TX W→A} {r : ℕ}
    (low : MaterialSameCutJets S F G r) (v : W)
    (aF : ∀ x∈S,AnalyticAt ℝ F (0,x)) (aG : ∀ x∈S,AnalyticAt ℝ G (0,x)) :
    MaterialSameCutJets S (fun q=>fderiv ℝ F q (0,v)) (fun q=>fderiv ℝ G q (0,v)) r := by
  intro n hn x hx
  have cut : (fun w=>jet eₜ n F (0,w))=ᶠ[𝓝 x]fun w=>jet eₜ n G (0,w) :=
    mem_of_superset (oS.mem_nhds hx) (low n hn)
  have face (U : TX W→A) (hU : AnalyticAt ℝ U (0,x)) :
      jet eₜ n (fun q=>fderiv ℝ U q (0,v)) (0,x)=
        fderiv ℝ (fun w=>jet eₜ n U (0,w)) x v := by
    rw [jet_dir eₜ (0,v) n hU.contDiffAt]
    exact (jet_space n hU v).symm.trans (congrArg (fun L : W→L[ℝ]A=>L v) (jet_space_cut n hU))
  rw [face F (aF x hx),face G (aG x hx),cut.fderiv_eq]

theorem MaterialSameCutJets.prod {S : Set W} {F G : TX W→A} {F' G' : TX W→B} {r : ℕ}
    (low : MaterialSameCutJets S F G r) (low' : MaterialSameCutJets S F' G' r)
    (aF : ∀ x∈S,AnalyticAt ℝ F (0,x)) (aG : ∀ x∈S,AnalyticAt ℝ G (0,x))
    (aF' : ∀ x∈S,AnalyticAt ℝ F' (0,x)) (aG' : ∀ x∈S,AnalyticAt ℝ G' (0,x)) :
    MaterialSameCutJets S (fun q=>(F q,F' q)) (fun q=>(G q,G' q)) r := by
  intro n hn x hx
  rw [jet_prod eₜ n (aF x hx).contDiffAt (aF' x hx).contDiffAt,
    jet_prod eₜ n (aG x hx).contDiffAt (aG' x hx).contDiffAt,low n hn x hx,low' n hn x hx]

#print axioms MaterialSameCutJets.comp
#print axioms MaterialSameCutJets.temporal
#print axioms MaterialSameCutJets.spatial
#print axioms MaterialSameCutJets.prod
end
end SAQG.Sections.Gravity.MaterialGramConnection
