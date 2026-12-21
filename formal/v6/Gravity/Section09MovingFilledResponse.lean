import Gravity.Section09MovingResponse
import Gravity.Section09HamiltonExternal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
open SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialMarkRemainder
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The same correction and shift as the donor's metric/mark row lemmas:
the mark sees the unretreated immersion and the metric sees the
inverse-pulled request and the opposite axial motion. -/
def filledMovingResponse (L : Site H)
    (ψ Ψ : H→H) (e : Fin 4→H→L[ℝ]ℝ) (χ : H→ℝ)
    (B h : H→MaterialSmallMatrix) (c m : H→ℝ) (t : ℝ) (q : H) :
    MaterialSmallMatrix × ℝ :=
  let u := actualMaterialTensorPullback Ψ L.d e h
  let g := actualMaterialTensorPullback ψ L.d e (fun x=>L.pathMetric u m (t,x))
  let mark := fun x=>movingActualMark L.p
    (actualMovingMarkJet (fun z=>L.X z+t • L.correction u m z) (L.d 3) x)
  filledOutput χ (fun x=>(g x,mark x)) (fun x=>(B x+t • h x,c x+t*m x)) q

theorem original_moving_valid_filled_response
    (L : Site H) (O : Set H) (a : L.Valid O)
    (ψ Ψ : H→H) (e : Fin 4→H→L[ℝ]ℝ) (χ : H→ℝ)
    (B h : H→MaterialSmallMatrix) (c m : H→ℝ)
    (q : H) (hd : ∀ i j,e i (L.d j)=if i=j then 1 else 0)
    (hψ : χ q≠0→DifferentiableAt ℝ ψ q) (hΨ : χ q≠0→DifferentiableAt ℝ Ψ (ψ q))
    (plane : χ q≠0→RespectsMaterialCoordinatePlane ψ L.d e q)
    (inverse : χ q≠0→Ψ ∘ ψ =ᶠ[𝓝 q] id)
    (hh : ∀ x∈O,MaterialSmoothRows (actualMaterialTensorPullback Ψ L.d e h) x)
    (hm : ∀ x∈O,ContDiffAt ℝ ∞ m x)
    (hq : χ q≠0→q∈O) (hs : χ q≠0→ψ q∈O)
    (sym : χ q≠0→∀ i j,actualMaterialTensorPullback Ψ L.d e h (ψ q) i j =
      actualMaterialTensorPullback Ψ L.d e h (ψ q) j i) :
    (∀ i j,HasDerivAt (fun t : ℝ=>(filledMovingResponse L ψ Ψ e χ B h c m t q).1 i j)
      (h q i j) 0) ∧ HasDerivAt (fun t : ℝ=>(filledMovingResponse L ψ Ψ e χ B h c m t q).2)
      (m q) 0 := by
  let u := actualMaterialTensorPullback Ψ L.d e h
  let A := fun (t : ℝ) (i j : Fin 4)=>actualMaterialTensorPullback ψ L.d e
    (fun y=>L.pathMetric u m (t,y)) q i j
  let M := fun t : ℝ=>movingActualMark L.p
    (actualMovingMarkJet (fun z=>L.X z+t • L.correction u m z) (L.d 3) q)
  have xs (b s : ℝ) : HasDerivAt (fun t : ℝ=>b+t*s) s 0 := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const s).const_add b
  have med (i j : Fin 4) (ρ : χ q≠0) : HasDerivAt (fun t=>A t i j) (h q i j) 0 :=
    a.pulled_metric ψ Ψ e hd (hψ ρ) (hΨ ρ) (plane ρ) (inverse ρ) h hh hm (hs ρ) (sym ρ) i j
  have mk (ρ : χ q≠0) : HasDerivAt M (m q) 0 :=
    a.mark_derivative hh (hm q (hq ρ)) (hq ρ)
  constructor
  · intro i j
    change HasDerivAt (fun t : ℝ=>χ q*A t i j+(1-χ q)*(B q i j+t*h q i j)) (h q i j) 0
    by_cases Z : χ q=0
    · simpa only [Z,zero_mul,sub_zero,one_mul,zero_add] using xs (B q i j) (h q i j)
    · convert ((med i j Z).const_mul (χ q)).add
        ((xs (B q i j) (h q i j)).const_mul (1-χ q)) using 1; ring
  · change HasDerivAt (fun t : ℝ=>χ q*M t+(1-χ q)*(c q+t*m q)) (m q) 0
    by_cases Z : χ q=0
    · simpa only [Z,zero_mul,sub_zero,one_mul,zero_add] using xs (c q) (m q)
    · convert ((mk Z).const_mul (χ q)).add ((xs (c q) (m q)).const_mul (1-χ q))
        using 1; ring

#print axioms original_moving_valid_filled_response
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
