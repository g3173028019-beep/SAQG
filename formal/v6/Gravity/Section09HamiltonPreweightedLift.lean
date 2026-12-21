import Gravity.Section09HamiltonPreweighted
import Gravity.Section09HamiltonTargetExtension

/-! The direct Hamilton endpoint for the already target-weighted,
zero-extended physical pieces. No unweighted periodic extension is
assumed or used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

private theorem preweighted_continuous_direction
    (p : TameFrechetGrade E) (T : PhysicalTarget F) (U : Set E) (B : E→F→ₗ[ℝ]E)
    (tame : SmoothTameOn (productGrade (fun j=>p.seminorms j) T.grade)
      (fun j=>p.seminorms j) (U ×ˢ univ) (fun z : E×F=>B z.1 z.2))
    (x : E) (hx : x∈U) : Continuous (B x) := by
  obtain ⟨J,J0,JC,_,_⟩ := tame
  let v : Fin 0→E×F := fun i=>Fin.elim0 i
  let K : F→(E×F)×(Fin 0→E×F) := fun k=>((x,k),v)
  have Kc : Continuous K := (continuous_const.prodMk continuous_id).prodMk continuous_const
  have KM : MapsTo K (univ : Set F) (((U ×ˢ univ) : Set (E×F)) ×ˢ univ) :=
    fun k _=>⟨⟨hx,mem_univ k⟩,mem_univ v⟩
  have G := (JC 0).comp Kc.continuousOn KM
  exact continuousOn_univ.mp (G.congr (fun k _=>(J0 (x,k) ⟨hx,mem_univ k⟩ v).symm))

theorem original_section09_preweighted_lift_with_physical_extension {n : ℕ}
    (p : TameFrechetGrade E) (T : PhysicalTarget F) (H : HamiltonIII113 p T.graded)
    (U : Set E) (openU : IsOpen U) (Φ : E→F) (D : E→E→L[ℝ]F)
    (forwardTame : SmoothTameOn (fun j=>p.seminorms j) T.grade U Φ)
    (deriv : IsActualDifferentialOn U Φ D)
    (θ : Fin n→PhysicalTargetWeight) (w : PhysicalTargetWeight)
    (partition : ∀ q,w.value q≠0→∑ i,(θ i).value q=1)
    (piece : Fin n→E→F→ₗ[ℝ]E) (outside : E→F→ₗ[ℝ]E)
    (pieceRows : ∀ x∈U,∀ k i q r,T.read (D x (piece i x k)) q r=
      w.value q*T.read (physicalTargetMultiplier T (θ i) k) q r)
    (outsideRows : ∀ x∈U,∀ k q r,T.read (D x (outside x k)) q r=(1-w.value q)*T.read k q r)
    (pieceTame : ∀ i,SmoothTameOn (productGrade (fun j=>p.seminorms j) T.grade)
      (fun j=>p.seminorms j) (U ×ˢ univ) (fun z : E×F=>piece i z.1 z.2))
    (outsideTame : SmoothTameOn (productGrade (fun j=>p.seminorms j) T.grade)
      (fun j=>p.seminorms j) (U ×ˢ univ) (fun z : E×F=>outside z.1 z.2))
    (x₀ : E) (x₀U : x₀∈U)
    (fixed : StandardFixedElevenTargetMultiplication T.graded T)
    (smaller : Set TorusCover) (one : ∀ a∈smaller,w.value a=1)
    (physical exterior : E→TorusCover→MaterialSmallMatrix×ℝ)
    (realized : ∀ x∈U,∀ a∈smaller,decodePhysicalTargetField T (Φ x) a=
      filledOutput w.value (physical x) (exterior x) a) :
    ∀ᶠ wanted in 𝓝 (Φ x₀),∃ x∈U,∀ a∈smaller,
      physical x a=decodePhysicalTargetField T wanted a := by
  classical
  let B := actualPreweightedInverse piece outside
  have G := original_Hamilton_preweighted_eleven_inverse_jointly_tame p T U openU
    (fun x=>(D x).toLinearMap) θ w.value partition piece outside
    pieceRows outsideRows pieceTame outsideTame
  let R (x : E) : F→L[ℝ]E :=
    if hx : x∈U then ⟨B x,preweighted_continuous_direction p T U B G.2 x hx⟩ else 0
  have read (x : E) (hx : x∈U) (k : F) : R x k=B x k := by simp [R,hx]
  have tameR : SmoothTameOn (productGrade (fun j=>p.seminorms j) T.grade)
      (fun j=>p.seminorms j) (U ×ˢ univ) (fun z : E×F=>R z.1 z.2) :=
    smoothTameOn_congrOn _ _ _ (fun z hz=>(read z.1 hz.1 z.2).symm) G.2
  have right : ∀ x∈U,∀ k,D x (R x k)=k := by
    intro x hx k
    rw [read x hx]
    exact G.1 x hx k
  exact original_section09_lift_with_exact_periodic_target_extension p T H U openU Φ D R
    forwardTame deriv tameR right x₀ x₀U w fixed smaller one physical exterior realized

#print axioms original_section09_preweighted_lift_with_physical_extension
end SAQG.Sections.Gravity.Hamilton09
