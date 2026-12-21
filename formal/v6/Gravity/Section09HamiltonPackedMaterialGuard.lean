import Gravity.Section09HamiltonProtectedStateRange
import Gravity.Section09HamiltonDirectPackedRead

/-! The chartwise compact guard applies to the material component of
the actual packed state, not to an independently chosen observation. -/
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection

variable {J E M V : Type*} [Fintype J]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup M] [Module ℝ M] [UniformSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem continuous_tame_univ {A B : Type*}
    [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℝ B] [TopologicalSpace B]
    {p : ℕ→A→ℝ} {q : ℕ→B→ℝ} {f : A→B}
    (tame : SmoothTameOn p q univ f) : Continuous f := by
  obtain ⟨J,J0,JC,_,_⟩ := tame
  let v : Fin 0→A := fun i=>Fin.elim0 i
  let K : A→A×(Fin 0→A) := fun x=>(x,v)
  have KC : Continuous K := continuous_id.prodMk continuous_const
  have KM : MapsTo K univ (univ×ˢuniv) := fun _ _=>⟨mem_univ _,mem_univ _⟩
  exact continuousOn_univ.mp (((JC 0).comp KC.continuousOn KM).congr
    (fun x hx=>(J0 x hx v).symm))

theorem original_common_guard_of_actual_packed_material
    (S : RealTorusCinf PackedSectionSlot E) (M₀ : RealTorusCinf HamiltonCoord M)
    (route : StandardLinearTorusRoute S M₀)
    (n : ℕ) (project : J→CorrectionJet (HamiltonCoord→ℝ) n→L[ℝ]V)
    (center : J→TorusCover) (radius outer : J→ℝ) (margin : ∀ i,radius i<outer i)
    (O : J→Set (V×TorusCover)) (oO : ∀ i,IsOpen (O i)) (ref : E)
    (U₀ : Set E) (o₀ : IsOpen U₀) (b₀ : ref∈U₀)
    (refRegular : ∀ i,∀ q∈closedBall (center i) (radius i),
      (project i (actualCorrectionDirectionalJet coverAxis n
        (fun y j=>S.read ref y (.inl (.inl j))) q),q)∈O i) :
    ∃ (U : Set E) (K : J→Set (V×TorusCover)),
      IsOpen U ∧ ref∈U ∧ U⊆U₀ ∧
      (∀ i,IsCompact (K i) ∧ K i⊆O i ∩ Prod.snd ⁻¹' ball (center i) (outer i)) ∧
      ∀ a∈U,∀ i,∀ q∈closedBall (center i) (radius i),
        (project i (actualCorrectionDirectionalJet coverAxis n
          (fun y j=>S.read a y (.inl (.inl j))) q),q)∈K i := by
  let mat := periodicLinearRouteOf S M₀ packedForwardMaterialRead
  have path : ∀ a, M₀.read (mat a) = fun y j=>S.read a y (.inl (.inl j)) :=
    fun a=>periodicLinearRouteOf_exact S M₀ packedForwardMaterialRead a
  have mC : Continuous mat := continuous_tame_univ
    (route univ mat packedForwardMaterialRead isOpen_univ (fun a _ q=>congrFun (path a) q))
  obtain ⟨U,K,uO,inU,sub,guards,out⟩ :=
    original_projected_packed_all_states_common_compact_guards M₀ mat mC n project
      center radius outer margin O oO ref U₀ o₀ b₀ (fun i q hq=>by rw [path]; exact refRegular i q hq)
  exact ⟨U,K,uO,inU,sub,guards,fun a ha i q hq=>by simpa only [path] using out a ha i q hq⟩

#print axioms original_common_guard_of_actual_packed_material
end SAQG.Sections.Gravity.Hamilton09
