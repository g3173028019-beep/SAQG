import Gravity.Section09HamiltonSplitTame

/-! Actual target extension/readback for §9, lines 2814–2845.
The parameter space is the same eleven-channel periodic smooth section
space as the filled operator. On the smaller tube the extension is
the identity, and off the cutoff support it remains the original output. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]

def originalPhysicalTargetExtension (T : PhysicalTarget F) (w : PhysicalTargetWeight) (base : F) :
    F→F := fun wanted=>base+physicalTargetMultiplier T w (wanted-base)

theorem original_fixed_eleven_multiplier_continuous
    (T : PhysicalTarget F) (w : PhysicalTargetWeight)
    (fixed : StandardFixedElevenTargetMultiplication T.graded T) :
    Continuous (physicalTargetMultiplier T w : F→F) := by
  obtain ⟨J,J0,JC,_,_⟩:=fixed univ w isOpen_univ
  let z0 : F×F→(F×F)×(Fin 0→F×F) := fun z=>(z,fun _=>(0,0))
  have zC : Continuous z0 := continuous_id.prodMk continuous_const
  have maps : MapsTo z0 ((univ : Set F)×ˢ(univ : Set F))
      (((univ : Set F)×ˢ(univ : Set F))×ˢuniv) := by
    intro z hz
    exact ⟨hz,mem_univ _⟩
  have C := (JC 0).comp' zC.continuousOn maps
  have h : ContinuousOn (fun z : F×F=>(z.1,physicalTargetMultiplier T w z.2))
      ((univ : Set F)×ˢ(univ : Set F)) := by
    refine C.congr ?_
    intro z hz
    exact (J0 z hz _).symm
  have H : Continuous (fun z : F×F=>(z.1,physicalTargetMultiplier T w z.2)) := by
    simpa only [univ_prod_univ,continuousOn_univ] using h
  exact H.snd.comp (continuous_const.prodMk continuous_id : Continuous (fun x : F=>((0:F),x)))

theorem original_eleven_target_extension_continuous
    (T : PhysicalTarget F) (w : PhysicalTargetWeight) (base : F)
    (fixed : StandardFixedElevenTargetMultiplication T.graded T) :
    Continuous (originalPhysicalTargetExtension T w base) := by
  let : IsTopologicalAddGroup F := T.graded.topologicalAdd
  exact continuous_const.add ((original_fixed_eleven_multiplier_continuous T w fixed).comp
    (continuous_id.sub continuous_const))

theorem original_eleven_target_extension_base
    (T : PhysicalTarget F) (w : PhysicalTargetWeight) (base : F) :
    originalPhysicalTargetExtension T w base base=base := by
  simp [originalPhysicalTargetExtension]

theorem original_eleven_target_extension_rows
    (T : PhysicalTarget F) (w : PhysicalTargetWeight) (base wanted : F)
    (a : TorusCover) (i : HamiltonPhysicalRow) :
    T.read (originalPhysicalTargetExtension T w base wanted) a i =
      T.read base a i + w.value a*(T.read wanted a i-T.read base a i) := by
  simp only [originalPhysicalTargetExtension,map_add,Pi.add_apply,original_eleven_target_split_read,
    map_sub,Pi.sub_apply]
  ring

theorem original_eleven_target_extension_on_smaller
    (T : PhysicalTarget F) (w : PhysicalTargetWeight) (base wanted : F)
    (a : TorusCover) (one : w.value a=1) :
    decodePhysicalTargetField T (originalPhysicalTargetExtension T w base wanted) a =
      decodePhysicalTargetField T wanted a := by
  change decodeHamiltonPhysical (T.read _ a)=decodeHamiltonPhysical (T.read wanted a)
  congr 1
  funext i
  rw [original_eleven_target_extension_rows,one]
  ring

theorem original_eleven_target_extension_off_cutoff
    (T : PhysicalTarget F) (w : PhysicalTargetWeight) (base wanted : F)
    (a : TorusCover) (zero : w.value a=0) :
    decodePhysicalTargetField T (originalPhysicalTargetExtension T w base wanted) a =
      decodePhysicalTargetField T base a := by
  change decodeHamiltonPhysical (T.read _ a)=decodeHamiltonPhysical (T.read base a)
  congr 1
  funext i
  simp only [original_eleven_target_extension_rows,zero,zero_mul,add_zero]

theorem original_eleven_target_extension_periodic
    (T : PhysicalTarget F) (w : PhysicalTargetWeight) (base wanted : F)
    (a : TorusCover) (l : Fin 4→ℤ) :
    decodePhysicalTargetField T (originalPhysicalTargetExtension T w base wanted) (a+torusLattice l) =
      decodePhysicalTargetField T (originalPhysicalTargetExtension T w base wanted) a := by
  unfold decodePhysicalTargetField
  rw [T.periodic]

section Apply
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]

/-- The target extension and restriction obligations are all supplied by
the original fixed cutoff on the same auxiliary torus; the Hamilton
hypotheses for the nonlinear physical map stay explicit. -/
theorem original_section09_lift_with_exact_periodic_target_extension
    (p : TameFrechetGrade E) (T : PhysicalTarget F) (H : HamiltonIII113 p T.graded)
    (U : Set E) (openU : IsOpen U) (Φ : E→F) (D : E→E→L[ℝ]F) (R : E→F→L[ℝ]E)
    (forwardTame : SmoothTameOn (fun n=>p.seminorms n) T.grade U Φ)
    (deriv : IsActualDifferentialOn U Φ D)
    (inverseTame : SmoothTameOn (productGrade (fun n=>p.seminorms n) T.grade)
      (fun n=>p.seminorms n) (U×ˢuniv) (fun z : E×F=>R z.1 z.2))
    (rightInverse : ∀ x∈U,∀ k,D x (R x k)=k)
    (x₀ : E) (x₀U : x₀∈U) (w : PhysicalTargetWeight)
    (fixed : StandardFixedElevenTargetMultiplication T.graded T)
    (smaller : Set TorusCover) (one : ∀ a∈smaller,w.value a=1)
    (physical exterior : E→TorusCover→MaterialSmallMatrix×ℝ)
    (realized : ∀ x∈U,∀ a∈smaller,decodePhysicalTargetField T (Φ x) a=
      filledOutput w.value (physical x) (exterior x) a) :
    ∀ᶠ wanted in 𝓝 (Φ x₀),∃ x∈U,∀ a∈smaller,
      physical x a=decodePhysicalTargetField T wanted a :=
  original_section09_local_metric_mark_lift_via_hamilton p T.graded H U openU Φ D R
    forwardTame deriv inverseTame rightInverse x₀ x₀U (Φ x₀)
    (originalPhysicalTargetExtension T w (Φ x₀))
    (original_eleven_target_extension_continuous T w (Φ x₀) fixed).continuousAt
    (original_eleven_target_extension_base T w (Φ x₀))
    (decodePhysicalTargetField T) (decodePhysicalTargetField T) physical exterior
    smaller w.value one realized
    (fun s a ha=>original_eleven_target_extension_on_smaller T w (Φ x₀) s a (one a ha))

end Apply

#print axioms original_fixed_eleven_multiplier_continuous
#print axioms original_eleven_target_extension_continuous
#print axioms original_eleven_target_extension_base
#print axioms original_eleven_target_extension_rows
#print axioms original_eleven_target_extension_on_smaller
#print axioms original_eleven_target_extension_off_cutoff
#print axioms original_eleven_target_extension_periodic
#print axioms original_section09_lift_with_exact_periodic_target_extension
end SAQG.Sections.Gravity.Hamilton09
