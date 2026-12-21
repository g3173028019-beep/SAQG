import Gravity.Section27PillowArbitraryFourier
import Mathlib.Topology.CompactOpen

/-! The one even jointly periodic solution descends continuously to
the actual space-time physical carrier. The choice of a topological
representative disappears by the exact checked wave-lattice and deck
relations. Joint continuity is derived by the two genuine quotients. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Filter Topology Function
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1120000

theorem actual_periodic_wrap_open_quotient : IsOpenQuotientMap wrap :=
  IsOpenQuotientMap.piMap (fun _ : Fin 2=>QuotientAddGroup.isOpenQuotientMap_mk)

def actualTimePhysicalDescendant (U : SpaceTime→ℝ) (p : ℝ×FourCoreScreen) : ℝ :=
  descend (fun x=>U (p.1,x))
    ((actual_pillow_physical_cover_quotient.surjective p.2).choose)

private theorem circularEvenOfPlane (f : Plane→ℝ) (P : LatticePeriodic f)
    (E : Function.Even f) (z : UnitAddTorus (Fin 2)) : descend f (-z)=descend f z := by
  obtain ⟨x,rfl⟩ := wrap_surjective z
  rw [←pillow_wrap_neg,descend_wrap f P,descend_wrap f P,E]

theorem actual_time_physical_descendant_readback
    (U : SpaceTime→ℝ) (t : ℝ)
    (P : LatticePeriodic (fun x=>U (t,x))) (E : Function.Even (fun x=>U (t,x))) (x : Plane) :
    actualTimePhysicalDescendant U (t,actualPillowPhysicalCover (wrap x))=U (t,x) := by
  let y := (actual_pillow_physical_cover_quotient.surjective (actualPillowPhysicalCover (wrap x))).choose
  have Y : actualPillowPhysicalCover y=actualPillowPhysicalCover (wrap x) :=
    (actual_pillow_physical_cover_quotient.surjective (actualPillowPhysicalCover (wrap x))).choose_spec
  have D := (actual_pillow_physical_cover_fibres (wrap x) y).1 Y.symm
  change descend (fun u=>U (t,u)) y=_
  rcases D with A|A
  · rw [A,descend_wrap _ P]
  · rw [A,circularEvenOfPlane _ P E,descend_wrap _ P]

theorem actual_time_physical_descendant_continuous
    (U : SpaceTime→ℝ) (I : Set ℝ) (IO : IsOpen I)
    (C : ContinuousOn U (I ×ˢ (univ : Set Plane)))
    (P : ∀ t∈I, LatticePeriodic (fun x=>U (t,x)))
    (E : ∀ t∈I, Function.Even (fun x=>U (t,x))) :
    ContinuousOn (actualTimePhysicalDescendant U) (I ×ˢ (univ : Set FourCoreScreen)) := by
  let : LocallyCompactSpace I := IO.locallyCompactSpace
  let V : I × Plane→ℝ := fun p=>U (p.1.val,p.2)
  have VC : Continuous V := C.comp_continuous
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd) (fun p=>⟨p.1.property,mem_univ _⟩)
  let A : I × UnitAddTorus (Fin 2)→ℝ := fun p=>descend (fun x=>U (p.1.val,x)) p.2
  have AC : Continuous A := by
    apply actual_periodic_wrap_open_quotient.isQuotientMap.continuous_lift_prod_right
    have R : (fun p : I × Plane=>A (p.1,wrap p.2))=V := by
      funext p
      exact descend_wrap _ (P p.1.val p.1.property) p.2
    rwa [R]
  let H : I × FourCoreScreen→ℝ := fun p=>actualTimePhysicalDescendant U (p.1.val,p.2)
  have HC : Continuous H := by
    apply actual_pillow_physical_cover_quotient.continuous_lift_prod_right
    have R : (fun p : I × UnitAddTorus (Fin 2)=>H (p.1,actualPillowPhysicalCover p.2))=A := by
      funext p
      obtain ⟨x,X⟩ := wrap_surjective p.2
      change actualTimePhysicalDescendant U (p.1.val,actualPillowPhysicalCover p.2)=
        descend (fun y=>U (p.1.val,y)) p.2
      rw [←X,actual_time_physical_descendant_readback U p.1.val (P _ p.1.property)
        (E _ p.1.property) x,descend_wrap _ (P _ p.1.property)]
    rwa [R]
  rw [continuousOn_iff_continuous_domRestrict]
  let j : (I ×ˢ (univ : Set FourCoreScreen))→I × FourCoreScreen :=
    fun p=>(⟨p.val.1,p.property.1⟩,p.val.2)
  have JC : Continuous j := ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtypeVal)
  exact HC.comp JC

#print axioms actual_periodic_wrap_open_quotient
#print axioms actual_time_physical_descendant_readback
#print axioms actual_time_physical_descendant_continuous
end
end SAQG.Full.Gravity.ProductScreen

