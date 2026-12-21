import Causal.Section12NativeDyadAction
import Causal.ChronologicalPoleArithmetic
/-! Columns of all three concrete independent measured length impulses. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12
noncomputable section
set_option maxHeartbeats 650000

private theorem controls (k : Fin 3) :
  (chronControl .direct k 0=(if k=0 then 1 else 0)) ∧
  (∀ j, chronControl .direct k (oldLengthSlot j)=(if k=1 then (unitLink .U j : ℝ) else 0)) ∧
  (∀ j, chronControl .direct k (newLengthSlot j)=(if k=2 then (unitLink .V j : ℝ) else 0)) := by
  fin_cases k <;> refine ⟨by rfl,?_,?_⟩ <;> intro j <;> cases j <;> rfl

theorem native_three_control_jets {x y h b : ℝ} (W : x<y) (A : 0<lineA b) :
   let d := lateralLineRegistration x y h b; let D := physD b x y
   let u := physCol h b x; let v := physCol h b y
   PoleJet d (chronControl .direct 0) (1/D^2) u v ∧
   PoleJet d (chronControl .direct 1) (1/D) (unitLink .U) v ∧
   PoleJet d (chronControl .direct 2) (-1/D) (unitLink .V) u := by
  dsimp only
  constructor
  · intro j k;rw [native_pole_slope_from_columns W A]
    simp only [(controls 0).1,(controls 0).2.1,(controls 0).2.2]
    norm_num [symdyad];ring
  constructor
  · intro j k;rw [native_pole_slope_from_columns W A]
    simp only [(controls 1).1,(controls 1).2.1,(controls 1).2.2]
    norm_num [symdyad];ring
  · intro j k;rw [native_pole_slope_from_columns W A]
    simp only [(controls 2).1,(controls 2).2.1,(controls 2).2.2]
    norm_num [symdyad];ring

theorem actual_control_aggregate :
   aggregated (unitLink .U)=northCol ∧ aggregated (unitLink .V)=southCol := by
  constructor <;> norm_num [aggregated,equatorSum,unitLink,northCol,southCol]

#print axioms native_three_control_jets
#print axioms actual_control_aggregate
end
end SAQG.Causal.FacetTransport
