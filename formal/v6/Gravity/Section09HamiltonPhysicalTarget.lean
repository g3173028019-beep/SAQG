import Gravity.Section09HamiltonTameForward
import Gravity.MaterialActualMissingNormal

/-! The literal Hamilton target consists of ten independent symmetric
metric rows and one scalar mark, never an unrestricted 4×4 matrix. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
open Matrix
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection

def HamiltonTenPair : Fin 10→HamiltonMetricRows :=
  Fin.cases (0,0) materialNineMetricPair

abbrev HamiltonPhysicalRow := Option (Fin 10)

def physicalOutputRow : HamiltonPhysicalRow→Option HamiltonMetricRows :=
  Option.map HamiltonTenPair

def encodeHamiltonPhysical (p : MaterialSmallMatrix×ℝ) : HamiltonPhysicalRow→ℝ :=
  fun r=>readHamiltonPair p (physicalOutputRow r)

def decodeHamiltonMetric (a : Fin 10→ℝ) : MaterialSmallMatrix :=
  !![a 0,a 1,a 2,a 3;
     a 1,a 4,a 5,a 6;
     a 2,a 5,a 7,a 8;
     a 3,a 6,a 8,a 9]

def decodeHamiltonPhysical (a : HamiltonPhysicalRow→ℝ) : MaterialSmallMatrix×ℝ :=
  (decodeHamiltonMetric (fun i=>a (some i)),a none)

theorem original_Hamilton_decoded_output_metric_symmetric
    (a : HamiltonPhysicalRow→ℝ) (i j : Fin 4) :
    (decodeHamiltonPhysical a).1 i j=(decodeHamiltonPhysical a).1 j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem original_Hamilton_encode_decoded_eleven (a : HamiltonPhysicalRow→ℝ) :
    encodeHamiltonPhysical (decodeHamiltonPhysical a)=a := by
  funext r
  cases r with
  | none => rfl
  | some i => fin_cases i <;> rfl

theorem original_Hamilton_decoded_eleven_equals_full_symmetric_pair
    (p : MaterialSmallMatrix×ℝ) (symm : ∀ i j,p.1 i j=p.1 j i) :
    decodeHamiltonPhysical (encodeHamiltonPhysical p)=p := by
  apply Prod.ext
  · ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | apply symm
  · rfl

theorem original_Hamilton_eleven_metric_mark_rows_separate
    (p q : MaterialSmallMatrix×ℝ) (hp : ∀ i j,p.1 i j=p.1 j i)
    (hq : ∀ i j,q.1 i j=q.1 j i)
    (same : ∀ r,readHamiltonPair p (physicalOutputRow r)=readHamiltonPair q (physicalOutputRow r)) :
    p=q := by
  have E : encodeHamiltonPhysical p=encodeHamiltonPhysical q := funext same
  rw [←original_Hamilton_decoded_eleven_equals_full_symmetric_pair p hp,E,
    original_Hamilton_decoded_eleven_equals_full_symmetric_pair q hq]

theorem original_Hamilton_eleven_exterior_readback_has_original_row
    (a : HamiltonPhysicalRow→ℝ) (r : HamiltonPhysicalRow) :
    readHamiltonPair (decodeHamiltonPhysical a) (physicalOutputRow r)=a r :=
  congrFun (original_Hamilton_encode_decoded_eleven a) r

#print axioms original_Hamilton_decoded_output_metric_symmetric
#print axioms original_Hamilton_encode_decoded_eleven
#print axioms original_Hamilton_decoded_eleven_equals_full_symmetric_pair
#print axioms original_Hamilton_eleven_metric_mark_rows_separate
#print axioms original_Hamilton_eleven_exterior_readback_has_original_row

end SAQG.Sections.Gravity.Hamilton09

