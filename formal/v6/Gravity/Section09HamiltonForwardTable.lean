import Mathlib.Tactic.DeriveFintype
import Gravity.Section09ForwardNativeInput
import Gravity.MaterialActualAxialPhysicalChart

/-! Literal first-jet table for the map to which §9 applies Hamilton III.1.1.3.
The metric entries use the actual immersion at the moved site `ψ q`. The
mark is measured at the original site `q`. This is not the alternative
target-dependent forward residual with `φ = ψ⁻¹`. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Matrix
open scoped BigOperators Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.QuietAnalyticMeridian SAQG.Sections.Gravity.QuietMaterialReference

abbrev HamiltonCoord := Fin 4 ⊕ Fin 13
abbrev HamiltonMetricRows := Fin 4 × Fin 4
abbrev HamiltonMetricSlot := Option (Fin 4) × HamiltonCoord
abbrev HamiltonMarkSlot := Bool × HamiltonCoord

private def hRead (x : MovingInput) : HamiltonCoord → ℝ
  | .inl i => originalMaterialSpacetimeDual i x
  | .inr i => x.2 i

def hDecode (a : HamiltonCoord → ℝ) : MovingInput :=
  ((a (.inl 0),a (.inl 1),a (.inl 2),a (.inl 3)),fun j=>a (.inr j))

private theorem hDecode_hRead (x : MovingInput) : hDecode (hRead x)=x := by
  rcases x with ⟨⟨t,x,z,y⟩,a⟩
  rfl

/-- The one array includes the moved immersion value/first derivatives,
the current coordinate Jacobian, the mark value/first angular derivative
at the unmoved site, independent exterior metric/mark, and the fixed
output window. The latter is a *value*, not composed with `ψ`. -/
inductive HamiltonForwardSlot
  | movedX : HamiltonMetricSlot → HamiltonForwardSlot
  | jac : HamiltonMetricRows → HamiltonForwardSlot
  | nativeMark : HamiltonMarkSlot → HamiltonForwardSlot
  | exterior : HamiltonMetricRows → HamiltonForwardSlot
  | exteriorMark : HamiltonForwardSlot
  | window : HamiltonForwardSlot
  deriving DecidableEq, Fintype

def actualHamiltonMetric (p : ChartParameters) (X : MovingInput→MovingInput) :
    MovingInput→MaterialSmallMatrix :=
  fun q=>Matrix.of (fun a b=>inducedGram p.κ
    (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X)
    (originalMaterialSpacetimeDirections a) (originalMaterialSpacetimeDirections b) q)

def actualHamiltonMark (p : ChartParameters) (X : MovingInput→MovingInput) :
    MovingInput→ℝ :=
  fun q=>movingActualMark p (X q,fderiv ℝ X q (originalMaterialSpacetimeDirections 3))

def actualHamiltonFirstJet (X ψ : MovingInput→MovingInput)
    (χ : MovingInput→ℝ) (b : MovingInput→MaterialSmallMatrix) (c : MovingInput→ℝ)
    (q : MovingInput) : HamiltonForwardSlot→ℝ
  | .movedX (none,a) => hRead (X (ψ q)) a
  | .movedX (some k,a) => hRead
      (fderiv ℝ X (ψ q) (originalMaterialSpacetimeDirections k)) a
  | .jac (a,i) => actualMaterialCoordinateJacobian ψ originalMaterialSpacetimeDirections
      originalMaterialSpacetimeDual q a i
  | .nativeMark (false,a) => hRead (X q) a
  | .nativeMark (true,a) => hRead (fderiv ℝ X q (originalMaterialSpacetimeDirections 3)) a
  | .exterior (i,j) => b q i j
  | .exteriorMark => c q
  | .window => χ q

def hMetricJet (a : HamiltonForwardSlot→ℝ) (i j : Fin 4) : RawNativeMetricJet MovingInput :=
  ((hDecode (fun b=>a (.movedX (none,b))),
     hDecode (fun b=>a (.movedX (some i,b))),
     hDecode (fun b=>a (.movedX (some j,b)))),0,0,0)

def hMarkJet (a : HamiltonForwardSlot→ℝ) : RawNativeMarkJet :=
  ((hDecode (fun b=>a (.nativeMark (false,b))),
     hDecode (fun b=>a (.nativeMark (true,b)))),a .window,a .exteriorMark)

def nativeHamiltonForwardMetric (p : ChartParameters) (i j : Fin 4)
    (a : HamiltonForwardSlot→ℝ) : ℝ :=
  a .window * (∑ k,∑ l,a (.jac (k,i))*a (.jac (l,j))*
    nativeRawMetricJetValue p (hMetricJet a k l)) +
  (1-a .window)*a (.exterior (i,j))

def nativeHamiltonForwardMark (p : ChartParameters) (a : HamiltonForwardSlot→ℝ) : ℝ :=
  nativeRawForwardMark p (hMarkJet a)

def nativeHamiltonForwardRow (p : ChartParameters) (i : Option HamiltonMetricRows) :
    (HamiltonForwardSlot→ℝ)→ℝ :=
  match i with
  | none => nativeHamiltonForwardMark p
  | some (a,b) => nativeHamiltonForwardMetric p a b

theorem original_Hamilton_mark_table_readback
    (p : ChartParameters) (X ψ : MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (b : MovingInput→MaterialSmallMatrix) (c : MovingInput→ℝ) (q : MovingInput) :
    nativeHamiltonForwardMark p (actualHamiltonFirstJet X ψ χ b c q) =
      χ q*actualHamiltonMark p X q+(1-χ q)*c q := by
  unfold nativeHamiltonForwardMark nativeRawForwardMark hMarkJet actualHamiltonMark
  change χ q * movingActualMark p (hDecode (hRead (X q)),
      hDecode (hRead (fderiv ℝ X q (originalMaterialSpacetimeDirections 3)))) +
    (1-χ q)*c q = _
  rw [hDecode_hRead,hDecode_hRead]

theorem original_Hamilton_moved_gram_table_readback
    (p : ChartParameters) (X ψ : MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (b : MovingInput→MaterialSmallMatrix) (c : MovingInput→ℝ) (q : MovingInput) (i j : Fin 4)
    (hX : DifferentiableAt ℝ X (ψ q))
    (hL : ∀ a,DifferentiableAt ℝ (fun x=>movingLaboratory p x a) (X (ψ q)))
    (hU : DifferentiableAt ℝ (movingU p) (X (ψ q))) :
    nativeRawMetricJetValue p (hMetricJet (actualHamiltonFirstJet X ψ χ b c q) i j) =
      actualHamiltonMetric p X (ψ q) i j := by
  let d := originalMaterialSpacetimeDirections
  have E : hMetricJet (actualHamiltonFirstJet X ψ χ b c q) i j =
    ((X (ψ q),fderiv ℝ X (ψ q) (d i),fderiv ℝ X (ψ q) (d j)),0,0,0) := by
    unfold hMetricJet
    change ((hDecode (hRead (X (ψ q))),hDecode (hRead (fderiv ℝ X (ψ q) (d i))),
      hDecode (hRead (fderiv ℝ X (ψ q) (d j)))),0,0,0) = _
    rw [hDecode_hRead,hDecode_hRead,hDecode_hRead]
  rw [E]
  exact original_native_raw_jet_metric_is_actual_induced_gram p X (fun _=>0) (fun _=>0)
    d originalMaterialSpacetimeDual (ψ q) i j hX hL hU

theorem original_Hamilton_metric_table_readback
    (p : ChartParameters) (X ψ : MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (b : MovingInput→MaterialSmallMatrix) (c : MovingInput→ℝ) (q : MovingInput) (i j : Fin 4)
    (hX : DifferentiableAt ℝ X (ψ q))
    (hL : ∀ a,DifferentiableAt ℝ (fun x=>movingLaboratory p x a) (X (ψ q)))
    (hU : DifferentiableAt ℝ (movingU p) (X (ψ q))) :
    nativeHamiltonForwardMetric p i j (actualHamiltonFirstJet X ψ χ b c q) =
      χ q*actualMaterialTensorPullback ψ originalMaterialSpacetimeDirections
        originalMaterialSpacetimeDual (actualHamiltonMetric p X) q i j+(1-χ q)*b q i j := by
  simp only [nativeHamiltonForwardMetric,actualMaterialTensorPullback,Matrix.of_apply,
    original_Hamilton_moved_gram_table_readback p X ψ χ b c q _ _ hX hL hU,
    actualHamiltonFirstJet]

/-- The coefficient table is first-order in the local physical data.
The moved-site sampling of those first jets remains an actual
composition, not a pointwise affine shift of Fourier channels. -/
theorem original_Hamilton_row_table_readback
    (p : ChartParameters) (X ψ : MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (b : MovingInput→MaterialSmallMatrix) (c : MovingInput→ℝ) (q : MovingInput)
    (hX : DifferentiableAt ℝ X (ψ q))
    (hL : ∀ a,DifferentiableAt ℝ (fun x=>movingLaboratory p x a) (X (ψ q)))
    (hU : DifferentiableAt ℝ (movingU p) (X (ψ q))) (row : Option HamiltonMetricRows) :
    nativeHamiltonForwardRow p row (actualHamiltonFirstJet X ψ χ b c q) =
      match row with
      | none => χ q*actualHamiltonMark p X q+(1-χ q)*c q
      | some (i,j) => χ q*actualMaterialTensorPullback ψ originalMaterialSpacetimeDirections
        originalMaterialSpacetimeDual (actualHamiltonMetric p X) q i j+(1-χ q)*b q i j := by
  cases row with
  | none => exact original_Hamilton_mark_table_readback p X ψ χ b c q
  | some k =>
    obtain ⟨i,j⟩ := k
    exact original_Hamilton_metric_table_readback p X ψ χ b c q i j hX hL hU

#print axioms original_Hamilton_mark_table_readback
#print axioms original_Hamilton_moved_gram_table_readback
#print axioms original_Hamilton_metric_table_readback
#print axioms original_Hamilton_row_table_readback
end SAQG.Sections.Gravity.MaterialGramConnection
