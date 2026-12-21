import Gravity.Section09HamiltonTameForward
import Gravity.Section09MovingLiteralValid
import Gravity.Section09MovingActualNativeSite

/-! Exact finite native forward kernel on the *same moving physical
collars*. The fourth jet is needed to choose the common neighborhood;
the forward operator itself uses order one at each of its two sites. -/
noncomputable section
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1200
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)

abbrev NativeForwardArray := HamiltonForwardSlot→ℝ
local notation "d" => originalMaterialSpacetimeDirections

def hForwardMetricBase (a : NativeForwardArray) : MovingInput :=
  hDecode (fun j=>a (.movedX (none,j)))

def hForwardMarkSeed (a : NativeForwardArray) : MovingInput×MovingInput :=
  (hMarkJet a).1

def hForwardDomain (D : Set MovingInput) (M : Set (MovingInput×MovingInput)) : Set NativeForwardArray :=
  hForwardMetricBase ⁻¹' D ∩ hForwardMarkSeed ⁻¹' M

private theorem hDecode_smooth : ContDiff ℝ ∞ hDecode := by
  have P (s : HamiltonCoord) : ContDiff ℝ ∞ (fun a : HamiltonCoord→ℝ=>a s) :=
    contDiff_apply ℝ (fun _ : HamiltonCoord=>ℝ) s
  have L := (P (.inl 0)).prodMk ((P (.inl 1)).prodMk ((P (.inl 2)).prodMk (P (.inl 3))))
  exact L.prodMk (contDiff_pi.mpr fun i=>P (.inr i))

private theorem hForwardMetricBase_smooth : ContDiff ℝ ∞ hForwardMetricBase :=
  hDecode_smooth.comp (contDiff_pi.mpr fun j=>contDiff_apply ℝ (fun _ : HamiltonForwardSlot=>ℝ) (.movedX (none,j)))

private theorem hForwardMarkSeed_smooth : ContDiff ℝ ∞ hForwardMarkSeed :=
  (hDecode_smooth.comp (contDiff_pi.mpr fun j=>contDiff_apply ℝ (fun _ : HamiltonForwardSlot=>ℝ) (.nativeMark (false,j)))).prodMk
    (hDecode_smooth.comp (contDiff_pi.mpr fun j=>contDiff_apply ℝ (fun _ : HamiltonForwardSlot=>ℝ) (.nativeMark (true,j))))

theorem original_native_forward_finite_domain_open (D : Set MovingInput) (M : Set (MovingInput×MovingInput))
    (dO : IsOpen D) (mO : IsOpen M) : IsOpen (hForwardDomain D M) :=
  (dO.preimage hForwardMetricBase_smooth.continuous).inter
    (mO.preimage hForwardMarkSeed_smooth.continuous)

theorem original_native_forward_finite_kernel_smooth (p : ChartParameters)
    (D : Set MovingInput) (M : Set (MovingInput×MovingInput))
    (hD : SmoothPhysicalProfileChart p D) (oM : IsOpen M)
    (hM : ContDiffOn ℝ ∞ (movingActualMark p) M) (r : Option HamiltonMetricRows) :
    ContDiffOn ℝ ∞ (nativeHamiltonForwardRow p r) (hForwardDomain D M) := by
  intro a ha
  apply ContDiffAt.contDiffWithinAt
  cases r with
  | none =>
    have O := (hM _ ha.2).contDiffAt (oM.mem_nhds ha.2)
    have V := O.comp a hForwardMarkSeed_smooth.contDiffAt
    have χ := (contDiff_apply (n:=∞) ℝ (fun _ : HamiltonForwardSlot=>ℝ) HamiltonForwardSlot.window).contDiffAt (x:=a)
    have E := (contDiff_apply (n:=∞) ℝ (fun _ : HamiltonForwardSlot=>ℝ) HamiltonForwardSlot.exteriorMark).contDiffAt (x:=a)
    exact (χ.mul V).add ((contDiffAt_const.sub χ).mul E)
  | some ij =>
    exact original_Hamilton_metric_coefficient_smooth p a ij.1 ij.2 (hD _ ha.1)

theorem original_actual_forward_table_base_and_mark
    (X ψ : MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (b : MovingInput→MaterialSmallMatrix) (c : MovingInput→ℝ) (q : MovingInput) :
    hForwardMetricBase (actualHamiltonFirstJet X ψ χ b c q)=X (ψ q) ∧
    hForwardMarkSeed (actualHamiltonFirstJet X ψ χ b c q)=actualMovingMarkJet X (d 3) q := by
  constructor
  · rcases e : X (ψ q) with ⟨⟨t,x,z,y⟩,v⟩
    simp only [hForwardMetricBase,actualHamiltonFirstJet,e]
    rfl
  · rcases e₀ : X q with ⟨⟨t,x,z,y⟩,v⟩
    rcases e₁ : fderiv ℝ X q (d 3) with ⟨⟨T,X₁,Z,Y⟩,V⟩
    rfl

theorem original_actual_forward_uses_same_valid_native_sites
    (L : Site MovingInput) (same : L.d=d) {O : Set MovingInput} (reg : L.Valid O)
    (ψ : MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (b : MovingInput→MaterialSmallMatrix) (c : MovingInput→ℝ) {q : MovingInput}
    (base : q∈O) (moved : ψ q∈O) (r : Option HamiltonMetricRows) :
    let a := actualHamiltonFirstJet L.X ψ χ b c q
    (MaterialSmoothFieldAt (movingLaboratory L.p) (movingU L.p) (movingInv L.p) (hForwardMetricBase a) ∧
      ContDiffAt ℝ ∞ (movingActualMark L.p) (hForwardMarkSeed a)) ∧
    nativeHamiltonForwardRow L.p r a =
      readHamiltonPair (filledOutput χ (actualHamiltonPhysicalOutput L.p L.X ψ)
        (fun z=>(b z,c z)) q) r := by
  intro a
  obtain ⟨H,M⟩ := original_actual_forward_table_base_and_mark L.X ψ χ b c q
  have D := (reg.2 _ moved).1
  have E := (reg.2 _ base).1
  have F : MaterialSmoothFieldAt (movingLaboratory L.p) (movingU L.p) (movingInv L.p) (L.X (ψ q)) :=
    ⟨fun i=>(D.chart.lab i).contDiffAt.of_le le_top,D.chart.compact.contDiffAt.of_le le_top,
      D.chart.inverse.contDiffAt.of_le le_top⟩
  have markActual := E.mark
  rw [same] at markActual
  refine ⟨⟨H.symm ▸ F,M.symm ▸ markActual⟩,?_⟩
  rw [←original_Hamilton_read_paired_output,
    original_Hamilton_finite_table_is_exact_filled_output L.p L.X ψ χ b c q
      (D.sx.differentiableAt (by simp)) (fun i=>(D.chart.lab i).differentiableAt)
      D.chart.compact.differentiableAt]

#print axioms original_native_forward_finite_domain_open
#print axioms original_native_forward_finite_kernel_smooth
#print axioms original_actual_forward_table_base_and_mark
#print axioms original_actual_forward_uses_same_valid_native_sites
end SAQG.Sections.Gravity.Hamilton09
