import Gravity.Section27PillowGeneralCapJoint
import Gravity.Section27PillowGeneralExteriorPDE
import Gravity.Section27PillowGeneralWeldPDE

/-! Original §27 general measured source, single physical solution.
The jointly smooth real solution exists on one actual compact
screen: the original same-measure Poisson equation is compared on the
actual scaled cap chart, strict flat sheet, straight seam, and
circular weld chart. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open SAQG.Full.Gravity.ProductScreen.EdgeChart
open Set Filter Function Complex Laplacian
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1270000

/-- Original quiet-metric Poisson equation in exactly its actual
native coordinate data. The cap's Euclidean coordinate is divided by
the positive fixed weld scale. The native smoothness assertion uses
the original unscaled physical cap chart as well. -/
structure ActualGeneralPhysicalPoisson (I : Set ℝ) (F : ℝ)
    (P H : ℝ×FourCoreScreen→ℝ) : Prop where
  continuous : ContinuousOn H (I ×ˢ univ)
  nativeSmooth : ActualTimeNativeSmooth I H
  cap : ∀ t∈I,∀ w : Bool×Bool, ∀ y : ℂ, ‖y‖<resolvedCutoffSquare →
    ContDiffAt ℝ ∞ (generalPillowCapOutput H w) (t,y) ∧
      Δ (fun z=>generalPillowCapOutput H w (t,z)) y=actualGeneralPillowIsoSource F P w (t,y)
  flat : ∀ t∈I,∀ s : Bool, ∀ z : ℂ, z.re∈Ioo (-8:ℝ) 8 → z.im∈Ioo (-8:ℝ) 8 →
    concreteFlatSheet s (branchPair z)∈quietExterior →
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ=>H (p.1,concreteFlatSheet s (branchPair p.2))) (t,z) ∧
      Δ (fun y=>H (t,concreteFlatSheet s (branchPair y))) z=
        generalPillowContrast F P (t,concreteFlatSheet s (branchPair z))
  edge : ∀ t∈I,∀ axis side : Bool, ∀ z : ℂ, branchPair z∈safeEdgeDomain axis side →
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ=>H (p.1,edgeIntoQuiet axis side (branchPair p.2))) (t,z) ∧
      Δ (fun y=>H (t,edgeIntoQuiet axis side (branchPair y))) z=
        generalPillowContrast F P (t,edgeIntoQuiet axis side (branchPair z))
  weld : ∀ t∈I,∀ w : Bool×Bool, ∀ z : ℂ, branchPair z∈OldWeldAnnulus →
    ContDiffAt ℝ ∞ (generalPillowWeldOutput H w) (t,z) ∧
      Δ (fun y=>generalPillowWeldOutput H w (t,y)) z=generalPillowWeldSource F P w (t,z)

private theorem general_weld_matches_concrete_extension_near
    (H : ℝ×FourCoreScreen→ℝ) (w : Bool×Bool) (t : ℝ) (z : ℂ)
    (J : branchPair z∈OldWeldAnnulus) :
    (fun p : ℝ × ℂ=>actualPillowWeldScalar (fun x=>H (p.1,x)) w p.2)
      =ᶠ[𝓝 (t,z)] generalPillowWeldOutput H w := by
  have C : Continuous (fun a : ℝ × ℂ=>branchPair a.2) :=
    (Complex.continuous_re.prodMk Complex.continuous_im).comp continuous_snd
  have Θ := (C.continuousAt (x:=(t,z))) (actual_old_weld_annulus_is_open.mem_nhds J)
  filter_upwards [Θ] with p P
  have J₀ : branchPair p.2∈OldWeldAnnulus := P
  change actualPillowWeldScalar (fun x=>H (p.1,x)) w p.2=
    H (p.1,actualScalarChartToScreen (.weld w) (branchPair p.2))
  unfold actualPillowWeldScalar
  rw [dite_eq_left J₀,actual_scalar_weld_native_inverse w ⟨branchPair p.2,J₀⟩]

/-- Arbitrarily varying jointly smooth measured P, exact quiet mean,
one continuous and native-jointly-smooth physical H, and the
chartwise classical Poisson equation. No topology, fibre, cap
regularity, area compatibility, or existence asserted as a premise. -/
theorem original_actual_general_same_screen_joint_pde
    (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (I : Set ℝ) (IO : IsOpen I)
    (S : ActualTimeNativeSmooth I P) :
    ∃ H : ℝ×FourCoreScreen→ℝ, ActualGeneralPhysicalPoisson I F P H := by
  obtain ⟨U,H,C,HC,E⟩ := original_arbitrary_measured_source_one_physical_inverse F P I IO S
  have Per (t : ℝ) (T : t∈I) := (E t T).1
  have C₀ (t : ℝ) (T : t∈I) := (E t T).2.1
  have Ev (t : ℝ) (T : t∈I) := (E t T).2.2.1
  have Q (t : ℝ) (T : t∈I) := (E t T).2.2.2.1
  have L (t : ℝ) (T : t∈I) := (E t T).2.2.2.2
  have Cap := original_actual_general_all_cap_joint_pde F P U H I IO S C C₀ Per Ev Q L
  have Flat := original_actual_general_flat_joint_pde F P U H I IO C C₀ Q L
  have Edge := original_actual_general_edge_joint_pde F P U H I IO C C₀ Q L
  have Weld := original_actual_general_weld_joint_pde F P U H I IO C C₀ Q L
  refine ⟨H,⟨HC,?_,Cap,Flat,Edge,Weld⟩⟩
  apply actual_general_all_chart_joint_smooth_is_original_native H I
  · intro t T w z Z
    exact (Cap t T w z Z).1
  · intro t T s z X Y Z
    exact (Flat t T s z X Y Z).1
  · intro t T axis side z Z
    exact (Edge t T axis side z Z).1
  · intro t T w z Z
    exact (Weld t T w z Z).1.congr_of_eventuallyEq
      (general_weld_matches_concrete_extension_near H w t z Z)

#print axioms original_actual_general_same_screen_joint_pde
end
end SAQG.Full.Gravity.ProductScreen

