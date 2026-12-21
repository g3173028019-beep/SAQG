import Gravity.Section09MovingFilledPathIdentity

/-! The actual registered donor collar supplies the exact path identity
for all sufficiently small times; the physical derivative can therefore
be read on the original fixed-window Hamilton line without a separate
assumption identifying the two paths. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Hamilton09
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual
attribute [local irreducible] targetPair movingLaboratory movingU movingInv movingActualMark

theorem original_moving_valid_donor_Hamilton_path_germ
    (L : Site MovingInput) (coord : L.d=d) (O : Set MovingInput) (a : L.Valid O)
    (ψ Ψ : MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (B h : MovingInput→MaterialSmallMatrix) (c m : MovingInput→ℝ) (q : MovingInput)
    (hψ : χ q≠0→DifferentiableAt ℝ ψ q)
    (plane : χ q≠0→RespectsMaterialCoordinatePlane ψ d e q)
    (hh : ∀ x∈O,MaterialSmoothRows (actualMaterialTensorPullback Ψ d e h) x)
    (hm : ∀ x∈O,ContDiffAt ℝ ∞ m x)
    (hq : χ q≠0→ψ q∈O) :
    let u := actualMaterialTensorPullback Ψ d e h
    (fun t=>fullHamiltonFilledLine L.p L.X ψ (L.correction u m) (L.shift u m) χ B h c m t q)
      =ᶠ[𝓝 (0:ℝ)] fun t=>filledMovingResponse L ψ Ψ e χ B h c m t q := by
  intro u
  by_cases z : χ q=0
  · exact Eventually.of_forall fun t=>by
      simp only [fullHamiltonFilledLine,filledMovingResponse,filledOutput,z,zero_smul,zero_add]
  have hr := hq z
  let r := ψ q
  let ξ := L.shift u m
  let W := L.correction u m
  let A := fun t=>materialAxialRetreat d ξ t
  let Xₜ := fun (t : ℝ) (x : MovingInput)=>L.X x+t • W x
  have Sξ (k : Fin 4) : ContDiffAt ℝ ∞ (fun x=>ξ x k) r :=
    a.smShift hh (hm r hr) hr k
  have SV : ContDiffAt ℝ ∞ (materialAxialVelocity d ξ) r :=
    ContDiffAt.sum (s:=Finset.univ) fun k _=>(Sξ k).smul contDiffAt_const
  have S (t : ℝ) : ContDiffAt ℝ ∞ (fun z : ℝ×MovingInput=>A z.1 z.2) (t,r) := by
    have D : ContDiffAt ℝ ∞
        (materialAxialVelocity d ξ ∘ (Prod.snd : ℝ×MovingInput→MovingInput)) (t,r) :=
      ContDiffAt.comp (g:=materialAxialVelocity d ξ) (f:=(Prod.snd : ℝ×MovingInput→MovingInput))
        (t,r) SV contDiffAt_snd
    exact contDiffAt_snd.sub (contDiffAt_fst.smul D)
  have V : Tendsto (fun t=>A t r) (𝓝 (0:ℝ)) (𝓝 r) := by
    have W₀ := (original_material_axial_retreat_velocity d ξ r).continuousAt.tendsto
    simpa only [A,materialAxialRetreat,zero_smul,sub_zero] using W₀
  have T : Tendsto (fun t=>L.path u m (t,r)) (𝓝 (0:ℝ)) (𝓝 (L.X r)) := by
    have T₀ := (a.path_deriv hh (hm r hr) hr).continuousAt.tendsto
    have Z : L.path u m (0,r)=L.X r := move_zero _ _ _ _ _
    rwa [Z] at T₀
  have E (t : ℝ) : L.path u m (t,r)=Xₜ t (A t r) := by
    simp only [path,move,coord,Xₜ,W,ξ,A]
  filter_upwards [V.eventually (a.1.mem_nhds hr),
    T.eventually ((a.2 r hr).1.chart.eventually)] with t ar chart
  have chart' : AnalyticFieldAt (movingLaboratory L.p) (movingU L.p) (movingInv L.p)
      (Xₜ t (A t r)) := by simpa only [E t] using chart
  have sX : ContDiffAt ℝ ∞ (Xₜ t) (A t r) :=
    ((a.2 _ ar).1.sx).add
      ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : MovingInput=>t) (A t r)).smul
        (a.smCorrection hh (hm _ ar) ar))
  have sP : ContDiffAt ℝ ∞ (L.path u m) (t,r) := by
    have P₁ := ((a.2 _ ar).1.sx).comp (t,r) (S t)
    have P₂ := (a.smCorrection hh (hm _ ar) ar).comp (t,r) (S t)
    unfold path
    rw [coord]
    change ContDiffAt ℝ ∞
      (fun z : ℝ×MovingInput=>L.X (A z.1 z.2)+z.1 • W (A z.1 z.2)) (t,r)
    exact P₁.add (contDiffAt_fst.smul P₂)
  have hP : MaterialSmoothFieldAt (movingLaboratory L.p ∘ L.path u m)
      (movingU L.p ∘ L.path u m) (movingInv L.p ∘ L.path u m) (t,r) :=
    ⟨fun k=>((chart.lab k).contDiffAt.of_le le_top).comp (t,r) sP,
      (chart.compact.contDiffAt.of_le le_top).comp (t,r) sP,
      (chart.inverse.contDiffAt.of_le le_top).comp (t,r) sP⟩
  have J : RespectsMaterialCoordinatePlane (A t) d e r := by
    have K := original_forward_axial_map_preserves_native_plane d e ξ r
      original_material_spacetime_frame_dual (fun k=>(Sξ k).differentiableAt (by simp)) (-t)
    have E₁ : materialAxialAdvance d ξ (-t)=A t := by
      funext x
      change materialAxialRetreat d ξ (-(-t)) x=materialAxialRetreat d ξ t x
      rw [neg_neg]
    rwa [E₁] at K
  have Ad : DifferentiableAt ℝ (A t) r :=
    differentiableAt_id.sub ((SV.differentiableAt (by simp)).const_smul t)
  exact (original_moving_donor_curve_is_full_Hamilton_filled L coord ψ Ψ χ B h c m q t
    (hψ z) (plane z) Ad J
    (fun k=>(chart'.lab k).differentiableAt.comp (A t r) (sX.differentiableAt (by simp)))
    (chart'.compact.differentiableAt.comp (A t r) (sX.differentiableAt (by simp))) hP).symm

theorem original_moving_valid_Hamilton_filled_derivative
    (L : Site MovingInput) (coord : L.d=d) (O : Set MovingInput) (a : L.Valid O)
    (ψ Ψ : MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (B h : MovingInput→MaterialSmallMatrix) (c m : MovingInput→ℝ) (q : MovingInput)
    (hψ : χ q≠0→DifferentiableAt ℝ ψ q)
    (hΨ : χ q≠0→DifferentiableAt ℝ Ψ (ψ q))
    (plane : χ q≠0→RespectsMaterialCoordinatePlane ψ d e q)
    (inverse : χ q≠0→Ψ ∘ ψ =ᶠ[𝓝 q] id)
    (hh : ∀ x∈O,MaterialSmoothRows (actualMaterialTensorPullback Ψ d e h) x)
    (hm : ∀ x∈O,ContDiffAt ℝ ∞ m x)
    (hq : χ q≠0→q∈O) (hs : χ q≠0→ψ q∈O)
    (sym : χ q≠0→∀ i j,actualMaterialTensorPullback Ψ d e h (ψ q) i j =
      actualMaterialTensorPullback Ψ d e h (ψ q) j i) :
    let u := actualMaterialTensorPullback Ψ d e h
    let F := fun t=>fullHamiltonFilledLine L.p L.X ψ (L.correction u m) (L.shift u m) χ B h c m t q
    (∀ i j,HasDerivAt (fun t=>(F t).1 i j) (h q i j) 0) ∧
      HasDerivAt (fun t=>(F t).2) (m q) 0 := by
  intro u F
  have P := original_moving_valid_donor_Hamilton_path_germ L coord O a ψ Ψ χ B h c m q
    hψ plane hh hm hs
  have C := original_moving_valid_filled_response L O a ψ Ψ e χ B h c m q
    (by simpa only [coord] using original_material_spacetime_frame_dual)
    hψ hΨ (by simpa only [coord] using plane) inverse (by simpa only [coord] using hh)
    hm hq hs (by simpa only [coord] using sym)
  exact ⟨fun i j=>(C.1 i j).congr_of_eventuallyEq
    (P.mono fun _ H=>congrArg (fun z : MaterialSmallMatrix×ℝ=>z.1 i j) H),
    C.2.congr_of_eventuallyEq (P.mono fun _ H=>congrArg Prod.snd H)⟩

#print axioms original_moving_valid_donor_Hamilton_path_germ
#print axioms original_moving_valid_Hamilton_filled_derivative
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
