import Gravity.ReggeIntrinsicLengthJet
import Gravity.ReggeStrictAngleTube

/-! Actual length-space domain of the physical signed Schur/log circuit.
The data are real normalized squared edge lengths, not pre-specified
angle functions. Strict tangent Gram and non-null oriented normal Gram
conditions define a genuine open set for each already registered star. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 800000

abbrev EdgeData := Vtx → Vtx → ℝ

def PhysicalNormalPlane.edgeTangentDet (P : PhysicalNormalPlane) (S : AffineCell)
    (l : EdgeData) : ℝ :=
  let x := P.triangle.tangent (refAxis 0)
  let y := P.triangle.tangent (refAxis 1)
  let g := metricFromSquaredEdges S l
  g x x * g y y - (g x y)^2

def PhysicalNormalPlane.edgeGramPacket (P : PhysicalNormalPlane) (S : AffineCell)
    (u v : NVec ℝ) (l : EdgeData) : GramPacket :=
  (P.actualEdgeSchur S l u u, P.actualEdgeSchur S l v v,
    P.actualEdgeSchur S l u v)

theorem metricFromSquaredEdges_contDiff (n : ℕ∞ω) (S : AffineCell) (u v : Coord) :
    ContDiff ℝ n (fun l : EdgeData => metricFromSquaredEdges S l u v) := by
  unfold metricFromSquaredEdges
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  have h (r s : Vtx) : ContDiff ℝ n (fun l : EdgeData => l r s) :=
    (contDiff_apply ℝ (fun _ : Vtx => ℝ) s).comp
      (contDiff_apply ℝ (fun _ : Vtx => Vtx → ℝ) r)
  exact (((((h none (some i)).add (h none (some j))).sub (h (some i) (some j))).div_const
    2).mul contDiff_const).mul contDiff_const

theorem PhysicalNormalPlane.edgeTangentDet_contDiff (P : PhysicalNormalPlane) (S : AffineCell)
    (n : ℕ∞ω) : ContDiff ℝ n (P.edgeTangentDet S) := by
  unfold PhysicalNormalPlane.edgeTangentDet
  dsimp only
  exact ((metricFromSquaredEdges_contDiff n S _ _).mul (metricFromSquaredEdges_contDiff n S _ _)).sub
    ((metricFromSquaredEdges_contDiff n S _ _).pow 2)

theorem PhysicalNormalPlane.actualEdgeSchur_contDiffAt (P : PhysicalNormalPlane)
    (S : AffineCell) (u v : NVec ℝ) (l : EdgeData) (n : ℕ∞ω) (hl : P.edgeTangentDet S l≠0) :
    ContDiffAt ℝ n (fun z : EdgeData => P.actualEdgeSchur S z u v) l := by
  let h := fun x y => (metricFromSquaredEdges_contDiff n S x y).contDiffAt (x:=l)
  unfold PhysicalNormalPlane.actualEdgeSchur scalarSchur
  dsimp only
  exact (h _ _).sub (((((h _ _).mul (h _ _)).mul (h _ _)).sub
    ((h _ _).mul (((h _ _).mul (h _ _)).add ((h _ _).mul (h _ _))))).add
    (((h _ _).mul (h _ _)).mul (h _ _)) |>.div (P.edgeTangentDet_contDiff S n).contDiffAt hl)

theorem PhysicalNormalPlane.edgeGramPacket_contDiffAt (P : PhysicalNormalPlane)
    (S : AffineCell) (u v : NVec ℝ) (l : EdgeData) (n : ℕ∞ω) (hl : P.edgeTangentDet S l≠0) :
    ContDiffAt ℝ n (P.edgeGramPacket S u v) l :=
  (P.actualEdgeSchur_contDiffAt S u u l n hl).prodMk
    ((P.actualEdgeSchur_contDiffAt S v v l n hl).prodMk (P.actualEdgeSchur_contDiffAt S u v l n hl))

def PhysicalNormalPlane.strictEdgeWedge (P : PhysicalNormalPlane) (S : AffineCell)
    (u v : NVec ℝ) : Set EdgeData :=
  {l | P.edgeTangentDet S l≠0 ∧ P.edgeGramPacket S u v l∈strictGramPackets}

theorem PhysicalNormalPlane.isOpen_strictEdgeWedge (P : PhysicalNormalPlane) (S : AffineCell)
    (u v : NVec ℝ) : IsOpen (P.strictEdgeWedge S u v) := by
  apply isOpen_iff_mem_nhds.mpr
  intro l hl
  have h₁ : ContinuousAt (P.edgeTangentDet S) l :=
    (P.edgeTangentDet_contDiff S 1).continuous.continuousAt
  have h₂ := (P.edgeGramPacket_contDiffAt S u v l 1 hl.1).continuousAt
  have hn : {l' | P.edgeTangentDet S l'≠0}∈𝓝 l :=
    h₁ (isOpen_ne.mem_nhds hl.1)
  have hm : (P.edgeGramPacket S u v) ⁻¹' strictGramPackets∈𝓝 l :=
    h₂ (isOpen_strictGramPackets.mem_nhds hl.2)
  exact inter_mem hn hm

theorem PhysicalNormalPlane.actualEdgeWedge_smoothAt (P : PhysicalNormalPlane) (S : AffineCell)
    (pos : Bool) (u v : NVec ℝ) (l : EdgeData) (n : ℕ∞ω)
    (hl : l∈P.strictEdgeWedge S u v) :
    ContDiffAt ℝ n (fun z : EdgeData => P.actualEdgeWedge S z pos u v) l :=
  (signedAngleMap_smoothAt pos (P.edgeGramPacket S u v l) n hl.2).comp l
    (P.edgeGramPacket_contDiffAt S u v l n hl.1)

theorem PhysicalNormalPlane.flatEdgeData_strict (P : PhysicalNormalPlane) (S : AffineCell)
    (h : 0<S.h) (u v : NVec ℝ) (hu : 0<eta u u) (hv : 0<eta v v)
    (hn : let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1);
      flatPair x x*flatPair y y-(flatPair x y)^2≠0)
    (horient : SignedGramAngle.orientedArea u v≠0) :
    S.flatSquaredEdge∈P.strictEdgeWedge S u v := by
  refine ⟨?_,?_⟩
  · simpa [PhysicalNormalPlane.edgeTangentDet,metricFromSquaredEdges_flat S h] using hn
  · change 0<SignedGramAngle.gramDiscriminant (P.actualEdgeSchur S _ u u)
        (P.actualEdgeSchur S _ v v) (P.actualEdgeSchur S _ u v) ∧
      0<P.actualEdgeSchur S _ u u ∧ 0<P.actualEdgeSchur S _ v v
    simp only [P.actualEdgeSchur_flat S h]
    exact ⟨by rw [←SignedGramAngle.area_discriminant]; exact sq_pos_of_ne_zero horient,hu,hv⟩

section Circuit
variable {I : Type} [Fintype I] {P : PhysicalNormalPlane}

def normalizedCircuitDomain (X : I→PlaneIncidence P) (next : Equiv.Perm I) (a : ℝ) :
    Set (I→EdgeData) :=
  ⋂ i, (fun z => a^2 • (z i)) ⁻¹'
    P.strictEdgeWedge (X i).after (X i).ray (X (next i)).ray

def actualNormalizedLengthDefect (X : I→PlaneIncidence P)
    (next : Equiv.Perm I) (pos : I→Bool) (a : ℝ) (l : I→EdgeData) : ℝ :=
  ∑ i : I,P.actualEdgeWedge (X i).after (a^2 • l i) (pos i) (X i).ray (X (next i)).ray

def flatNormalizedCircuitData (X : I→PlaneIncidence P) (a : ℝ) : I→EdgeData :=
  fun i => (a^2)⁻¹ • (X i).after.flatSquaredEdge

theorem isOpen_normalizedCircuitDomain (X : I→PlaneIncidence P) (next : Equiv.Perm I) (a : ℝ) :
    IsOpen (normalizedCircuitDomain X next a) := by
  unfold normalizedCircuitDomain
  exact isOpen_iInter_of_finite (fun i =>
    (P.isOpen_strictEdgeWedge (X i).after (X i).ray (X (next i)).ray).preimage
      ((continuous_const_smul (a^2)).comp (continuous_apply i)))

theorem actualNormalizedLengthDefect_contDiffOn (X : I→PlaneIncidence P)
    (next : Equiv.Perm I) (pos : I→Bool) (a : ℝ) (n : ℕ∞ω) :
    ContDiffOn ℝ n (actualNormalizedLengthDefect X next pos a) (normalizedCircuitDomain X next a) := by
  let U := normalizedCircuitDomain X next a
  have hData (i : I) : ContDiff ℝ n (fun l : I→EdgeData => a^2 • l i) := by
    have hConst : ContDiff ℝ n (fun _ : I→EdgeData => (a^2:ℝ)) := contDiff_const
    exact hConst.smul (contDiff_apply ℝ (fun _ : I => EdgeData) i)
  let term (i : I) (l : I→EdgeData) : ℝ :=
    P.actualEdgeWedge (X i).after (a^2 • l i) (pos i) (X i).ray (X (next i)).ray
  have hEach (i : I) : ContDiffOn ℝ n (term i) U := by
    intro l hl
    have h₀ : a^2 • l i ∈ P.strictEdgeWedge (X i).after (X i).ray (X (next i)).ray :=
      mem_iInter.mp (show l∈normalizedCircuitDomain X next a from hl) i
    have hW := P.actualEdgeWedge_smoothAt (X i).after (pos i) (X i).ray (X (next i)).ray
      (a^2 • l i) n h₀
    exact (hW.comp l (hData i).contDiffAt).contDiffWithinAt
  change ContDiffOn ℝ n (fun l => ∑ i : I,term i l) U
  exact ContDiffOn.sum (fun i _ => hEach i)


theorem flatNormalizedCircuitData_denormalize (X : I→PlaneIncidence P) (a : ℝ)
    (ha : a≠0) (i : I) : a^2 • flatNormalizedCircuitData X a i=(X i).after.flatSquaredEdge := by
  simp only [flatNormalizedCircuitData,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ha),one_smul]

theorem actualNormalizedLengthDefect_flatStrict (X : I→PlaneIncidence P) (next : Equiv.Perm I)
    (a : ℝ) (ha : a≠0)
    (hn : let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1);
      flatPair x x*flatPair y y-(flatPair x y)^2≠0)
    (hO : ∀ i,SignedGramAngle.orientedArea (X i).ray (X (next i)).ray≠0) :
    flatNormalizedCircuitData X a∈normalizedCircuitDomain X next a := by
  apply mem_iInter.mpr
  intro i
  change a^2 • flatNormalizedCircuitData X a i∈P.strictEdgeWedge (X i).after (X i).ray (X (next i)).ray
  rw [flatNormalizedCircuitData_denormalize X a ha]
  exact P.flatEdgeData_strict (X i).after (X i).after_size _ _
    (by rw [(X i).ray_unit]; norm_num) (by rw [(X (next i)).ray_unit]; norm_num) hn (hO i)

theorem actualNormalizedLengthDefect_flatZero (X : I→PlaneIncidence P)
    (next : Equiv.Perm I) (pos : I→Bool) (a : ℝ) (ha : a≠0)
    (strict : ∀ i, if pos i then 0<SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
      else SignedGramAngle.orientedArea (X i).ray (X (next i)).ray<0) :
    actualNormalizedLengthDefect X next pos a (flatNormalizedCircuitData X a)=0 := by
  unfold actualNormalizedLengthDefect
  simp only [flatNormalizedCircuitData_denormalize X a ha]
  exact indexed_flat_length_wedges_zero X next pos strict

theorem actualNormalizedLengthDefect_compactTube (X : I→PlaneIncidence P) (next : Equiv.Perm I)
    (pos : I→Bool) (a : ℝ) (K : Set (I→EdgeData))
    (hK : IsCompact K) (hs : K⊆normalizedCircuitDomain X next a) :
    ∃ δ : ℝ, 0<δ ∧ cthickening δ K⊆normalizedCircuitDomain X next a ∧
      ∀ j : ℕ, ∃ B : ℝ, 0≤B ∧ ∀ z∈cthickening δ K,
        ‖iteratedFDeriv ℝ j (actualNormalizedLengthDefect X next pos a) z‖≤B :=
  compact_open_defect_derivatives _ K _ hK (isOpen_normalizedCircuitDomain X next a) hs
    (actualNormalizedLengthDefect_contDiffOn X next pos a ∞)

end Circuit
end
end SAQG.Sections.Gravity.ReggeInterpolation
