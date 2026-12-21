import Gravity.MaterialCKFirstOrder
import Gravity.MaterialCKSpatialLowerOnly

/-! Bind the actual early z and x ordinary coordinate solves to the
checked first-order CK conversion. Only y, respectively (z,y), are
transverse derivative directions. Unknown pure second s-derivatives
cannot appear through the reference completion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
open Set
open scoped Matrix
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialCKFirstOrder

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def originalZStageFirstRhs (p : ChartParameters)
    (r : (ℝ×P)→LowerCKJet) (g : (ℝ×P)→SpatialStageForcing)
    (N : (ℝ×P)→Tangent) (c : (ℝ×P)→Fin 8→ℝ) : CKLowerRhs P MovingInput Unit :=
  fun q X V D DD DV=>
    originalZOrdinaryLowerOnly p (r q) ⟨X,V,D (),DD () (),DV (),DV ()⟩ (g q) (N q) (c q)

def originalXStageFirstRhs (p : ChartParameters)
    (r : (ℝ×P)→LowerCKJet) (g : (ℝ×P)→SpatialStageForcing)
    (N : (ℝ×P)→Tangent) (c : (ℝ×P)→Fin 5→ℝ) : CKLowerRhs P MovingInput (Fin 2) :=
  fun q X V D DD DV=>
    originalXOrdinaryLowerOnly p (r q)
      ⟨X,D 0,V,D 1,DD 0 0,DD 0 1,DD 1 0,DD 1 1,DV 0,DV 0,DV 1,DV 1⟩
      (g q) (N q) (c q)

def earlyZActualLower (y : P) (X : (ℝ×P)→MovingInput) (q : ℝ×P) : ZCauchyKnown :=
  let vy := readPartial X (transverseAxis y)
  let vz := readPartial X evolutionAxis
  ⟨X q,vz q,vy q,readPartial vy (transverseAxis y) q,
    readPartial vz (transverseAxis y) q,readPartial vz (transverseAxis y) q⟩

def earlyXActualLower (z y : P) (X : (ℝ×P)→MovingInput) (q : ℝ×P) : XCauchyKnown :=
  let vz := readPartial X (transverseAxis z)
  let vx := readPartial X evolutionAxis
  let vy := readPartial X (transverseAxis y)
  ⟨X q,vz q,vx q,vy q,readPartial vz (transverseAxis z) q,readPartial vy (transverseAxis z) q,
    readPartial vz (transverseAxis y) q,readPartial vy (transverseAxis y) q,
    readPartial vx (transverseAxis z) q,readPartial vx (transverseAxis z) q,
    readPartial vx (transverseAxis y) q,readPartial vx (transverseAxis y) q⟩

theorem original_actual_Z_coordinate_first_order
    (p : ChartParameters) (y : P) (r : (ℝ×P)→LowerCKJet) (g : (ℝ×P)→SpatialStageForcing)
    (N : (ℝ×P)→Tangent) (c : (ℝ×P)→Fin 8→ℝ)
    {X : (ℝ×P)→MovingInput} {q : ℝ×P} (hX : AnalyticAt ℝ X q)
    (h : readPartial (readPartial X evolutionAxis) evolutionAxis q=
      originalZOrdinaryLowerOnly p (r q) (earlyZActualLower y X q) (g q) (N q) (c q)) :
    CKFirstOrderAt (fun _ : Unit=>y) (originalZStageFirstRhs p r g N c)
      X (readPartial X evolutionAxis) (fun _ : Unit=>readPartial X (transverseAxis y)) q :=
  original_ck_second_to_first (fun _ : Unit=>y) (originalZStageFirstRhs p r g N c) hX h

theorem original_actual_X_coordinate_first_order
    (p : ChartParameters) (z y : P) (r : (ℝ×P)→LowerCKJet) (g : (ℝ×P)→SpatialStageForcing)
    (N : (ℝ×P)→Tangent) (c : (ℝ×P)→Fin 5→ℝ)
    {X : (ℝ×P)→MovingInput} {q : ℝ×P} (hX : AnalyticAt ℝ X q)
    (h : readPartial (readPartial X evolutionAxis) evolutionAxis q=
      originalXOrdinaryLowerOnly p (r q) (earlyXActualLower z y X q) (g q) (N q) (c q)) :
    CKFirstOrderAt ![z,y] (originalXStageFirstRhs p r g N c)
      X (readPartial X evolutionAxis) (fun i=>readPartial X (transverseAxis (![z,y] i))) q :=
  original_ck_second_to_first ![z,y] (originalXStageFirstRhs p r g N c) hX h

theorem original_actual_Z_first_order_coordinate_recovery
    (p : ChartParameters) (y : P) (r : (ℝ×P)→LowerCKJet) (g : (ℝ×P)→SpatialStageForcing)
    (N : (ℝ×P)→Tangent) (c : (ℝ×P)→Fin 8→ℝ)
    {X V : (ℝ×P)→MovingInput} {W : Unit→(ℝ×P)→MovingInput}
    {a b s₀ : ℝ} {O : Set P} (hO : IsOpen O) (h₀ : s₀∈Ioo a b)
    (hX : ∀ s∈Ioo a b, ∀ v∈O, AnalyticAt ℝ X (s,v))
    (hW : ∀ s∈Ioo a b, ∀ v∈O, ∀ i, DifferentiableAt ℝ (W i) (s,v))
    (hFirst : ∀ s∈Ioo a b, ∀ v∈O,
      CKFirstOrderAt (fun _ : Unit=>y) (originalZStageFirstRhs p r g N c) X V W (s,v))
    (hW₀ : ∀ v∈O, ∀ i, W i (s₀,v)=readPartial X (transverseAxis y) (s₀,v)) :
    ∀ s∈Ioo a b, ∀ v∈O,
      (∀ i, W i (s,v)=readPartial X (transverseAxis y) (s,v)) ∧
      readPartial (readPartial X evolutionAxis) evolutionAxis (s,v)=
        originalZOrdinaryLowerOnly p (r (s,v)) (earlyZActualLower y X (s,v)) (g (s,v)) (N (s,v)) (c (s,v)) :=
  original_ck_first_to_second (fun _ : Unit=>y) (originalZStageFirstRhs p r g N c) hO h₀ hX hW hFirst hW₀

theorem original_actual_X_first_order_coordinate_recovery
    (p : ChartParameters) (z y : P) (r : (ℝ×P)→LowerCKJet) (g : (ℝ×P)→SpatialStageForcing)
    (N : (ℝ×P)→Tangent) (c : (ℝ×P)→Fin 5→ℝ)
    {X V : (ℝ×P)→MovingInput} {W : Fin 2→(ℝ×P)→MovingInput}
    {a b s₀ : ℝ} {O : Set P} (hO : IsOpen O) (h₀ : s₀∈Ioo a b)
    (hX : ∀ s∈Ioo a b, ∀ v∈O, AnalyticAt ℝ X (s,v))
    (hW : ∀ s∈Ioo a b, ∀ v∈O, ∀ i, DifferentiableAt ℝ (W i) (s,v))
    (hFirst : ∀ s∈Ioo a b, ∀ v∈O, CKFirstOrderAt ![z,y] (originalXStageFirstRhs p r g N c) X V W (s,v))
    (hW₀ : ∀ v∈O, ∀ i, W i (s₀,v)=readPartial X (transverseAxis (![z,y] i)) (s₀,v)) :
    ∀ s∈Ioo a b, ∀ v∈O,
      (∀ i, W i (s,v)=readPartial X (transverseAxis (![z,y] i)) (s,v)) ∧
      readPartial (readPartial X evolutionAxis) evolutionAxis (s,v)=
        originalXOrdinaryLowerOnly p (r (s,v)) (earlyXActualLower z y X (s,v)) (g (s,v)) (N (s,v)) (c (s,v)) :=
  original_ck_first_to_second ![z,y] (originalXStageFirstRhs p r g N c) hO h₀ hX hW hFirst hW₀

#print axioms original_actual_Z_coordinate_first_order
#print axioms original_actual_X_coordinate_first_order
#print axioms original_actual_Z_first_order_coordinate_recovery
#print axioms original_actual_X_first_order_coordinate_recovery
end SAQG.Sections.Gravity.MaterialGramConnection
