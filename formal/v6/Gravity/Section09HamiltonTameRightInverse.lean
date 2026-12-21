import Gravity.Section09HamiltonTameCalculus
import Gravity.Section09HamiltonFullMovingRightInverse
import Gravity.Section09ActualCorrectionRegisteredForward

/-! The joint right-inverse family uses the actual fixed-site decoded
metric/mark correction and the moving axial readback, not the
different forward-φ residual parametrization. The only tame rules here
are explicit standard differential-operator, composition, finite
routing and closure dependencies. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.MaterialGramConnection.MaterialLinearExpression
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual

/-- Action's actual fixed-site coefficient operators, with their exact
input Φ^*h. The W formula remains in full native MovingInput and the
coordinate slot still has to be composed with ψ. -/
theorem original_Hamilton_right_actual_Action_slot_operators
    (p : ChartParameters) (X Φ : MovingInput→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (h : MovingInput→MaterialSmallMatrix)
    (m η ζ : MovingInput→ℝ) (ell : MovingInput→L[ℝ]ℝ)
    (O : Set MovingInput) (openO : IsOpen O)
    (g : ∀ q∈O,(actualMaterialGramArray p.κ (movingLaboratory p∘X)
      (movingU p∘X) (movingInv p∘X) d q).det≠0)
    (v : ∀ q∈O,DifferentiableAt ℝ (actualMovingRegisteredOffsetCoordinates p X d N
      (actualMaterialTensorPullback Φ d e h)) q)
    (q : MovingInput) (hq : q∈O) (i : Fin 4) :
    let h₀ := actualMaterialTensorPullback Φ d e h
    let Y₀ := actualMovingRegisteredOffset p X d N h₀
    eval (actualMovingCorrectionSlots h₀ m)
      (actualMovingRegisteredCorrectionXExpression p X d N η ell) q=
      ell (η q • fullHamiltonMaterialCorrection p X Y₀ m q) ∧
    eval (actualMovingCorrectionSlots h₀ m)
      (actualMovingRegisteredCorrectionAxialExpression p X d N ζ i) q=
      ζ q * fullHamiltonAxialVelocity p X Y₀ m q i := by
  intro h₀ Y₀
  have E := original_actual_moving_registered_correction_x_expression_exact
    p X d N h₀ m η ell openO g v hq
  have A := original_actual_moving_registered_correction_axial_expression_exact
    p X d N h₀ m ζ openO g v i hq
  have Y : (fun x=>offsetDirection (actualMovingRegisteredOffsetCoordinates p X d N h₀ x))=Y₀ :=
    rfl
  let w := fullHamiltonMarkForcing p X Y₀ m
  rw [Y] at E A
  change eval (actualMovingCorrectionSlots h₀ m)
    (actualMovingRegisteredCorrectionXExpression p X d N η ell) q=
      ell (η q • (Y₀ q+actualMovingMarkAxialDisplacement p X d w q)) at E
  rw [original_moving_native_axial_is_tangent] at E
  refine ⟨E,?_⟩
  change eval (actualMovingCorrectionSlots h₀ m)
    (actualMovingRegisteredCorrectionAxialExpression p X d N ζ i) q=
      ζ q*(actualMovingMarkAxialFactor p X d q i*w q)
  exact A.trans (mul_assoc _ _ _)

section LocalOperators
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
variable {A B C : Type*}
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup B] [Module ℝ B] [UniformSpace B]
  [AddCommGroup C] [Module ℝ C] [UniformSpace C]

/-- Compact coefficient range is local around every (state, request)
point: jointly tame does not mean a compact set of all possible h,m. -/
structure RightFiniteJetCoefficient (S : RealTorusCinf I A) (T : RealTorusCinf J B)
    (r : ℕ) (U : Set A) (f : A→B) where
  coeff : TorusCover×CorrectionJet (I→ℝ) r→J→ℝ
  domain : Set (TorusCover×CorrectionJet (I→ℝ) r)
  openDomain : IsOpen domain
  smoothCoeff : ContDiffOn ℝ ∞ coeff domain
  deckDomain : ∀ k x a,(x+torusLattice k,a)∈domain ↔ (x,a)∈domain
  deckCoeff : ∀ k x a,(x,a)∈domain→coeff (x+torusLattice k,a)=coeff (x,a)
  actualDomain : ∀ a∈U,∀ x,(x,actualCorrectionDirectionalJet coverAxis r (S.read a) x)∈domain
  localRange : ∀ a∈U,∃ (V : Set A) (K : Set (TorusCover×CorrectionJet (I→ℝ) r)),
    IsOpen V ∧ a∈V ∧ V⊆U ∧ IsCompact K ∧ K⊆domain ∧
    ∀ b∈V,∀ x∈unitCell,(x,actualCorrectionDirectionalJet coverAxis r (S.read b) x)∈K
  formula : ∀ a∈U,∀ x,T.read (f a) x=
    coeff (x,actualCorrectionDirectionalJet coverAxis r (S.read a) x)

/-- Hamilton II.2, nonlinear differential operators on a compact base,
specialized to Action's actual finite directional jets. -/
def StandardRightFiniteJetTame (S : RealTorusCinf I A) (T : RealTorusCinf J B) : Prop :=
  ∀ (r : ℕ) (U : Set A) (f : A→B),IsOpen U→RightFiniteJetCoefficient S T r U f→
    SmoothTameOn S.grade T.grade U f

/-- The order-zero linear routing rule on the real section topology.
The request amplitude is not bounded or truncated. -/
def StandardLinearTorusRoute (S : RealTorusCinf I A) (T : RealTorusCinf J B) : Prop :=
  ∀ (U : Set A) (f : A→B) (L : (I→ℝ)→ₗ[ℝ](J→ℝ)),IsOpen U→
    (∀ a∈U,∀ x,T.read (f a) x=L (S.read a x))→
    SmoothTameOn S.grade T.grade U f

def StandardLinearTorusPairRoute (S : RealTorusCinf I A) (T : RealTorusCinf J B)
    (V : RealTorusCinf K C) : Prop :=
  ∀ (U : Set (A×B)) (f : A×B→C) (L : ((I→ℝ)×(J→ℝ))→ₗ[ℝ](K→ℝ)),IsOpen U→
    (∀ z∈U,∀ x,V.read (f z) x=L (S.read z.1 x,T.read z.2 x))→
    SmoothTameOn (productGrade S.grade T.grade) V.grade U f
end LocalOperators

/-- Full native correction record before restoring the coordinate
variation at the moved site. -/
inductive HamiltonRightSlot
  | material : HamiltonCoord→HamiltonRightSlot
  | coordinate : Fin 4→HamiltonRightSlot
  | extMetric : HamiltonMetricRows→HamiltonRightSlot
  | extMark : HamiltonRightSlot
  deriving DecidableEq, Fintype

def fixedRightAxialRead : (HamiltonRightSlot→ℝ)→ₗ[ℝ](Fin 4→ℝ) where
  toFun a i := a (.coordinate i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def fixedRightRouting (a : (HamiltonRightSlot→ℝ)×(Fin 4→ℝ)) :
    HamiltonRightSlot→ℝ
  | .coordinate i => -a.2 i
  | .material i => a.1 (.material i)
  | .extMetric ij => a.1 (.extMetric ij)
  | .extMark => a.1 .extMark

def rightRouting {K : Type*} (row : K→HamiltonRightSlot) :
    ((HamiltonRightSlot→ℝ)×(Fin 4→ℝ))→ₗ[ℝ](K→ℝ) where
  toFun a j := fixedRightRouting a (row j)
  map_add' a b := by
    funext j
    cases hr : row j <;> simp [fixedRightRouting,hr,add_comm]
  map_smul' r a := by
    funext j
    cases hr : row j <;> simp [fixedRightRouting,hr]


section PullbackPreparation
variable {I A B P : Type*} [Fintype I]
variable [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup B] [Module ℝ B] [UniformSpace B]
  [AddCommGroup P] [Module ℝ P] [TopologicalSpace P]

/-- The inverse-coordinate and moved-request pieces of preparing
Φ* h. The remaining Jacobian contraction is a finite first-jet
operator. This checks composition on the actual maps, not a generic
assumed tame pullback family. -/
theorem original_Hamilton_cited_inverse_sampling_tame
    (Ax : RealTorusCinf (Fin 4) A) (H : RealTorusCinf I B) (p : ℕ→P→ℝ)
    (U : Set P) (openU : IsOpen U) (u : P→A) (f : P→B)
    (uTame : SmoothTameOn p Ax.grade U u) (fTame : SmoothTameOn p H.grade U f)
    (V : Set A) (openV : IsOpen V) (Hu : MapsTo u U V)
    (inv : A→A) (invert : StandardDeckInversion Ax)
    (I : ∀ a∈V,Function.LeftInverse (actualDeckAdvance Ax (inv a)) (actualDeckAdvance Ax a) ∧
      Function.RightInverse (actualDeckAdvance Ax (inv a)) (actualDeckAdvance Ax a))
    (W : Set (B×A)) (openW : IsOpen W) (move : B×A→B)
    (Hw : MapsTo (fun x=>(f x,inv (u x))) U W)
    (moveExact : ∀ z∈W,∀ x,H.read (move z) x=H.read z.1 (actualDeckAdvance Ax z.2 x))
    (chain₀ : StandardTameChain p Ax.grade Ax.grade)
    (pair : StandardTamePair p H.grade Ax.grade)
    (chain₁ : StandardTameChain p (productGrade H.grade Ax.grade) H.grade)
    (compose : StandardDeckComposition H Ax) :
    SmoothTameOn p Ax.grade U (inv ∘ u) ∧
      SmoothTameOn p H.grade U (move ∘ (fun x=>(f x,inv (u x)))) := by
  have invT := chain₀ U V u inv openU openV Hu uTame (invert V inv openV I)
  exact ⟨invT,chain₁ U W _ move openU openW Hw
    (pair U f (inv ∘ u) openU fTame invT) (compose W move openW moveExact)⟩
end PullbackPreparation

section ActualFamily
variable {I K X Y Z F A : Type*} [Fintype I] [Fintype K]
variable [AddCommGroup X] [Module ℝ X] [UniformSpace X]
variable [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y]
variable [AddCommGroup Z] [Module ℝ Z] [UniformSpace Z]
variable [AddCommGroup F] [Module ℝ F] [UniformSpace F]
variable [AddCommGroup A] [Module ℝ A] [UniformSpace A]

/-- Preparation supplies the physical inverse-coordinate pullback of
h and current native jet fields. The fixed-site operator itself is
proved tame by the classical finite-jet rule, not a tame R premise. -/
theorem original_Hamilton_actual_R_family_tame_from_cited_calculus
    (Src : RealTorusCinf K X) (Req : TameFrechetGrade Y) (Pre : RealTorusCinf I Z)
    (Fixed : RealTorusCinf HamiltonRightSlot F) (Ax : RealTorusCinf (Fin 4) A)
    (p : ChartParameters) (row : K→HamiltonRightSlot)
    (base : Set X) (openBase : IsOpen base)
    (prepare : X×Y→Z)
    (prepareTame : SmoothTameOn (productGrade Src.grade (fun k=>Req.seminorms k))
      Pre.grade (base ×ˢ (univ : Set Y)) prepare)
    (Upre : Set Z) (openPre : IsOpen Upre) (prepareInside : MapsTo prepare (base ×ˢ univ) Upre)
    (r : ℕ) (fixedLaw : Z→F) (fixedCoeff : RightFiniteJetCoefficient Pre Fixed r Upre fixedLaw)
    (jetRule : StandardRightFiniteJetTame Pre Fixed)
    (Ufixed : Set F) (openFixed : IsOpen Ufixed) (fixedInside : MapsTo (fixedLaw ∘ prepare)
      (base ×ˢ univ) Ufixed)
    (axExtract : F→A) (linearAx : StandardLinearTorusRoute Fixed Ax)
    (extractExact : ∀ a∈Ufixed,∀ x,Ax.read (axExtract a) x=fixedRightAxialRead (Fixed.read a x))
    (psiLift : X×Y→A)
    (psiTame : SmoothTameOn (productGrade Src.grade (fun k=>Req.seminorms k))
      Ax.grade (base ×ˢ univ) psiLift)
    (Umove : Set (A×A)) (openMove : IsOpen Umove)
    (move : A×A→A) (deckCompose : StandardDeckComposition Ax Ax)
    (moveExact : ∀ z∈Umove,∀ x,Ax.read (move z) x=Ax.read z.1 (actualDeckAdvance Ax z.2 x))
    (moveInside : MapsTo (fun z=>(axExtract (fixedLaw (prepare z)),psiLift z))
      (base ×ˢ univ) Umove)
    (Uout : Set (F×A)) (openOut : IsOpen Uout) (post : F×A→X)
    (postInside : MapsTo (fun z=>(fixedLaw (prepare z),move (axExtract (fixedLaw (prepare z)),psiLift z)))
      (base ×ˢ univ) Uout)
    (linearPost : StandardLinearTorusPairRoute Fixed Ax Src)
    (postExact : ∀ z∈Uout,∀ x,Src.read (post z) x=rightRouting row (Fixed.read z.1 x,Ax.read z.2 x))
    (chainFixed : StandardTameChain (productGrade Src.grade (fun k=>Req.seminorms k)) Pre.grade Fixed.grade)
    (chainAx : StandardTameChain (productGrade Src.grade (fun k=>Req.seminorms k)) Fixed.grade Ax.grade)
    (pairAx : StandardTamePair (productGrade Src.grade (fun k=>Req.seminorms k)) Ax.grade Ax.grade)
    (chainMove : StandardTameChain (productGrade Src.grade (fun k=>Req.seminorms k))
      (productGrade Ax.grade Ax.grade) Ax.grade)
    (pairOut : StandardTamePair (productGrade Src.grade (fun k=>Req.seminorms k)) Fixed.grade Ax.grade)
    (chainOut : StandardTameChain (productGrade Src.grade (fun k=>Req.seminorms k))
      (productGrade Fixed.grade Ax.grade) Src.grade)
    (R : X→Y→L[ℝ]X)
    (Xphys ψphys Φphys : X→MovingInput→MovingInput)
    (N : X→MovingInput→Fin 9→Tangent)
    (h : Y→MovingInput→MaterialSmallMatrix) (m : Y→MovingInput→ℝ)
    (η ζ : MovingInput→ℝ) (site : TorusCover→MovingInput)
    (readMaterial : TorusCover→MovingInput→HamiltonCoord→ℝ)
    (psiExact : ∀ z∈base ×ˢ (univ : Set Y),∀ x,site (actualDeckAdvance Ax (psiLift z) x)=ψphys z.1 (site x))
    (fixedExact : ∀ z∈base ×ˢ (univ : Set Y),∀ x,
      let h₀ := actualMaterialTensorPullback (Φphys z.1) d e (h z.2)
      let Y₀ := actualMovingRegisteredOffset p (Xphys z.1) d (N z.1) h₀
      let W := fullHamiltonMaterialCorrection p (Xphys z.1) Y₀ (m z.2)
      let ξ := fullHamiltonAxialVelocity p (Xphys z.1) Y₀ (m z.2)
      ∀ slot,Fixed.read (fixedLaw (prepare z)) x slot=match slot with
        | .material i => readMaterial x (η (site x) • W (site x)) i
        | .coordinate i => ζ (site x) * ξ (site x) i
        | .extMetric ij => h z.2 (site x) ij.1 ij.2
        | .extMark => m z.2 (site x))
    (Rread : ∀ z∈base ×ˢ (univ : Set Y),∀ x,
      let h₀ := actualMaterialTensorPullback (Φphys z.1) d e (h z.2)
      let Y₀ := actualMovingRegisteredOffset p (Xphys z.1) d (N z.1) h₀
      let W := fullHamiltonMaterialCorrection p (Xphys z.1) Y₀ (m z.2)
      let ξ := fullHamiltonAxialVelocity p (Xphys z.1) Y₀ (m z.2)
      ∀ j,Src.read (R z.1 z.2) x j=match row j with
        | .material i => readMaterial x (η (site x) • W (site x)) i
        | .coordinate i => -(ζ (ψphys z.1 (site x)) * ξ (ψphys z.1 (site x)) i)
        | .extMetric ij => h z.2 (site x) ij.1 ij.2
        | .extMark => m z.2 (site x)) :
    SmoothTameOn (productGrade Src.grade (fun k=>Req.seminorms k)) Src.grade (base ×ˢ univ)
      (fun z : X×Y=>R z.1 z.2) := by
  let U : Set (X×Y) := base ×ˢ univ
  have oU : IsOpen U := openBase.prod isOpen_univ
  let p₀ := productGrade Src.grade (fun k=>Req.seminorms k)
  let fixed := fixedLaw ∘ prepare
  let ξ := axExtract ∘ fixed
  let moved := move ∘ (fun z=>(ξ z,psiLift z))
  let joined := fun z=>(fixed z,moved z)
  have fT := chainFixed U Upre prepare fixedLaw oU openPre prepareInside prepareTame
    (jetRule r Upre fixedLaw openPre fixedCoeff)
  have ξT := chainAx U Ufixed fixed axExtract oU openFixed fixedInside fT
    (linearAx Ufixed axExtract fixedRightAxialRead openFixed extractExact)
  have moveT := chainMove U Umove (fun z=>(ξ z,psiLift z)) move oU openMove moveInside
    (pairAx U ξ psiLift oU ξT psiTame) (deckCompose Umove move openMove moveExact)
  have allT := chainOut U Uout joined post oU openOut postInside
    (pairOut U fixed moved oU fT moveT) (linearPost Uout post (rightRouting row) openOut postExact)
  change SmoothTameOn p₀ Src.grade U (fun z : X×Y=>R z.1 z.2)
  apply smoothTameOn_congrOn _ _ _ _ allT
  intro z hz
  apply Src.separate
  funext x j
  have H := congrFun (postExact (joined z) (postInside hz) x) j
  change Src.read (post (joined z)) x j=Src.read (R z.1 z.2) x j
  rw [H,Rread z hz x j]
  change fixedRightRouting (Fixed.read (fixed z) x,Ax.read (moved z) x) (row j)=_
  cases hr : row j with
  | material i => exact fixedExact z hz x (.material i)
  | extMetric ij => exact fixedExact z hz x (.extMetric ij)
  | extMark => exact fixedExact z hz x .extMark
  | coordinate i =>
    change -Ax.read (move (ξ z,psiLift z)) x i=_
    let q := actualDeckAdvance Ax (psiLift z) x
    have M := congrFun (moveExact (ξ z,psiLift z) (moveInside hz) x) i
    have A := congrFun (extractExact (fixed z) (fixedInside hz) q) i
    change Ax.read (ξ z) q i=Fixed.read (fixed z) q (.coordinate i) at A
    have E := fixedExact z hz (actualDeckAdvance Ax (psiLift z) x) (.coordinate i)
    simp only [psiExact z hz x] at E
    exact congrArg Neg.neg ((M.trans A).trans E)
end ActualFamily

#print axioms original_Hamilton_right_actual_Action_slot_operators
#print axioms original_Hamilton_cited_inverse_sampling_tame
#print axioms original_Hamilton_actual_R_family_tame_from_cited_calculus
end SAQG.Sections.Gravity.Hamilton09

