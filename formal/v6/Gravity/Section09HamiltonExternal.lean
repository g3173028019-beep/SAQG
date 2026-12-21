import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! §9, lines 2814–2845. Explicit classical dependency at the mathematics
boundary, not an axiom or a Lean reproof of Nash–Moser. The base solution,
active chart, true derivative and right-inverse family belong to SAQG.
The theorem parameter carries only the classical passage from these
hypotheses to local image containment. -/
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.Hamilton09
noncomputable section

universe u v
variable {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Hamilton's usual exponentially graded sequence space, as a
predicate on ordinary sequences. The linear retraction is stated only
on its rapid subspace, not on arbitrary sequences. -/
def SigmaRapid {B : Type*} [NormedAddCommGroup B] (v : ℕ→B) : Prop :=
  ∀ n : ℕ,Summable (fun k : ℕ=>Real.exp ((n:ℝ)*(k:ℝ))*‖v k‖)

def sigmaGrade {B : Type*} [NormedAddCommGroup B] (n : ℕ) (v : ℕ→B) : ℝ :=
  ∑' k : ℕ,Real.exp ((n:ℝ)*(k:ℝ))*‖v k‖

structure TameRetract (p : ℕ→Seminorm ℝ E) where
  B : Type u
  [groupB : NormedAddCommGroup B]
  [spaceB : NormedSpace ℝ B]
  [completeB : CompleteSpace B]
  embed : E→ₗ[ℝ](ℕ→B)
  project : (ℕ→B)→E
  rapid : ∀ e,SigmaRapid (embed e)
  projectAdd : ∀ u v,SigmaRapid u→SigmaRapid v→project (u+v)=project u+project v
  projectSmul : ∀ (a : ℝ) u,SigmaRapid u→project (a • u)=a • project u
  retract : ∀ e,project (embed e)=e
  embedTame : ∃ (b r : ℕ),∀ n≥b,∃ C : ℝ,0<C ∧ ∀ e,sigmaGrade n (embed e)≤C*p (n+r) e
  projectTame : ∃ (b r : ℕ),∀ n≥b,∃ C : ℝ,0<C ∧
    ∀ u,SigmaRapid u→p n (project u)≤C*sigmaGrade (n+r) u

/-- Increasing graded locally convex topology and a linear tame retract.
Hausdorffness, compatible additive uniformity and completeness
are part of the same graded space witness. -/
structure TameFrechetGrade (E : Type u) [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] where
  topologicalAdd : IsTopologicalAddGroup E
  uniformAdd : IsUniformAddGroup E
  continuousSMul : ContinuousSMul ℝ E
  hausdorff : T2Space E
  complete : CompleteSpace E
  seminorms : ℕ→Seminorm ℝ E
  increasing : Monotone seminorms
  topology : WithSeminorms seminorms
  tame : Nonempty (TameRetract seminorms)

section Calculus
variable [TopologicalSpace E] [TopologicalSpace F]

/-- Local tameness uses one derivative loss on an open neighborhood,
uniform in all grade indices above the base grade; constants may
depend on grade. No finite list of derivative bounds suffices. -/
def TameOn {A B : Type*} [TopologicalSpace A]
    (p : ℕ→A→ℝ) (q : ℕ→B→ℝ) (U : Set A) (f : A→B) : Prop :=
  ∀ a∈U,∃ V : Set A,IsOpen V ∧ a∈V ∧ V⊆U ∧
    ∃ (b r : ℕ),∀ n≥b,∃ C : ℝ,0<C ∧ ∀ x∈V,q n (f x)≤C*(1+p (n+r) x)

def productGrade {A B : Type*} (p : ℕ→A→ℝ) (q : ℕ→B→ℝ) :
    ℕ→A×B→ℝ := fun k x=>p k x.1+q k x.2

def directionGrade (p : ℕ→E→ℝ) (j k : ℕ) (z : E×(Fin j→E)) : ℝ :=
  p k z.1 + ∑ i,p k (z.2 i)

/-- Joint Bastiani differentials on the common open set, with each
evaluated differential locally tame in its product grading. The
increment in the recursive equation is in the base point, and every
direction is retained as an independent input. -/
def SmoothTameOn (p : ℕ→E→ℝ) (q : ℕ→F→ℝ) (U : Set E) (f : E→F) : Prop :=
  ∃ J : (j : ℕ)→E→(Fin j→E)→F,
    (∀ x∈U,∀ v,J 0 x v=f x) ∧
    (∀ j,ContinuousOn (fun z : E×(Fin j→E)=>J j z.1 z.2) (U ×ˢ univ)) ∧
    (∀ j x,x∈U→∀ (u : E) (v : Fin j→E),
      Tendsto (fun t : ℝ=>t⁻¹ • (J j (x+t • u) v-J j x v))
        (𝓝[≠] (0:ℝ)) (𝓝 (J (j+1) x (Fin.cons u v)))) ∧
    (∀ j,TameOn (directionGrade p j) q (U ×ˢ univ)
      (fun z : E×(Fin j→E)=>J j z.1 z.2))

def IsActualDifferentialOn (U : Set E) (f : E→F) (D : E→E→L[ℝ]F) : Prop :=
  ∀ x∈U,∀ u,Tendsto (fun t : ℝ=>t⁻¹ • (f (x+t • u)-f x))
    (𝓝[≠] (0:ℝ)) (𝓝 (D x u))

end Calculus

section Classical
variable [UniformSpace E] [UniformSpace F]

/-- The exact local-surjectivity consequence used from Hamilton,
Bull. AMS 7 (1982), Part III, Theorem 1.1.3
(DOI 10.1090/S0273-0979-1982-15004-2).
No bijectivity, uniqueness, or retarded representative is requested.
This is a type of a dependency parameter, not a global axiom. -/
def HamiltonIII113 (p : TameFrechetGrade E) (q : TameFrechetGrade F) : Prop :=
  ∀ (U : Set E) (f : E→F) (D : E→E→L[ℝ] F) (R : E→F→L[ℝ]E),IsOpen U →
    SmoothTameOn (fun n=>p.seminorms n) (fun n=>q.seminorms n) U f →
    IsActualDifferentialOn U f D →
    SmoothTameOn (productGrade (fun n=>p.seminorms n) (fun n=>q.seminorms n))
      (fun n=>p.seminorms n) (U ×ˢ univ) (fun z : E×F=>R z.1 z.2) →
    (∀ x∈U,∀ k,D x (R x k)=k) →
    ∀ x₀∈U,f '' U∈𝓝 (f x₀)

end Classical

/-- The source's exterior fill. It is evaluated on the very same
auxiliary torus as the physical pair, and introduces no divide-by-χ. -/
def filledOutput {A P : Type*} [AddCommGroup P] [Module ℝ P]
    (χ : A→ℝ) (physical exterior : A→P) (x : A) : P :=
  χ x • physical x+(1-χ x) • exterior x

theorem original_filled_output_on_smaller_tube {A P : Type*} [AddCommGroup P] [Module ℝ P]
    (χ : A→ℝ) (physical exterior : A→P) {x : A} (hx : χ x=1) :
    filledOutput χ physical exterior x=physical x := by
  simp [filledOutput,hx]

section Physical
variable [UniformSpace E] [UniformSpace F]
variable {A S P : Type*} [TopologicalSpace S] [AddCommGroup P] [Module ℝ P]

/-- Actual local conclusion once the sibling results verify the four
Hamilton hypotheses for the SAME physical nonlinear map. The extension
is based at the actual output and preserves the prescribed smaller
tube. Neither its existence nor tame hypotheses are created by the
classical dependency, and no nonlinear solution is a premise. -/
theorem original_section09_local_metric_mark_lift_via_hamilton
    (p : TameFrechetGrade E) (q : TameFrechetGrade F) (hamilton : HamiltonIII113 p q)
    (U : Set E) (openU : IsOpen U) (Φ : E→F) (D : E→E→L[ℝ]F) (R : E→F→L[ℝ]E)
    (forwardTame : SmoothTameOn (fun n=>p.seminorms n) (fun n=>q.seminorms n) U Φ)
    (derivative : IsActualDifferentialOn U Φ D)
    (inverseTame : SmoothTameOn (productGrade (fun n=>p.seminorms n) (fun n=>q.seminorms n))
      (fun n=>p.seminorms n) (U ×ˢ univ) (fun z : E×F=>R z.1 z.2))
    (rightInverse : ∀ x∈U,∀ k,D x (R x k)=k)
    (x₀ : E) (inU : x₀∈U) (s₀ : S)
    (extend : S→F) (extContinuous : ContinuousAt extend s₀) (extBase : extend s₀=Φ x₀)
    (read : F→A→P) (target : S→A→P) (physical exterior : E→A→P)
    (smaller : Set A) (χ : A→ℝ) (one : ∀ a∈smaller,χ a=1)
    (realized : ∀ x∈U,∀ a∈smaller,read (Φ x) a=filledOutput χ (physical x) (exterior x) a)
    (targetRead : ∀ s,∀ a∈smaller,read (extend s) a=target s a) :
    ∀ᶠ s in 𝓝 s₀,∃ x∈U,∀ a∈smaller,physical x a=target s a := by
  have H := hamilton U Φ D R openU forwardTame derivative inverseTame rightInverse x₀ inU
  have ext : ∀ᶠ s in 𝓝 s₀,extend s∈Φ '' U :=
    extContinuous.tendsto.eventually (show Φ '' U∈𝓝 (extend s₀) by rwa [extBase])
  filter_upwards [ext] with s hs
  obtain ⟨x,xU,eq⟩ := hs
  refine ⟨x,xU,fun a ha=>?_⟩
  rw [←original_filled_output_on_smaller_tube χ (physical x) (exterior x) (one a ha),
    ←realized x xU a ha,eq,targetRead s a ha]

end Physical
#print axioms original_filled_output_on_smaller_tube
#print axioms original_section09_local_metric_mark_lift_via_hamilton
end
end SAQG.Sections.Gravity.Hamilton09

