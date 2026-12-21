import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Tactic.LinearCombination

/-! Two imaginary shifts identify a symmetric graph with its Hilbert
adjoint graph; a bounded symmetric shear preserves this identity. -/
set_option autoImplicit false
namespace SAQG.Foundation.PlanarSelfAdjoint
open Set
open scoped ComplexConjugate

section HilbertGraphs
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def SingleValued (G : Submodule ℂ (H×H)) : Prop :=
  ∀ z ∈ G, z.1 = 0 → z.2 = 0

def SymmetricGraph (G : Submodule ℂ (H×H)) : Prop :=
  ∀ x a y b, (x,a) ∈ G → (y,b) ∈ G → inner ℂ a y = inner ℂ x b

def ShiftOnto (G : Submodule ℂ (H×H)) (c : ℂ) : Prop :=
  ∀ v, ∃ x a, (x,a) ∈ G ∧ a + c • x = v

theorem adjoint_graph_of_two_shifts (G : Submodule ℂ (H×H))
    (hs : SymmetricGraph G) (hPlus : ShiftOnto G Complex.I)
    (hMinus : ShiftOnto G (-Complex.I)) : G.adjoint = G := by
  ext ⟨y,z⟩
  rw [Submodule.mem_adjoint_iff]
  simp only [sub_eq_zero]
  constructor
  · intro hY
    obtain ⟨f,g,hfg,hgz⟩ := hMinus (z-Complex.I • y)
    rw [neg_smul,← sub_eq_add_neg] at hgz
    obtain ⟨x,a,hxa,hxy⟩ := hPlus (y-f)
    have HE : inner ℂ (a+Complex.I • x) y = inner ℂ (a+Complex.I • x) f := by
      rw [inner_add_left,inner_smul_left,inner_add_left,inner_smul_left,
        hY x a hxa,hs x a f g hxa hfg]
      have hh := congrArg (inner ℂ x) hgz
      simp only [inner_sub_right,inner_smul_right] at hh
      rw [show (starRingEnd ℂ) Complex.I = -Complex.I from Complex.conj_I]
      linear_combination -hh
    have hz : inner ℂ (y-f) (y-f) = 0 := by
      rw [inner_sub_right]
      rw [hxy] at HE
      rw [HE,sub_self]
    have hYF := sub_eq_zero.mp (inner_self_eq_zero.mp hz)
    subst y
    have hg := congrArg (fun q : H => q + Complex.I • f) hgz
    simp only [sub_add_cancel] at hg
    rwa [← hg]
  · intro hy x a hx
    exact hs x a y z hx hy

theorem graph_domain_dense_of_adjoint [CompleteSpace H] (G : Submodule ℂ (H×H))
    (hV : SingleValued G) (hA : G.adjoint = G) : Dense (G.toLinearPMap.domain : Set H) := by
  let D := G.toLinearPMap.domain
  have hO : D.orthogonal = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro v hv
    have hq : ⟨(0 : H), v⟩ ∈ G.adjoint := by
      rw [Submodule.mem_adjoint_iff]
      intro a b hab
      have ha : a ∈ D := ⟨(a,b),hab,rfl⟩
      simp [Submodule.inner_right_of_mem_orthogonal ha hv]
    rw [hA] at hq
    exact hV (0,v) hq rfl
  have hh : D.topologicalClosure = ⊤ := by
    rw [← D.orthogonal_orthogonal_eq_closure,hO,Submodule.bot_orthogonal_eq_top]
  change Dense (D : Set H)
  rw [dense_iff_closure_eq]
  exact congrArg (fun p : Submodule ℂ H => (p : Set H)) hh

theorem actual_selfAdjoint_of_graph [CompleteSpace H] (G : Submodule ℂ (H×H))
    (hV : SingleValued G) (hA : G.adjoint = G) : IsSelfAdjoint G.toLinearPMap := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (graph_domain_dense_of_adjoint G hV hA),
    Submodule.toLinearPMap_graph_eq _ hV, hA]

noncomputable def perturbGraph (G : Submodule ℂ (H×H)) (B : H →L[ℂ] H) :
    Submodule ℂ (H×H) :=
  G.comap ((LinearMap.fst ℂ H H).prod (LinearMap.snd ℂ H H - B.toLinearMap.comp (LinearMap.fst ℂ H H)))

theorem perturbGraph_apply {G : Submodule ℂ (H×H)} {B : H →L[ℂ] H} {x y : H} :
    (x,y) ∈ perturbGraph G B ↔ (x,y-B x) ∈ G := Iff.rfl

theorem perturbGraph_single {G : Submodule ℂ (H×H)} (hV : SingleValued G) (B : H →L[ℂ] H) :
    SingleValued (perturbGraph G B) := by
  rintro ⟨x,y⟩ hxy hx
  change x = 0 at hx
  subst x
  have hy := perturbGraph_apply.mp hxy
  simpa using hV (0,y-B 0) hy rfl

theorem perturbGraph_adjoint (G : Submodule ℂ (H×H)) (B : H →L[ℂ] H)
    (hB : ∀ x y, inner ℂ (B x) y = inner ℂ x (B y))
    (hG : G.adjoint = G) : (perturbGraph G B).adjoint = perturbGraph G B := by
  ext ⟨y,z⟩
  have he := Submodule.mem_adjoint_iff G (y,z-B y)
  rw [hG] at he
  rw [perturbGraph_apply,he,Submodule.mem_adjoint_iff]
  simp only [sub_eq_zero]
  constructor
  · intro h x a ha
    have hab : (x,a+B x) ∈ perturbGraph G B := by
      apply perturbGraph_apply.mpr
      simpa using ha
    have he := h x (a+B x) hab
    rw [inner_add_left,hB] at he
    rw [inner_sub_right]
    linear_combination he
  · intro h x a ha
    have he := h x (a-B x) (perturbGraph_apply.mp ha)
    rw [inner_sub_left,inner_sub_right,hB] at he
    linear_combination he

end HilbertGraphs

end SAQG.Foundation.PlanarSelfAdjoint
