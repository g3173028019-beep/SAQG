import Gravity.Section09HamiltonTameCalculus

/-! Recover the actual differential of the same smooth tame forward map.
The ordinary linearity theorem for a jointly continuous Gâteaux
derivative is exposed as a standard Bastiani-calculus dependency. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.Hamilton09

variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

def StandardBastianiLinearDifferential (_P : TameFrechetGrade E) (_Q : TameFrechetGrade F) : Prop :=
  ∀ (U : Set E) (f : E → F) (g : E → E → F), IsOpen U →
    ContinuousOn (fun z : E×E => g z.1 z.2) (U ×ˢ univ) →
    (∀ x ∈ U, ∀ u, Tendsto (fun t : ℝ => t⁻¹ • (f (x+t • u)-f x))
      (𝓝[≠] (0:ℝ)) (𝓝 (g x u))) →
    ∀ x ∈ U, (∀ u v, g x (u+v)=g x u+g x v) ∧ (∀ (t : ℝ) u, g x (t • u)=t • g x u)

theorem actual_differential_of_forward_tame (P : TameFrechetGrade E) (Q : TameFrechetGrade F)
    (classicalLinear : StandardBastianiLinearDifferential P Q)
    {U : Set E} (hU : IsOpen U) (f : E → F)
    (tame : SmoothTameOn (fun n => P.seminorms n) (fun n => Q.seminorms n) U f) :
    ∃ D : E → E →L[ℝ] F, IsActualDifferentialOn U f D ∧
      ContinuousOn (fun z : E×E => D z.1 z.2) (U ×ˢ univ) := by
  classical
  let : IsTopologicalAddGroup E := P.topologicalAdd
  let : ContinuousSMul ℝ E := P.continuousSMul
  obtain ⟨J,J0,JC,JD,_⟩ := tame
  let v : Fin 0 → E := fun i => Fin.elim0 i
  let g : E → E → F := fun x u => J 1 x (Fin.cons u v)
  have C : ContinuousOn (fun z : E×E => g z.1 z.2) (U ×ˢ univ) := by
    let route : E×E → E×(Fin 1→E) := fun z => (z.1,Fin.cons z.2 v)
    have routeC : Continuous route := continuous_fst.prodMk (continuous_pi fun i => by
      have eq : i = 0 := Fin.ext (by omega)
      subst i
      simpa only [Fin.cons_zero] using (continuous_snd : Continuous (Prod.snd : E×E → E)))
    exact (JC 1).comp routeC.continuousOn (fun z hz => ⟨hz.1,mem_univ _⟩)
  have L (x : E) (hx : x∈U) (u : E) :
      Tendsto (fun t : ℝ => t⁻¹ • (f (x+t • u)-f x)) (𝓝[≠] (0:ℝ)) (𝓝 (g x u)) := by
    have j := JD 0 x hx u v
    have ct : ContinuousAt (fun t : ℝ => x+t • u) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have ct0 : Tendsto (fun t : ℝ => x+t • u) (𝓝[≠] (0:ℝ)) (𝓝 x) := by
      have a := ct.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)
      simpa using a
    refine j.congr' ?_
    filter_upwards [ct0 (hU.mem_nhds hx)] with t ht
    rw [J0 (x+t • u) ht, J0 x hx]
  have G := classicalLinear U f g hU C L
  let D (x : E) : E →L[ℝ] F :=
    if hx : x∈U then
      ⟨{ toFun := g x, map_add' := (G x hx).1, map_smul' := (G x hx).2 }, by
        have a := C.comp ((continuous_const.prodMk continuous_id).continuousOn)
          (show MapsTo (fun u : E => (x,u)) univ (U ×ˢ univ) from fun _ _ => ⟨hx,mem_univ _⟩)
        exact continuousOn_univ.mp a⟩
    else 0
  have e (x : E) (hx : x∈U) (u : E) : D x u = g x u := by simp [D,hx]
  refine ⟨D,fun x hx u => ?_,C.congr (fun z hz => e z.1 hz.1 z.2)⟩
  rw [e x hx u]
  exact L x hx u

#print axioms actual_differential_of_forward_tame
end SAQG.Sections.Gravity.Hamilton09
