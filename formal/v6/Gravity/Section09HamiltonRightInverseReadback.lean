import Gravity.Section09HamiltonTameCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Recover the field identity from the already proved scalar rows.
Evaluation continuity is the standard evaluation theorem for the
same graded C∞ torus space. The physical path readback is explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.Hamilton09

variable {I E F : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable [AddCommGroup F] [Module ℝ F] [UniformSpace F]

/-- On the exact periodic carrier, the known continuous evaluations
separate fields. Thus datum-by-datum derivative readback identifies
the full differential, rather than another arbitrary linear map. -/
theorem original_periodic_Hamilton_right_inverse_from_scalar_rows
    (T : RealTorusCinf I F) (U : Set E) (Φ : E→F) (D : E→E→L[ℝ]F)
    (R : E→F→L[ℝ]E)
    (deriv : IsActualDifferentialOn U Φ D)
    (evaluation : ∀ q i,Continuous (fun a : F=>T.read a q i))
    (rows : ∀ x∈U,∀ k q i,
      HasDerivAt (fun t : ℝ=>T.read (Φ (x+t • R x k)) q i) (T.read k q i) 0) :
    ∀ x∈U,∀ k,D x (R x k)=k := by
  intro x hx k
  apply T.separate
  funext q i
  let e : F→ₗ[ℝ]ℝ := (LinearMap.proj i).comp ((LinearMap.proj q).comp T.read)
  let h : ℝ→ℝ := fun t=>T.read (Φ (x+t • R x k)) q i
  have H : Tendsto (fun t : ℝ=> (t⁻¹ • (h t-h 0))) (𝓝[≠] (0:ℝ))
      (𝓝 (e (D x (R x k)))) := by
    have F := ((evaluation q i).continuousAt (x:=D x (R x k))).tendsto.comp (deriv x hx (R x k))
    change Tendsto (fun t : ℝ=>e (t⁻¹ • (Φ (x+t • R x k)-Φ x))) _ _ at F
    simpa only [map_smul,map_sub,h,e,LinearMap.comp_apply,LinearMap.proj_apply,zero_smul,add_zero] using F
  have G : Tendsto (fun t : ℝ=> t⁻¹ • (h t-h 0)) (𝓝[≠] (0:ℝ)) (𝓝 (T.read k q i)) := by
    have L : Tendsto (slope h 0) (𝓝[≠] (0:ℝ)) (𝓝 (T.read k q i)) :=
      (rows x hx k q i).tendsto_slope
    have Eq : slope h 0 = (fun t : ℝ => t⁻¹ • (h t-h 0)) := by
      funext t
      rw [slope_def_module,sub_zero]
    rwa [←Eq]
  have : NeBot (𝓝[≠] (0:ℝ)) := by infer_instance
  exact tendsto_nhds_unique H G

/-- Exact physical cut-off path readback is enough to use the preceding
field identity; no equality of the actual full differential is a premise. -/
theorem original_periodic_Hamilton_right_inverse_from_original_path
    (T : RealTorusCinf I F) (U : Set E) (Φ : E→F) (D : E→E→L[ℝ]F)
    (R : E→F→L[ℝ]E)
    (deriv : IsActualDifferentialOn U Φ D)
    (evaluation : ∀ q i,Continuous (fun a : F=>T.read a q i))
    (native : E→F→TorusCover→I→ℝ→ℝ)
    (readback : ∀ x∈U,∀ k q i, (fun t : ℝ=>T.read (Φ (x+t • R x k)) q i)
      =ᶠ[𝓝 (0:ℝ)] native x k q i)
    (rows : ∀ x∈U,∀ k q i,HasDerivAt (native x k q i) (T.read k q i) 0) :
    ∀ x∈U,∀ k,D x (R x k)=k :=
  original_periodic_Hamilton_right_inverse_from_scalar_rows T U Φ D R deriv evaluation
    (fun x hx k q i=>(rows x hx k q i).congr_of_eventuallyEq (readback x hx k q i))

#print axioms original_periodic_Hamilton_right_inverse_from_scalar_rows
#print axioms original_periodic_Hamilton_right_inverse_from_original_path
end SAQG.Sections.Gravity.Hamilton09
