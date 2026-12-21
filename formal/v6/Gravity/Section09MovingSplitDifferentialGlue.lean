import Gravity.Section09HamiltonRightInverseReadback
import Gravity.Section09MovingTargetAtlas

/-! The exact linear sum after cutting the target increments. Every
local physical path is compared against the same actual differential,
not against a separate per-patch nonlinear map. The exterior supplies
the complementary coefficient with no cutoff division. -/
noncomputable section
open Set Filter Finset
open scoped Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace SAQG.Sections.Gravity.Hamilton09

variable {I E F J : Type*} [Fintype I] [Fintype J]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

theorem read_actual_differential_at_split
    (T : RealTorusCinf I F) (U : Set E) (P : E→F) (D : E→E→L[ℝ]F)
    (dP : IsActualDifferentialOn U P D)
    (continuousEvaluation : ∀ q i,Continuous (fun f : F=>T.read f q i))
    {x : E} (hx : x∈U) (w : E) (k : F)
    (h : ∀ q i,HasDerivAt (fun t : ℝ=>T.read (P (x+t • w)) q i) (T.read k q i) 0) :
    D x w=k := by
  apply T.separate
  funext q i
  let v : F→ₗ[ℝ]ℝ := (LinearMap.proj i).comp ((LinearMap.proj q).comp T.read)
  let g : ℝ→ℝ := fun t=>T.read (P (x+t • w)) q i
  have A : Tendsto (fun t : ℝ=>t⁻¹ • (g t-g 0)) (𝓝[≠] (0:ℝ)) (𝓝 (v (D x w))) := by
    have C := ((continuousEvaluation q i).continuousAt (x:=D x w)).tendsto.comp (dP x hx w)
    change Tendsto (fun t : ℝ=>v (t⁻¹ • (P (x+t • w)-P x))) _ _ at C
    simpa only [map_smul,map_sub,v,g,LinearMap.comp_apply,LinearMap.proj_apply,zero_smul,add_zero] using C
  have B : Tendsto (fun t : ℝ=>t⁻¹ • (g t-g 0)) (𝓝[≠] (0:ℝ)) (𝓝 (T.read k q i)) := by
    have C := (h q i).tendsto_slope
    have eq : slope g 0=(fun t : ℝ=>t⁻¹ • (g t-g 0)) := by
      funext t
      rw [slope_def_module,sub_zero]
    exact eq ▸ C
  have : NeBot (𝓝[≠] (0:ℝ)) := by infer_instance
  exact tendsto_nhds_unique A B

/-- A single scalar output of a split physical path reads the genuine
forward differential. The native path may be given only as a germ. -/
theorem original_scalar_differential_from_split_native_path
    (T : RealTorusCinf I F) (U : Set E) (P : E→F) (D : E→E→L[ℝ]F)
    (dP : IsActualDifferentialOn U P D)
    {x : E} (hx : x∈U) (w : E) (q : TorusCover) (i : I)
    (continuousEvaluation : Continuous (fun f : F=>T.read f q i))
    (native : ℝ→ℝ) (c : ℝ)
    (read : (fun t : ℝ=>T.read (P (x+t • w)) q i)=ᶠ[𝓝 (0:ℝ)] native)
    (h : HasDerivAt native c 0) : T.read (D x w) q i=c := by
  let v : F→ₗ[ℝ]ℝ := (LinearMap.proj i).comp ((LinearMap.proj q).comp T.read)
  let g : ℝ→ℝ := fun t=>T.read (P (x+t • w)) q i
  have A : Tendsto (fun t : ℝ=>t⁻¹ • (g t-g 0)) (𝓝[≠] (0:ℝ)) (𝓝 (v (D x w))) := by
    have C := (continuousEvaluation.continuousAt (x:=D x w)).tendsto.comp (dP x hx w)
    change Tendsto (fun t : ℝ=>v (t⁻¹ • (P (x+t • w)-P x))) _ _ at C
    simpa only [map_smul,map_sub,v,g,LinearMap.comp_apply,LinearMap.proj_apply,zero_smul,add_zero] using C
  have H : HasDerivAt g c 0 := h.congr_of_eventuallyEq read
  have B : Tendsto (fun t : ℝ=>t⁻¹ • (g t-g 0)) (𝓝[≠] (0:ℝ)) (𝓝 c) := by
    have C := H.tendsto_slope
    have eq : slope g 0=(fun t : ℝ=>t⁻¹ • (g t-g 0)) := by
      funext t
      rw [slope_def_module,sub_zero]
    exact eq ▸ C
  have : NeBot (𝓝[≠] (0:ℝ)) := by infer_instance
  exact tendsto_nhds_unique A B

#print axioms original_scalar_differential_from_split_native_path
theorem original_split_target_plus_exterior_equals_request
    (T : RealTorusCinf I F) (χ : TorusCover→ℝ) (θ : J→TorusCover→ℝ)
    (partition : ∀ q,χ q≠0→(∑ j,θ j q)=1) (k : F) (kPart : J→F) (kExterior : F)
    (share : ∀ j q i,T.read (kPart j) q i=χ q*θ j q*T.read k q i)
    (exterior : ∀ q i,T.read kExterior q i=(1-χ q)*T.read k q i) :
    (∑ j,kPart j)+kExterior=k := by
  apply T.separate
  funext q i
  simp only [map_add,map_sum,Pi.add_apply,Finset.sum_apply,share,exterior]
  have P : (∑ j,χ q*θ j q*T.read k q i)=χ q*(∑ j,θ j q)*T.read k q i := by
    rw [Finset.mul_sum,Finset.sum_mul]
  rw [P]
  by_cases hχ : χ q=0
  · simp [hχ]
  · rw [partition q hχ]
    ring

theorem original_physical_moving_split_paths_glue_differential
    (T : RealTorusCinf I F) (U : Set E) (P : E→F) (D : E→E→L[ℝ]F)
    (dP : IsActualDifferentialOn U P D)
    (continuousEvaluation : ∀ q i,Continuous (fun f : F=>T.read f q i))
    {x : E} (hx : x∈U) (w : J→E) (wExterior : E) (k : F) (kPart : J→F) (kExterior : F)
    (χ : TorusCover→ℝ) (θ : J→TorusCover→ℝ)
    (partition : ∀ q,χ q≠0→(∑ j,θ j q)=1)
    (share : ∀ j q i,T.read (kPart j) q i=χ q*θ j q*T.read k q i)
    (exterior : ∀ q i,T.read kExterior q i=(1-χ q)*T.read k q i)
    (rows : ∀ j q i,HasDerivAt (fun t : ℝ=>T.read (P (x+t • w j)) q i) (T.read (kPart j) q i) 0)
    (extRows : ∀ q i,HasDerivAt (fun t : ℝ=>T.read (P (x+t • wExterior)) q i) (T.read kExterior q i) 0) :
    D x ((∑ j,w j)+wExterior)=k := by
  have parts (j : J) : D x (w j)=kPart j :=
    read_actual_differential_at_split T U P D dP continuousEvaluation hx (w j) (kPart j) (rows j)
  have ext : D x wExterior=kExterior :=
    read_actual_differential_at_split T U P D dP continuousEvaluation hx wExterior kExterior extRows
  rw [map_add,map_sum,ext]
  simp only [parts]
  exact original_split_target_plus_exterior_equals_request T χ θ partition k kPart kExterior share exterior

#print axioms original_split_target_plus_exterior_equals_request
#print axioms original_physical_moving_split_paths_glue_differential
end SAQG.Sections.Gravity.Hamilton09
