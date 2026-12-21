import Gravity.ProperFaceRebase

/-! Full four-triangle Stokes for one embedded spacelike tetrahedron.
A cap can be read as a lower triangle in any rebasing that interchanges
its omitted vertex with a visible one. Proper area is invariant, and the
cofactor supplies a unit *outward* conormal, not a chosen sign. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators ContDiff
noncomputable section

private def insertZeroLinearMap (k : Fin 3) : Ref 2 →ₗ[ℝ] Ref 3 where
  toFun y := k.insertNth (0:ℝ) y
  map_add' x y := by
    funext i
    exact Fin.succAboveCases k (by simp [Pi.add_apply])
      (fun j => by simp [Pi.add_apply]) i
  map_smul' r x := by
    funext i
    exact Fin.succAboveCases k (by simp [Pi.smul_apply])
      (fun j => by simp [Pi.smul_apply]) i

theorem insertZero_refAxis (k : Fin 3) (j : Fin 2) :
    k.insertNth 0 (refAxis j) = refAxis (k.succAbove j) := by
  funext i
  exact Fin.succAboveCases k
    (by simp [refAxis])
    (fun l => by
      by_cases hl : j=l
      · subst l
        simp [refAxis]
      · have he := (Fin.succAbove_right_injective (p:=k)).ne hl
        simp [refAxis,hl,he]) i

def SpacelikeAffineFacet.toProperParam (F : SpacelikeAffineFacet) : ProperParam 3 :=
  ⟨F.base,F.tangent⟩

def SpacelikeAffineFacet.lowerProperParam (F : SpacelikeAffineFacet) (k : Fin 3) : ProperParam 2 :=
  ⟨F.base,F.tangent.comp (insertZeroLinearMap k).toContinuousLinearMap⟩

theorem SpacelikeAffineFacet.lowerProper_embed (F : SpacelikeAffineFacet) (k : Fin 3) (y : Ref 2) :
    (F.lowerProperParam k).embed y=F.lowerTriangleParam k y := rfl

theorem SpacelikeAffineFacet.lowerProper_density (F : SpacelikeAffineFacet) (k : Fin 3) :
    (F.lowerProperParam k).density=F.lowerDensity k := by
  have he : (F.lowerProperParam k).gram=F.lowerGram k := by
    ext i j
    rw [ProperParam.gram_apply]
    change lorentz (F.tangent (k.insertNth 0 (refAxis i)))
      (F.tangent (k.insertNth 0 (refAxis j)))=_
    rw [insertZero_refAxis,insertZero_refAxis]
    rfl
  unfold ProperParam.density SpacelikeAffineFacet.lowerDensity
  rw [he]

theorem SpacelikeAffineFacet.lowerProper_test (F : SpacelikeAffineFacet) (k : Fin 3)
    (φ : Coord → ℝ) (hφ : Continuous φ) :
    (F.lowerProperParam k).testedArea φ=∫ x, φ x ∂F.lowerAreaMeasure k := by
  have hp : Continuous (F.lowerTriangleParam k) := F.embed_C1.continuous.comp
    (continuous_const.finInsertNth k continuous_id)
  unfold ProperParam.testedArea SpacelikeAffineFacet.lowerAreaMeasure
  rw [F.lowerProper_density,integral_smul_measure,ENNReal.toReal_ofReal (show 0≤F.lowerDensity k from Real.sqrt_nonneg _),
    integral_map hp.measurable.aemeasurable hφ.aestronglyMeasurable]
  rfl

theorem rebaseLinear_injective {n : ℕ} (σ : Equiv.Perm (Option (Fin n))) :
    Function.Injective (rebaseLinear σ) := by
  intro x y h
  apply rebase_injective σ
  unfold rebase
  rw [h]

theorem rebaseLinear_inverse {n : ℕ} (σ : Equiv.Perm (Option (Fin n))) (x : Ref n) :
    rebaseLinear σ.symm (rebaseLinear σ x)=x := by
  have h := (rebase_hasFDerivAt σ.symm (rebase σ 0)).comp 0 (rebase_hasFDerivAt σ 0)
  have he : rebase σ.symm ∘ rebase σ=id := funext (rebase_inverse σ)
  rw [he] at h
  exact congrArg (fun L : Ref n →L[ℝ] Ref n => L x) (h.unique (hasFDerivAt_id (0:Ref n)))

theorem SpacelikeAffineFacet.toProperParam_density (F : SpacelikeAffineFacet) :
    F.toProperParam.density=F.density := by
  unfold ProperParam.density SpacelikeAffineFacet.density
  congr 2
  ext i j
  rw [ProperParam.gram_apply]
  rfl

def SpacelikeAffineFacet.relabel (F : SpacelikeAffineFacet) (σ : Equiv.Perm (Option (Fin 3))) :
    SpacelikeAffineFacet where
  base := F.embed (rebase σ 0)
  tangent := F.tangent.comp (rebaseLinear σ)
  spacelike := by
    intro u hu
    exact F.spacelike _ (fun e => hu (rebaseLinear_injective σ (e.trans (map_zero _).symm)))
  gramDetPos := by
    have hEq : (F.toProperParam.rebaseParam σ).gram =
        Matrix.of (fun i j : Fin 3 => lorentz (F.tangent (rebaseLinear σ (refAxis i)))
          (F.tangent (rebaseLinear σ (refAxis j)))) := by
      ext i j
      rw [ProperParam.gram_apply]
      rfl
    have hh : 0<(F.toProperParam.rebaseParam σ).density := by
      rw [ProperParam.rebase_density,F.toProperParam_density]
      exact F.density_pos
    have hD : 0<(F.toProperParam.rebaseParam σ).gram.det := Real.sqrt_pos.mp hh
    rw [hEq] at hD
    exact hD

theorem SpacelikeAffineFacet.relabel_embed (F : SpacelikeAffineFacet) (σ : Equiv.Perm (Option (Fin 3)))
    (x : Ref 3) : (F.relabel σ).embed x=F.embed (rebase σ x) :=
  F.toProperParam.embed_rebased σ x

theorem SpacelikeAffineFacet.relabel_density (F : SpacelikeAffineFacet) (σ : Equiv.Perm (Option (Fin 3))) :
    (F.relabel σ).density=F.density := by
  calc
    _ = (F.relabel σ).toProperParam.density := (F.relabel σ).toProperParam_density.symm
    _ = (F.toProperParam.rebaseParam σ).density := rfl
    _ = F.toProperParam.density := F.toProperParam.rebase_density σ
    _ = _ := F.toProperParam_density

def capSwap (k : Fin 3) : Equiv.Perm (Option (Fin 3)) :=
  Equiv.swap none (some k)

theorem capSwap_component (k : Fin 3) (v : Ref 3) :
    rebaseLinear (capSwap k) v k= -(∑ j, v j) := by
  simp [rebaseLinear,capSwap,linearWeight]

theorem capSwap_insert (k : Fin 3) (y : Ref 2) :
    rebase (capSwap k) (k.insertNth 0 y)=k.insertNth (height y) y := by
  have hsum : (∑ i : Fin 3, k.insertNth (0:ℝ) y i)=∑ i : Fin 2,y i := by
    rw [Fin.sum_univ_succAbove _ k]
    simp
  funext i
  rw [rebase_component]
  rcases k.eq_self_or_eq_succAbove i with e | ⟨j,e⟩
  · subst i
    simp [capSwap,baryWeight,height,hsum]
  · subst i
    have hne : (some (k.succAbove j) : Option (Fin 3))≠some k :=
      Option.some_injective _ |>.ne (Fin.succAbove_ne k j)
    rw [capSwap,Equiv.swap_apply_of_ne_of_ne (by simp) hne]
    simp [baryWeight]

def SpacelikeAffineFacet.capProperParam (F : SpacelikeAffineFacet) (k : Fin 3) : ProperParam 2 :=
  (F.relabel (capSwap k)).lowerProperParam k

theorem SpacelikeAffineFacet.capProper_embed (F : SpacelikeAffineFacet) (k : Fin 3) (y : Ref 2) :
    (F.capProperParam k).embed y=F.embed (k.insertNth (height y) y) := by
  rw [SpacelikeAffineFacet.capProperParam,SpacelikeAffineFacet.lowerProper_embed]
  unfold SpacelikeAffineFacet.lowerTriangleParam
  rw [F.relabel_embed,capSwap_insert]

private def capVertexIndex (k : Fin 3) : Option (Fin 2) ≃ Fin 3 where
  toFun u := u.elim k k.succAbove
  invFun j := Fin.succAboveCases k none some j
  left_inv u := by fin_cases k <;> fin_cases u <;> decide
  right_inv j := by fin_cases k <;> fin_cases j <;> decide

theorem SpacelikeAffineFacet.capProper_vertex (F : SpacelikeAffineFacet) (k : Fin 3)
    (u : Option (Fin 2)) :
    (F.capProperParam k).vertex u=F.embed (refAxis (capVertexIndex k u)) := by
  rw [ProperParam.vertex,F.capProper_embed]
  congr 1
  rcases u with _|j
  · have h₀ : height (0:Ref 2)=1 := by simp [height]
    rw [show simplexRefVertex (none:Option (Fin 2))=(0:Ref 2) from rfl,h₀]
    funext i
    rcases k.eq_self_or_eq_succAbove i with e | ⟨l,e⟩
    · subst i
      simp [refAxis,capVertexIndex]
    · subst i
      simp [refAxis,capVertexIndex]
  · have h₀ : height (refAxis j)=0 := by simp [height,refAxis,Finset.sum_ite_eq]
    rw [show simplexRefVertex (some j)=refAxis j from rfl,h₀,insertZero_refAxis]
    rfl

theorem SpacelikeAffineFacet.cap_projected_test_independent (F : SpacelikeAffineFacet)
    (k l : Fin 3) (φ : Coord → ℝ) :
    (∫ y in solid 2, φ (F.embed (k.insertNth (height y) y))) =
      ∫ y in solid 2, φ (F.embed (l.insertNth (height y) y)) := by
  let P := F.capProperParam k
  let Q := F.capProperParam l
  let σ := (capVertexIndex l).trans (capVertexIndex k).symm
  have he (i : Option (Fin 2)) : Q.vertex i=P.vertex (σ i) := by
    simp only [P,Q,F.capProper_vertex]
    change F.embed (refAxis (capVertexIndex l i))=
      F.embed (refAxis (capVertexIndex k ((capVertexIndex k).symm (capVertexIndex l i))))
    rw [Equiv.apply_symm_apply]
  have hR := P.same_vertices_rebased Q σ he
  have hInv := rebase_integral_invariant σ (φ ∘ Q.embed)
  simp_rw [Function.comp_apply,←Q.embed_rebased,hR] at hInv
  simp_rw [P,Q,F.capProper_embed] at hInv
  exact hInv

def SpacelikeAffineFacet.capOutward (F : SpacelikeAffineFacet) (k : Fin 3) : Coord :=
  (F.relabel (capSwap k)).outwardLower k

def SpacelikeAffineFacet.capProperMeasure (F : SpacelikeAffineFacet) (k : Fin 3) : Measure Coord :=
  (F.relabel (capSwap k)).lowerAreaMeasure k

theorem SpacelikeAffineFacet.capArea_conormal_integral (F : SpacelikeAffineFacet)
    (k : Fin 3) (v : Ref 3) (φ : Coord → ℝ) (hφ : Continuous φ) :
    (∫ x, lorentz (F.tangent v) (F.capOutward k)*φ x ∂F.capProperMeasure k) =
      F.density*(∑ i, v i)*(∫ y in solid 2, φ (F.embed (k.insertNth (height y) y))) := by
  let σ := capSwap k
  have hσ : σ.symm=σ := by simp [σ,capSwap]
  have he := rebaseLinear_inverse σ v
  rw [hσ] at he
  have hv : (F.relabel σ).tangent (rebaseLinear σ v)=F.tangent v := by
    change F.tangent (rebaseLinear σ (rebaseLinear σ v))=_
    rw [he]
  unfold SpacelikeAffineFacet.capOutward SpacelikeAffineFacet.capProperMeasure
  rw [←hv,(F.relabel σ).lowerArea_conormal_integral k _ φ hφ,F.relabel_density,
    show rebaseLinear σ v k = -(∑ i, v i) from capSwap_component k v]
  have hcap (y : Ref 2) : (F.relabel σ).lowerTriangleParam k y =
      F.embed (k.insertNth (height y) y) :=
    ((F.relabel σ).lowerProper_embed k y).symm.trans (F.capProper_embed k y)
  simp_rw [hcap]
  ring

/-- Gauge-free exact proper Stokes on every one of the four physical
triangles of a single spacelike tetrahedron, with the cap represented
once even though slicing uses three cap charts. -/
theorem SpacelikeAffineFacet.all_triangles_stokes (F : SpacelikeAffineFacet)
    (φ : Coord → ℝ) (hφ : ContDiff ℝ 1 φ) (v : Ref 3) :
    (∫ x, derivativeIn (F.tangent v) φ x ∂F.properMeasure)=
      (∫ x, lorentz (F.tangent v) (F.capOutward 0)*φ x ∂F.capProperMeasure 0)+
      ∑ k : Fin 3, ∫ x, lorentz (F.tangent v) (F.outwardLower k)*φ x ∂F.lowerAreaMeasure k := by
  rw [F.tangential_stokes φ hφ v,F.capArea_conormal_integral 0 v φ hφ.continuous]
  simp_rw [F.lowerArea_conormal_integral _ v φ hφ.continuous]
  have hHeight : Continuous (height (n:=2)) := by unfold height; fun_prop
  have hc (k : Fin 3) : Continuous (fun y : Ref 2 => φ (F.embed (k.insertNth (height y) y))) :=
    hφ.continuous.comp (F.embed_C1.continuous.comp (hHeight.finInsertNth k continuous_id))
  have hl (k : Fin 3) : Continuous (fun y : Ref 2 => φ (F.lowerTriangleParam k y)) :=
    hφ.continuous.comp (F.embed_C1.continuous.comp (continuous_const.finInsertNth k continuous_id))
  have hh (k : Fin 3) : F.triangleFlux k φ =
      (∫ y in solid 2, φ (F.embed ((0:Fin 3).insertNth (height y) y))) -
        (∫ y in solid 2, φ (F.lowerTriangleParam k y)) := by
    change (∫ y in solid 2, (φ (F.embed (k.insertNth (height y) y))-
      φ (F.lowerTriangleParam k y))) = _
    rw [integral_sub (ContinuousOn.integrableOn_compact (solid_compact 2) (hc k).continuousOn)
      (ContinuousOn.integrableOn_compact (solid_compact 2) (hl k).continuousOn),
      F.cap_projected_test_independent k 0 φ]
  simp_rw [hh,mul_sub,Finset.sum_sub_distrib]
  rw [←Finset.sum_mul,sub_eq_add_neg,←Finset.sum_neg_distrib]
  congr 1
  · rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

end
end SAQG.Sections.Gravity.ReggeInterpolation
