import Gravity.Section09NativeFourthControlReadback

/-! Actual projection of the two native fourth controls into the
three corrected normal readouts. A regular native Gram realizes the
three physical complement normals; the first ten prior readings
vanish on that complement. No sign or rank of the curl is assumed. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCurl SAQG.Sections.Gravity.QuietAnalyticChart
open Matrix
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def actualNativeComplementNormalProjection (κ : ℝ) (E : Fin 3→Tangent) :
    Tangent→ₗ[ℝ]SpatialCurl where
  toFun v i := targetPair κ v (E i)
  map_add' a b := funext (fun i=>targetPair_add_left κ a b (E i))
  map_smul' c a := funext (fun i=>(targetLowering κ (E i)).map_smul c a)

private def freeCKEmbed : SpatialCurl→ₗ[ℝ]FieldOffsets where
  toFun v := Fin.addCases (m:=10) (n:=3) 0 v
  map_add' v w := by
    funext i
    induction i using Fin.addCases (m:=10) (n:=3) <;> simp
  map_smul' c v := by
    funext i
    induction i using Fin.addCases (m:=10) (n:=3) <;> simp

private def freeCKDecode (p : ChartParameters) (j : LowerCKJet) (N : Tangent) :
    SpatialCurl→ₗ[ℝ]FieldOffsets :=
  ((analyticCKMatrix p j N)⁻¹).mulVecLin.comp freeCKEmbed

private theorem freeComplementReadback (p : ChartParameters) (j : LowerCKJet)
    (N : Tangent) (nd : (analyticCKMatrix p j N).det≠0) (v : FieldOffsets)
    (low : ∀ i : Fin 10,actualCKMap p j N v (Fin.castAdd 3 i)=0) :
    freeCKDecode p j N (fun i=>actualCKMap p j N v (Fin.natAdd 10 i))=v := by
  have E : freeCKEmbed (fun i=>actualCKMap p j N v (Fin.natAdd 10 i))=actualCKMap p j N v := by
    funext i
    induction i using Fin.addCases (m:=10) (n:=3) with
    | left i => simpa only [freeCKEmbed,LinearMap.coe_mk,AddHom.coe_mk,Fin.addCases_left,Pi.zero_apply]
        using (low i).symm
    | right i => simp only [freeCKEmbed,LinearMap.coe_mk,AddHom.coe_mk,Fin.addCases_right]
  unfold freeCKDecode
  rw [LinearMap.comp_apply,E]
  change (analyticCKMatrix p j N)⁻¹ *ᵥ actualCKMap p j N v=v
  have r : actualCKMap p j N v=analyticCKMatrix p j N *ᵥ v := by
    rw [←LinearMap.toMatrix'_mulVec,actual_CK_matrix_represents_readout]
  rw [r]
  rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr nd),one_mulVec]

theorem original_actual_native_fourth_normal_projection_injective
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (E : Fin 3→Tangent)
    (e : Fin 3→FieldOffsets)
    (decode : ∀ i,offsetTangentLinear p j.point (e i)=E i)
    (prior : ∀ i (a : Fin 10),actualCKMap p j N (e i) (Fin.castAdd 3 a)=0)
    (nd : (analyticCKMatrix p j N).det≠0)
    (gram : (Matrix.of (fun i j : Fin 3=>targetPair p.κ (E j) (E i))).det≠0) :
    Function.Injective ((actualNativeComplementNormalProjection p.κ E).comp
      (originalNativeFourthTangent p j N)) := by
  let W := offsetTangentLinear p j.point
  let Pr := actualNativeComplementNormalProjection p.κ E
  let J := Pr.comp (W.comp (freeCKDecode p j N))
  have onto : Function.Surjective J := by
    intro u
    let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i k=>targetPair p.κ (E k) (E i))
    let a := G⁻¹ *ᵥ u
    let v := ∑ i,a i • e i
    let f i := actualCKMap p j N v (Fin.natAdd 10 i)
    have read : ∀ k : Fin 10,actualCKMap p j N v (Fin.castAdd 3 k)=0 := by
      intro k
      change (actualCKRow p j N (Fin.castAdd 3 k)) v=0
      simp only [v,map_sum,map_smul]
      apply Finset.sum_eq_zero
      intro i _
      change a i*(actualCKMap p j N (e i) (Fin.castAdd 3 k))=0
      rw [prior,mul_zero]
    have ret := freeComplementReadback p j N nd v read
    refine ⟨f,?_⟩
    change Pr (W (freeCKDecode p j N f))=u
    rw [show freeCKDecode p j N f=v from ret]
    have K : Pr (W v)=G *ᵥ a := by
      funext i
      change (targetLowering p.κ (E i)) (W v)=(G *ᵥ a) i
      rw [show W v=∑ k,a k • E k by
        dsimp only [v]
        simp only [map_sum,map_smul]
        exact Finset.sum_congr rfl (fun k _=>congrArg (a k • ·) (decode k))]
      simp only [map_sum,map_smul,Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro k _
      change a k * targetPair p.κ (E k) (E i)=targetPair p.κ (E k) (E i)*a k
      exact mul_comm _ _
    rw [K,show a=G⁻¹ *ᵥ u from rfl,mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr gram),one_mulVec]
  have inj : Function.Injective J :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=J) rfl).mpr onto
  let ψ (τ : RingControls) : SpatialCurl := ![τ 0,0,τ 1]
  have eΨ (τ : RingControls) : J (ψ τ)=
      ((actualNativeComplementNormalProjection p.κ E).comp (originalNativeFourthTangent p j N)) τ := rfl
  intro α β h
  rw [←eΨ,←eΨ] at h
  have eq := inj h
  funext i
  fin_cases i
  · exact congrFun eq (0:Fin 3)
  · exact congrFun eq (2:Fin 3)

#print axioms original_actual_native_fourth_normal_projection_injective
end
end SAQG.Sections.Gravity.MaterialGramConnection
