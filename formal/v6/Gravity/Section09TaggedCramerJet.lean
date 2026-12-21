import Gravity.Section09ActualCramerJet
import Gravity.Section09ActualCurlFourthJet

/-! The native §9 computed cofactor array and the corrected three mixed
normal rows produce the actual curl response. The lower-jet comparison
concerns the actual covariant readouts, not a hypothesized derivative of C. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCurl
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000
set_option maxRecDepth 1800
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem material_partial_const {c : ℝ} (v q : H) :
    scalarPartial (fun _ : H=>c) v q=0 := by
  unfold scalarPartial
  simp

private theorem material_second_const {c : ℝ} (a b q : H) :
    materialD₂ (fun _ : H=>c) a b q=0 := by
  have K : scalarPartial (fun _ : H=>c) b=(fun _ : H=>(0:ℝ)) :=
    funext (fun p=>material_partial_const b p)
  unfold materialD₂
  rw [K]
  exact material_partial_const a q

private theorem material_partial_div_two {f : H→ℝ} {q : H}
    (h : ContDiffAt ℝ ∞ f q) (v : H) :
    scalarPartial (fun x=>f x/2) v q=scalarPartial f v q/2 := by
  have e := material_actual_partial_mul (h.differentiableAt (by simp))
    (differentiableAt_const (c:=(2:ℝ)⁻¹)) v
  simpa only [div_eq_mul_inv,material_partial_const,mul_zero,add_zero] using e

private theorem material_second_div_two {f : H→ℝ} {q : H}
    (h : ContDiffAt ℝ ∞ f q) (a b : H) :
    materialD₂ (fun x=>f x/2) a b q=materialD₂ f a b q/2 := by
  have e := actual_material_partial_product_second h
    (contDiffAt_const (c:=(2:ℝ)⁻¹)) a b
  simpa only [div_eq_mul_inv,material_partial_const,material_second_const,mul_zero,add_zero] using e

private theorem materialSecond_symm_readback
    (w : H→Fin 9→ℝ) (q a b : H) (h : ∀ i,ContDiffAt ℝ ∞ (fun x=>w x i) q) :
    (∀ j : Fin 3,
      materialD₂ (fun x=>materialNineSymmetricCoefficients (w x) 0 j.succ) a b q=
        materialD₂ (fun x=>w x (Fin.castLE (by decide : 3≤9) j)) a b q / 2) ∧
    materialD₂ (fun x=>materialNineSymmetricCoefficients (w x) 0 0) a b q=0 := by
  refine ⟨?_,?_⟩
  · intro j
    fin_cases j <;> exact material_second_div_two (h _) a b
  · change materialD₂ (fun _ : H=>(1:ℝ)) a b q=0
    exact material_second_const a b q

private def entryPattern (i j : Fin 4) : Option (Fin 9 × Bool) :=
  (![![none,some (0,true),some (1,true),some (2,true)],
     ![some (0,true),some (3,false),some (4,true),some (5,true)],
     ![some (1,true),some (4,true),some (6,false),some (7,true)],
     ![some (2,true),some (5,true),some (7,true),some (8,false)]] :
     Fin 4→Fin 4→Option (Fin 9 × Bool)) i j

private def patternEntry (p : Option (Fin 9 × Bool)) (w : Fin 9→ℝ) : ℝ :=
  match p with
  | none => 1
  | some (k, false) => w k
  | some (k, true) => w k/2

private theorem patternEntry_eq (w : Fin 9→ℝ) (i j : Fin 4) :
    materialNineSymmetricCoefficients w i j=patternEntry (entryPattern i j) w := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem material_jet_component_equal
    (w w' : H→Fin 9→ℝ) (q a b : H)
    (h : ∀ i,ContDiffAt ℝ ∞ (fun x=>w x i) q)
    (h' : ∀ i,ContDiffAt ℝ ∞ (fun x=>w' x i) q)
    (g1 : ∀ i,scalarPartial (fun x=>w' x i) a q=scalarPartial (fun x=>w x i) a q)
    (g2 : ∀ i,materialD₂ (fun x=>w' x i) a b q=materialD₂ (fun x=>w x i) a b q) :
    (∀ i j,scalarPartial (fun x=>materialNineSymmetricCoefficients (w' x) i j) a q=
      scalarPartial (fun x=>materialNineSymmetricCoefficients (w x) i j) a q) ∧
    (∀ i j,materialD₂ (fun x=>materialNineSymmetricCoefficients (w' x) i j) a b q=
      materialD₂ (fun x=>materialNineSymmetricCoefficients (w x) i j) a b q) := by
  have d1 (i : Fin 9) : scalarPartial (fun x=>w' x i/2) a q=
      scalarPartial (fun x=>w x i/2) a q := by
    rw [material_partial_div_two (h' i),material_partial_div_two (h i),g1]
  have d2 (i : Fin 9) : materialD₂ (fun x=>w' x i/2) a b q=
      materialD₂ (fun x=>w x i/2) a b q := by
    rw [material_second_div_two (h' i),material_second_div_two (h i),g2]
  have P (u : H→Fin 9→ℝ) (i j : Fin 4) :
      (fun x=>materialNineSymmetricCoefficients (u x) i j)=
        (fun x=>patternEntry (entryPattern i j) (u x)) :=
    funext (fun x=>patternEntry_eq (u x) i j)
  constructor
  · intro i j
    rw [P w' i j,P w i j]
    cases entryPattern i j with
    | none => rfl
    | some p =>
      rcases p with ⟨k,t⟩
      cases t
      · exact g1 k
      · exact d1 k
  · intro i j
    rw [P w' i j,P w i j]
    cases entryPattern i j with
    | none => rfl
    | some p =>
      rcases p with ⟨k,t⟩
      cases t
      · exact g2 k
      · exact d2 k

private theorem material_symmetric_weight_array_smooth
    (w : H→Fin 9→ℝ) (q : H) (h : ∀ i,ContDiffAt ℝ ∞ (fun x=>w x i) q) :
    MaterialSmoothRows (fun x=>materialNineSymmetricCoefficients (w x)) q := by
  intro i j
  rw [show (fun x=>materialNineSymmetricCoefficients (w x) i j)=
      (fun x=>patternEntry (entryPattern i j) (w x)) from
    funext (fun x=>patternEntry_eq (w x) i j)]
  cases entryPattern i j with
  | none => exact contDiffAt_const
  | some p =>
    rcases p with ⟨k,t⟩
    cases t
    · exact h k
    · exact (h k).div_const 2

private theorem materialCramer_normalC_smooth
    (M : H→Matrix (Fin 9) (Fin 9) ℝ) (b : H→Fin 9→ℝ) (q : H)
    (hM : MaterialSmoothRows M q) (hb : ∀ i,ContDiffAt ℝ ∞ (fun x=>b x i) q)
    (nd : (M q).det≠0) :
    MaterialSmoothRows (fun x=>materialNineSymmetricCoefficients (materialCramerWeights M b x)) q := by
  have h (i : Fin 9) : ContDiffAt ℝ ∞ (fun x=>materialCramerWeights M b x i) q := by
    unfold materialCramerWeights vecMul dotProduct
    exact (ContDiffAt.sum (s:=Finset.univ) (fun k _=>(hb k).mul (hM.inv nd k i))).neg
  exact material_symmetric_weight_array_smooth _ q h

theorem original_tagged_Cramer_fourth_jet_to_curl
    (M M' : H→Matrix (Fin 9) (Fin 9) ℝ) (b b' : H→Fin 9→ℝ) (d : Fin 4→H)
    (D : MixedNormalResponse) (J : RingControls→ₗ[ℝ]SpatialCurl)
    (Γ : MaterialSymbols H) (q : H)
    (hΓ : ∀ i j k,ContDiffAt ℝ ∞ (fun x=>Γ x i j k) q)
    (hM : MaterialSmoothRows M q) (hM' : MaterialSmoothRows M' q)
    (hb : ∀ j,ContDiffAt ℝ ∞ (fun x=>b x j) q)
    (hb' : ∀ j,ContDiffAt ℝ ∞ (fun x=>b' x j) q)
    (ndM : (M q).det≠0) (ndC : (materialNineSymmetricCoefficients (materialCramerWeights M b q)).det≠0)
    (ndD : D.det≠0)
    (M0 : M' q=M q) (b0 : b' q=b q)
    (M1 : ∀ (v : H) i j,scalarPartial (fun x=>M' x i j) v q=
      scalarPartial (fun x=>M x i j) v q)
    (b1 : ∀ (v : H) i,scalarPartial (fun x=>b' x i) v q=
      scalarPartial (fun x=>b x i) v q)
    (M2 : ∀ a b i j,materialD₂ (fun x=>M' x i j) (d a) (d b) q=
      materialD₂ (fun x=>M x i j) (d a) (d b) q)
    (b2 : ∀ a c, a≠0 ∨ c≠0 → ∀ i,
      materialD₂ (fun x=>b' x i) (d a) (d c) q=
        materialD₂ (fun x=>b x i) (d a) (d c) q)
    (τ : RingControls)
    (timeTT : ∀ A : Fin 3,
      materialD₂ (fun x=>b' x (Fin.natAdd 6 A)) (d 0) (d 0) q-
      materialD₂ (fun x=>b x (Fin.natAdd 6 A)) (d 0) (d 0) q =
        -2*(J τ A))
    (Mix : ∀ (A i : Fin 3), M q (Fin.castLE (by decide : 3≤9) i) (Fin.natAdd 6 A)= -2*D A i)
    (Zero : ∀ (A : Fin 3) (i : Fin 6),M q (Fin.natAdd 3 i) (Fin.natAdd 6 A)=0) :
    let δ := fun k=>materialD₂ (fun x=>materialNineSymmetricCoefficients (materialCramerWeights M' b' x) 0 k) (d 0) (d 0) q-
      materialD₂ (fun x=>materialNineSymmetricCoefficients (materialCramerWeights M b x) 0 k) (d 0) (d 0) q
    δ 0=0 ∧ ((2:ℝ) • (D *ᵥ projectSpatial δ)+J τ)=0 ∧
      materialPhysicalCurlRow d (fun x=>materialNineSymmetricCoefficients (materialCramerWeights M' b' x)) Γ q-materialPhysicalCurlRow d (fun x=>materialNineSymmetricCoefficients (materialCramerWeights M b x)) Γ q=
        (actualFourthJetCurlMatrix (materialNineSymmetricCoefficients (materialCramerWeights M b q)) D J) *ᵥ τ := by
  intro δ
  let w := materialCramerWeights M b
  let w' := materialCramerWeights M' b'
  have full a c := original_actual_Cramer_matched_lower_jets M M' b b' q hM hM' hb hb'
    ndM M0 b0 M1 b1 (d a) (d c) (M2 a c)
  have C0 : materialNineSymmetricCoefficients (materialCramerWeights M' b' q)=materialNineSymmetricCoefficients (materialCramerWeights M b q) :=
    congrArg materialNineSymmetricCoefficients (full 0 0).1
  have zw (i : Fin 9) : ContDiffAt ℝ ∞ (fun x=>w x i) q := by
    unfold w materialCramerWeights vecMul dotProduct
    exact (ContDiffAt.sum (s:=Finset.univ) (fun j _=>(hb j).mul (hM.inv ndM j i))).neg
  have ndM' : (M' q).det≠0 := fun h=>ndM ((congrArg Matrix.det M0).symm.trans h)
  have zw' (i : Fin 9) : ContDiffAt ℝ ∞ (fun x=>w' x i) q := by
    unfold w' materialCramerWeights vecMul dotProduct
    exact (ContDiffAt.sum (s:=Finset.univ) (fun j _=>(hb' j).mul (hM'.inv ndM' j i))).neg
  have secondW (a c : Fin 4) (good : a≠0 ∨ c≠0) (i : Fin 9) :
      materialD₂ (fun x=>w' x i) (d a) (d c) q=
        materialD₂ (fun x=>w x i) (d a) (d c) q := by
    have E := (full a c).2.2
    have E0 : (fun i=>materialD₂ (fun x=>b' x i) (d a) (d c) q-
      materialD₂ (fun x=>b x i) (d a) (d c) q)=0 :=
      funext (fun j=>sub_eq_zero.mpr (b2 a c good j))
    rw [E0,neg_zero] at E
    have P := congrArg (fun z=>z ᵥ* (M q)⁻¹) E
    rw [vecMul_vecMul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ndM),vecMul_one,zero_vecMul] at P
    exact sub_eq_zero.mp (congrFun P i)
  have C1 (a i j : Fin 4) : scalarPartial (fun x=>materialNineSymmetricCoefficients (materialCramerWeights M' b' x) i j) (d a) q=
      scalarPartial (fun x=>materialNineSymmetricCoefficients (materialCramerWeights M b x) i j) (d a) q :=
    (material_jet_component_equal w w' q (d a) (d 1) zw zw' ((full a 1).2.1 (d a))
      (secondW a 1 (.inr (by decide)))).1 i j
  have C2 (a c : Fin 4) (good : a≠0 ∨ c≠0) (i j : Fin 4) :
      materialD₂ (fun x=>materialNineSymmetricCoefficients (materialCramerWeights M' b' x) i j) (d a) (d c) q=
        materialD₂ (fun x=>materialNineSymmetricCoefficients (materialCramerWeights M b x) i j) (d a) (d c) q :=
    (material_jet_component_equal w w' q (d a) (d c) zw zw' ((full a c).2.1 (d a))
      (secondW a c good)).2 i j
  have δ0 : δ 0=0 := by
    change materialD₂ (fun x=>materialNineSymmetricCoefficients (w' x) 0 0) (d 0) (d 0) q-
      materialD₂ (fun x=>materialNineSymmetricCoefficients (w x) 0 0) (d 0) (d 0) q=0
    rw [(materialSecond_symm_readback w' q (d 0) (d 0) zw').2,
      (materialSecond_symm_readback w q (d 0) (d 0) zw).2,sub_zero]
  let Δw := fun i=>materialD₂ (fun x=>w' x i) (d 0) (d 0) q-
    materialD₂ (fun x=>w x i) (d 0) (d 0) q
  have DRel (i : Fin 3) : Δw (Fin.castLE (by decide : 3≤9) i)=2*δ i.succ := by
    change _=2*(materialD₂ (fun x=>materialNineSymmetricCoefficients (w' x) 0 i.succ) (d 0) (d 0) q-
      materialD₂ (fun x=>materialNineSymmetricCoefficients (w x) 0 i.succ) (d 0) (d 0) q)
    rw [(materialSecond_symm_readback w' q (d 0) (d 0) zw').1 i,
      (materialSecond_symm_readback w q (d 0) (d 0) zw).1 i]
    unfold Δw
    ring
  have normal : ((2:ℝ) • (D *ᵥ projectSpatial δ)+J τ)=0 := by
    funext A
    have E := congrFun (full 0 0).2.2 (Fin.natAdd 6 A)
    change (Δw ᵥ* M q) (Fin.natAdd 6 A) =
      -(materialD₂ (fun x=>b' x (Fin.natAdd 6 A)) (d 0) (d 0) q-
        materialD₂ (fun x=>b x (Fin.natAdd 6 A)) (d 0) (d 0) q) at E
    rw [timeTT A] at E
    have H : (Δw ᵥ* M q) (Fin.natAdd 6 A) =
        ∑ i : Fin 3, (2*δ i.succ)*(-2*D A i) := by
      let F (i : Fin (3+6)) := Δw i*M q i (Fin.natAdd 6 A)
      change (∑ i,F i)=_
      rw [Fin.sum_univ_add (a:=3) (b:=6) F]
      simp only [F,Zero,mul_zero,Finset.sum_const_zero,add_zero]
      apply Finset.sum_congr rfl
      intro i _
      change Δw (Fin.castLE (by decide : 3≤9) i)*M q (Fin.castLE (by decide : 3≤9) i) _=_
      rw [Mix,DRel]
    rw [H,Fin.sum_univ_three] at E
    change 2*(D *ᵥ projectSpatial δ) A+J τ A=0
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    change 2*(D A 0*δ (Fin.succ (0:Fin 3))+D A 1*δ (Fin.succ (1:Fin 3))+
      D A 2*δ (Fin.succ (2:Fin 3)))+J τ A=0
    linarith only [E]
  have CSm : MaterialSmoothRows (fun x=>materialNineSymmetricCoefficients (materialCramerWeights M b x)) q := materialCramer_normalC_smooth M b q hM hb ndM
  have CSm' : MaterialSmoothRows (fun x=>materialNineSymmetricCoefficients (materialCramerWeights M' b' x)) q := materialCramer_normalC_smooth M' b' q hM' hb' ndM'
  have curl := original_actual_local_density_curl_second_time_response d
    (fun x=>materialNineSymmetricCoefficients (materialCramerWeights M b x)) (fun x=>materialNineSymmetricCoefficients (materialCramerWeights M' b' x)) Γ q CSm CSm' hΓ ndC C0 C1 C2
  exact ⟨δ0,normal,original_fourth_jet_curl_response_from_differentiated_rows
    (materialNineSymmetricCoefficients (materialCramerWeights M b q)) D J ndD τ δ _ δ0 normal curl⟩

#print axioms original_tagged_Cramer_fourth_jet_to_curl
end
end SAQG.Sections.Gravity.MaterialGramConnection
