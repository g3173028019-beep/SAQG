import Gravity.Section09TaggedCramerJet
import Gravity.MaterialActualFourthJetControl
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
set_option maxHeartbeats 3000000
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

structure MaterialFourthHistoryFields (H : Type*) where
  F : H→Laboratory
  U : H→M3
  Ui : H→M3
  N : H→Fin 9→Tangent

def MaterialFourthHistoryFields.B (S : MaterialFourthHistoryFields H)
    (d : Fin 4→H) (x : H) (i j : Fin 4) : Tangent :=
  secondForm S.F S.U S.Ui (d i) (d j) x

def MaterialFourthHistoryFields.normalM (S : MaterialFourthHistoryFields H)
    (κ : ℝ) (d : Fin 4→H) (x : H) : Matrix (Fin 9) (Fin 9) ℝ :=
  actualMaterialNineNormalMatrix κ S.F S.U S.Ui x d (S.N x)

def MaterialFourthHistoryFields.normalTT (S : MaterialFourthHistoryFields H)
    (κ : ℝ) (d : Fin 4→H) (x : H) (j : Fin 9) : ℝ :=
  actualMaterialNormalTensor κ S.F S.U S.Ui x d (S.N x j) 0 0

def MaterialFourthHistoryFields.C (S : MaterialFourthHistoryFields H)
    (κ : ℝ) (d : Fin 4→H) (x : H) : MaterialSmallMatrix :=
  actualMaterialMissingArray κ S.F S.U S.Ui x d (S.N x)

def MaterialFourthHistoryFields.correctedNormal (S : MaterialFourthHistoryFields H)
    (q : H) (i : Fin 3) : Tangent :=
  S.N q (Fin.natAdd 6 i)

def MaterialFourthHistoryFields.mixedD (S : MaterialFourthHistoryFields H)
    (κ : ℝ) (d : Fin 4→H) (q : H) : MixedNormalResponse :=
  Matrix.of fun A i=>targetPair κ (S.correctedNormal q A) (S.B d q 0 i.succ)

def MaterialFourthHistoryFields.projectFourth (S : MaterialFourthHistoryFields H)
    (κ : ℝ) (q : H) : Tangent→ₗ[ℝ]SpatialCurl where
  toFun v i := targetPair κ v (S.correctedNormal q i)
  map_add' a b := funext (fun i=>targetPair_add_left κ a b (S.correctedNormal q i))
  map_smul' c a := funext (fun i=>(targetLowering κ (S.correctedNormal q i)).map_smul c a)

private def spatialTag (i : Fin 6) : Fin 3×Fin 3 :=
  ![(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)] i

private theorem spatialTag_eq (i : Fin 6) :
    materialNineMetricPair (Fin.natAdd 3 i)=
      ((spatialTag i).1.succ,(spatialTag i).2.succ) := by
  fin_cases i <;> rfl

private theorem mixedTag_eq (i : Fin 3) :
    materialNineMetricPair (Fin.castLE (by decide : 3≤9) i)=(0,i.succ) := by
  fin_cases i <;> rfl

private theorem native_Cramer_spatial_column_zero
    (S : MaterialFourthHistoryFields H) (κ : ℝ) (d : Fin 4→H) (q : H)
    (priorRows : ∀ A i j : Fin 3,targetPair κ (S.correctedNormal q A)
      (S.B d q i.succ j.succ)=0) (A : Fin 3) (i : Fin 6) :
    S.normalM κ d q (Fin.natAdd 3 i) (Fin.natAdd 6 A)=0 := by
  change -2*targetPair κ (S.correctedNormal q A)
    (S.B d q (materialNineMetricPair (Fin.natAdd 3 i)).1
      (materialNineMetricPair (Fin.natAdd 3 i)).2)=0
  rw [spatialTag_eq,priorRows,mul_zero]

private theorem native_Cramer_mixed_column
    (S : MaterialFourthHistoryFields H) (κ : ℝ) (d : Fin 4→H) (q : H)
    (A i : Fin 3) :
    S.normalM κ d q (Fin.castLE (by decide : 3≤9) i) (Fin.natAdd 6 A)=
      -2*S.mixedD κ d q A i := by
  change -2*targetPair κ (S.correctedNormal q A)
    (S.B d q (materialNineMetricPair (Fin.castLE (by decide : 3≤9) i)).1
      (materialNineMetricPair (Fin.castLE (by decide : 3≤9) i)).2)=_
  rw [mixedTag_eq]
  rfl

theorem original_actual_native_Cramer_fourth_jet_to_curl
    (S S' : MaterialFourthHistoryFields H) (κ : ℝ) (d : Fin 4→H)
    (Γ : MaterialSymbols H) (q : H)
    (hΓ : ∀ i j k,ContDiffAt ℝ ∞ (fun x=>Γ x i j k) q)
    (hM : MaterialSmoothRows (S.normalM κ d) q) (hM' : MaterialSmoothRows (S'.normalM κ d) q)
    (hb : ∀ j,ContDiffAt ℝ ∞ (fun x=>S.normalTT κ d x j) q)
    (hb' : ∀ j,ContDiffAt ℝ ∞ (fun x=>S'.normalTT κ d x j) q)
    (ndM : (S.normalM κ d q).det≠0) (ndC : (S.C κ d q).det≠0)
    (ndD : (S.mixedD κ d q).det≠0)
    (M0 : S'.normalM κ d q=S.normalM κ d q) (b0 : S'.normalTT κ d q=S.normalTT κ d q)
    (M1 : ∀ (v : H) i j,scalarPartial (fun x=>S'.normalM κ d x i j) v q=
      scalarPartial (fun x=>S.normalM κ d x i j) v q)
    (b1 : ∀ (v : H) i,scalarPartial (fun x=>S'.normalTT κ d x i) v q=
      scalarPartial (fun x=>S.normalTT κ d x i) v q)
    (M2 : ∀ a b i j,materialD₂ (fun x=>S'.normalM κ d x i j) (d a) (d b) q=
      materialD₂ (fun x=>S.normalM κ d x i j) (d a) (d b) q)
    (b2 : ∀ a b, a≠0 ∨ b≠0 → ∀ i,
      materialD₂ (fun x=>S'.normalTT κ d x i) (d a) (d b) q=
        materialD₂ (fun x=>S.normalTT κ d x i) (d a) (d b) q)
    (Z : RingControls→ₗ[ℝ]Tangent) (τ : RingControls)
    (timeTT : ∀ A : Fin 3,
      materialD₂ (fun x=>S'.normalTT κ d x (Fin.natAdd 6 A)) (d 0) (d 0) q-
      materialD₂ (fun x=>S.normalTT κ d x (Fin.natAdd 6 A)) (d 0) (d 0) q =
        -2*targetPair κ (Z τ) (S.correctedNormal q A))
    (priorRows : ∀ A i j : Fin 3,targetPair κ (S.correctedNormal q A)
      (S.B d q i.succ j.succ)=0) :
    let δ := fun k=>materialD₂ (fun x=>S'.C κ d x 0 k) (d 0) (d 0) q-
      materialD₂ (fun x=>S.C κ d x 0 k) (d 0) (d 0) q
    let J := (S.projectFourth κ q).comp Z
    δ 0=0 ∧ ((2:ℝ) • ((S.mixedD κ d q) *ᵥ projectSpatial δ)+J τ)=0 ∧
      materialPhysicalCurlRow d (S'.C κ d) Γ q-materialPhysicalCurlRow d (S.C κ d) Γ q=
        (actualFourthJetCurlMatrix (S.C κ d q) (S.mixedD κ d q) J) *ᵥ τ := by
  exact original_tagged_Cramer_fourth_jet_to_curl (S.normalM κ d) (S'.normalM κ d)
    (S.normalTT κ d) (S'.normalTT κ d) d (S.mixedD κ d q) ((S.projectFourth κ q).comp Z)
    Γ q hΓ hM hM' hb hb' ndM ndC ndD M0 b0 M1 b1 M2 b2 τ timeTT
    (native_Cramer_mixed_column S κ d q)
    (native_Cramer_spatial_column_zero S κ d q priorRows)

#print axioms original_actual_native_Cramer_fourth_jet_to_curl
end
end SAQG.Sections.Gravity.MaterialGramConnection
