import Gravity.MaterialQuietNativeFrame
import Gravity.MaterialOffsetDecode
import Quantum.MaterialCauchyGeometry

/-! Actual source native columns represented in the decoded thirteen
offset directions. This preserves their target Gram pairings; matching
specific registered covectors is a distinct calculation. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator ComplexConjugate
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialPhaseBounds
open SAQG.Quantum.MaterialExtrinsic (skewTraceless exp_skewTraceless_special actual_off_skew_traceless
  transported testC testZ)
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows (Vector SourceRange tangentBasis nativeNormalBasis
  markBasis meridianVector slipVector phaseVector)
open SAQG.Quantum.MaterialCauchyControl (R0 rawR0 W Zaxis H0 E3 addV smulV)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1250000

private theorem suZero : skewTraceless (0:M3) := by
  constructor <;> simp

private theorem suAdd (X Y : M3) (hx : skewTraceless X) (hy : skewTraceless Y) :
    skewTraceless (X+Y) :=
  ⟨by rw [Matrix.conjTranspose_add,hx.1,hy.1,neg_add],
    by rw [Matrix.trace_add,hx.2,hy.2,add_zero]⟩

private theorem suSub (X Y : M3) (hx : skewTraceless X) (hy : skewTraceless Y) :
    skewTraceless (X-Y) :=
  ⟨by rw [Matrix.conjTranspose_sub,hx.1,hy.1,neg_sub]; abel,
    by rw [Matrix.trace_sub,hx.2,hy.2,sub_zero]⟩

private theorem suSmul (a : ℝ) (X : M3) (hx : skewTraceless X) :
    skewTraceless (a • X) := by
  constructor
  · rw [real_smul_matrix,Matrix.conjTranspose_smul,hx.1]
    simp only [Complex.star_def,Complex.conj_ofReal,smul_neg,real_smul_matrix]
  · rw [Matrix.trace_smul,hx.2,smul_zero]

private theorem suConj (U V X : M3) (hu : U∈Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hvu : V*U=1) (hx : skewTraceless X) : skewTraceless (U*X*V) := by
  have he := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hu).1
  have hV : V=Uᴴ := by
    calc
      V=V*(U*Uᴴ) := by rw [← Matrix.star_eq_conjTranspose,he,Matrix.mul_one]
      _=(V*U)*Uᴴ := by rw [Matrix.mul_assoc]
      _=Uᴴ := by rw [hvu,Matrix.one_mul]
  constructor
  · rw [hV]
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      hx.1,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  · rw [Matrix.trace_mul_cycle,hvu,Matrix.one_mul,hx.2]

private theorem suAd (X Y : M3) (t : ℝ) (hX : skewTraceless X) (hY : skewTraceless Y) :
    skewTraceless (Ad X Y t) :=
  suConj _ _ _ (exp_skewTraceless_special X t hX) (E_cancel' X t) hY

private theorem suA : skewTraceless A := by
  have h : A=off (Complex.I*c) (Complex.I*c) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,off,c,map_mul,Complex.conj_I,neg_mul]
  rw [h]
  exact actual_off_skew_traceless _ _

private theorem suT3 : skewTraceless t3 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [t3,Matrix.conjTranspose_apply,neg_div]
  · simp [t3,Matrix.trace_diagonal,Fin.sum_univ_succ,neg_div]

private theorem suT2 : skewTraceless t2 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [t2,Matrix.conjTranspose_apply,Complex.star_def]
  · norm_num [Matrix.trace,Matrix.diag,t2,Fin.sum_univ_succ]

private theorem suT0 (κ : ℝ) : skewTraceless (T0 κ) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T0,Matrix.conjTranspose_apply,neg_div,neg_mul]
  · simp [T0,Matrix.trace_diagonal,Fin.sum_univ_succ,div_eq_mul_inv]
    ring

private theorem suEuler (α θ u v w : ℝ) : skewTraceless (EulerRight α θ u v w) :=
  suAd _ _ _ suT3 (suAdd _ _
    (suAdd _ _ (suSmul _ _ suT3) (suSmul _ _ suT2))
    (suSmul _ _ (suAd _ _ _ suT2 suT3)))

private theorem suKz (k θ : ℝ) : skewTraceless (Kz k θ) := suEuler 0 θ k 0 k
private theorem suJ (y : ℝ) : skewTraceless (J y) := suAd _ _ _ suT3 suA
private theorem suKx (κ k θ l : ℝ) : skewTraceless (Kx κ k θ l) :=
  suAdd _ _ (suSmul _ _ (suT0 κ)) (suSmul _ _ (suKz k θ))

private theorem suTransported (R : M3) (y : ℝ) (h : skewTraceless R) :
    skewTraceless (transported R y) := suAd _ _ _ suT3 h

private theorem nativeTangent_su (p : Reference) (i : Fin 4) :
    skewTraceless (tangentBasis p i).compact := by
  have h (t z x y : ℝ) : skewTraceless (SAQG.Quantum.MaterialTwelveRows.tangentTriple p t z x y).compact :=
    suAdd _ _ (suAdd _ _ (suSmul _ _ (suKx _ _ _ _)) (suSmul _ _ (suKz _ _))) (suSmul _ _ (suJ _))
  fin_cases i <;> exact h _ _ _ _

private theorem nativeMeridian_su (p : Reference) (db df : ℝ) :
    skewTraceless (meridianVector p db df).compact :=
  suAdd _ _ (suSmul _ _ (suT0 _)) (suSmul _ _ (suKz _ _))

private theorem nativeNormal_su (p : Reference) (i : Fin 6) :
    skewTraceless (nativeNormalBasis p i).compact := by
  fin_cases i
  · exact nativeMeridian_su p 1 0
  · exact nativeMeridian_su p 0 1
  · exact suTransported testC p.y (actual_off_skew_traceless _ _)
  · exact suTransported testZ p.y (actual_off_skew_traceless _ _)
  · exact suZero
  · exact suT2

private theorem nativePhase_su (p : Reference) : skewTraceless (phaseVector p).compact :=
  suSmul _ _ (suEuler 0 p.θ 1 0 (-1))

private theorem nativeMark_su (p : Reference) (i : Fin 2) :
    skewTraceless (markBasis p i).compact := by
  fin_cases i
  · exact suTransported _ p.y (suSmul _ _ suA)
  · exact nativePhase_su p

private theorem nativeThird_su (p : Reference) : skewTraceless (E3 p).compact := by
  have hr : skewTraceless (R0 p) := by
    unfold R0 rawR0
    exact suSmul _ _ (suSub _ _ (suSmul _ _ (actual_off_skew_traceless _ _))
      (suSmul _ _ (actual_off_skew_traceless _ _)))
  exact suAdd _ _ (suAdd _ _ (nativeMeridian_su p _ _) hr) (suSmul _ _ (nativePhase_su p))

abbrev NativeColumns := (Fin 4 ⊕ Fin 6) ⊕ (Fin 2 ⊕ Fin 1)

def manuscriptNativeColumn (p : Reference) (i : NativeColumns) : Vector :=
  Sum.elim (Sum.elim (tangentBasis p) (nativeNormalBasis p))
    (Sum.elim (markBasis p) (fun _ => E3 p)) i

theorem manuscriptNativeColumn_su (p : Reference) (i : NativeColumns) :
    skewTraceless (manuscriptNativeColumn p i).compact := by
  rcases i with ((i|i)|(i|i))
  · exact nativeTangent_su p i
  · exact nativeNormal_su p i
  · exact nativeMark_su p i
  · exact nativeThird_su p

def physicalQuietParams (p : Reference) (η : ℝ) : ChartParameters :=
  ⟨p.κ,p.k,p.θ,p.S0,p.d,p.a,p.b,η⟩

theorem manuscript_native_column_lifts (p : Reference) (η : ℝ) (hp : SourceRange p)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0)) (i : NativeColumns) :
    let chart := physicalQuietParams p η
    let q : MovingInput := (materialRingPoint p.y,0)
    let V := quietNativeToActual η p.y p.θ (manuscriptNativeColumn p i)
    offsetTangentLinear chart q (decodedOffsetLift chart q V)=V := by
  dsimp only
  have hG : G 0 p.θ 0∈Matrix.specialUnitaryGroup (Fin 3) ℂ := by
    unfold G
    exact mul_mem (mul_mem (exp_skewTraceless_special _ _ suT3)
      (exp_skewTraceless_special _ _ suT2)) (exp_skewTraceless_special _ _ suT3)
  let G₀ : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨G 0 p.θ 0,hG⟩
  have hInv : GInv 0 p.θ 0=(G 0 p.θ 0)ᴴ := by
    have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hG).1
    calc
      GInv 0 p.θ 0=GInv 0 p.θ 0*(G 0 p.θ 0*(G 0 p.θ 0)ᴴ) := by
        rw [← Matrix.star_eq_conjTranspose,hu,Matrix.mul_one]
      _=(GInv 0 p.θ 0*G 0 p.θ 0)*(G 0 p.θ 0)ᴴ := by rw [Matrix.mul_assoc]
      _=(G 0 p.θ 0)ᴴ := by rw [mul_eq_one_comm.mp (G_inverse _ _ _),Matrix.one_mul]
  have hGi : GInv 0 p.θ 0∈Matrix.specialUnitaryGroup (Fin 3) ℂ := by
    rw [hInv]
    exact (star G₀).property
  have hY : skewTraceless (quietNativeToActual η p.y p.θ (manuscriptNativeColumn p i)).2 :=
    suConj _ _ _ hGi (G_inverse _ _ _) (manuscriptNativeColumn_su p i)
  have hRad : 0<S p.S0 (cx (materialRingPoint p.y,0))^2-p.d^2 := by
    simpa [materialRingPoint,cx,S] using hp.radius
  have hd := quiet_actual_decoder_nondegenerate (physicalQuietParams p η) (materialRingPoint p.y)
    hp.κpos hp.k_ne hp.θpos hp.θπ hRad hF
  exact decoded_offset_lift_surjective _ _ _ hF.compact hY hd

#print axioms manuscriptNativeColumn_su
#print axioms manuscript_native_column_lifts

end
end SAQG.Sections.Gravity.MaterialGramConnection

