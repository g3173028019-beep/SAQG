import Causal.Section12TiltWardCoordinates
import Causal.ActualMiddleTurnCancellation
/-! Mixed-slope cap gluing on the genuine four-rapidity circuit. A common
open region of six normalized ambient vectors is enough at ANY two positive
adjacent widths; neither their directions nor the two slopes have to agree. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 480000
abbrev SixRays := Fin 6→FlatWardVector
def capCircuit (V : SixRays) := middleAmbientTurn (V 0) (V 1) (V 2) (V 4)+
  middleAmbientTurn (V 0) (V 1) (V 2) (V 5)+(middleAmbientTurn (V 0) (V 1) (V 3) (V 4)+middleAmbientTurn (V 0) (V 1) (V 3) (V 5))
def capStrict (V : SixRays) : Prop :=
  let a:=V 0;let b:=V 1;let x:=V 2;let y:=V 3;let u:=V 4;let v:=V 5
  let P:=middleProjectedGram a b;let D:=fun r s=>(middleAmbientFrame a b r s).det
  0<middleTangentGram a b ∧ 0<P x x ∧ 0<P y y ∧ 0<P u u ∧ 0<P v v ∧
    0<middleProjectedGap a b x u ∧ D x u*D x v<0 ∧ D x u*D y u<0 ∧ 0<D x u*D y v

theorem cap_glue_general {V : SixRays} (I : capStrict V) : capCircuit V=0 :=
  ambient_middle_four_turns_cancel _ _ _ _ _ _ I.1.ne' I.2.1 I.2.2.1 I.2.2.2.1
    I.2.2.2.2.1 I.2.2.2.2.2.1 I.2.2.2.2.2.2.1 I.2.2.2.2.2.2.2.1 I.2.2.2.2.2.2.2.2

def referenceCapStep (e : ShellEdge) : MiddleTurnPath := ⟨1,2,3,0,0,0,0,e⟩
def refRays (e : ShellEdge) : SixRays :=
  let D:=referenceCapStep e
  ![D.a 0,D.b 0,D.x 0,D.y 0,D.l 0,D.r 0]

theorem reference_cap_strict (e : ShellEdge) : capStrict (refRays e) := by
  let D:=referenceCapStep e
  have I := D.strict_initial (by norm_num [D,referenceCapStep]) (by norm_num [D,referenceCapStep]) (by norm_num [D,referenceCapStep]) (by norm_num [D,referenceCapStep])
  have J := (actual_middle_crossing_signs_near_flat (by norm_num :(1:ℝ)<2) (by norm_num :(2:ℝ)<3) 0 0 0 0 e).self_of_nhds
  exact ⟨I.tangent,I.oldRay,I.newRay,I.leftRay,I.rightRay,I.gap,J⟩

theorem cap_strict_open {V : SixRays} (S : capStrict V) : ∀ᶠ q in 𝓝 V,capStrict q := by
  let M (i j : Fin 6) := fun q : SixRays=>middleMetricLinear (q i) (q j)
  have m (i j) : Continuous (M i j) := by
    unfold M middleMetricLinear;dsimp only [LinearMap.coe_mk,AddHom.coe_mk,referenceMetric,referenceTiltForm,obliqueEuclidean]
    fun_prop
  let T:=fun q : SixRays=>middleTangentGram (q 0) (q 1)
  have t : Continuous T := ((m 0 0).mul (m 1 1)).sub ((m 0 1).pow 2)
  let P (i j : Fin 6) := fun q : SixRays=>middleProjectedGram (q 0) (q 1) (q i) (q j)
  have p (i j) : ContinuousAt (P i j) V := by
    unfold P;simp only [middle_projected_gram_formula]
    exact (m i j).continuousAt.sub ((((((m 1 1).mul (m i 0)).mul (m 0 j)).sub
      ((m 0 1).mul (((m i 0).mul (m 1 j)).add ((m i 1).mul (m 0 j))))).add
      (((m 0 0).mul (m i 1)).mul (m 1 j))).continuousAt.div t.continuousAt S.1.ne')
  let D (i j : Fin 6) := fun q : SixRays=>(middleAmbientFrame (q 0) (q 1) (q i) (q j)).det
  have d (i j) : Continuous (D i j) := by
    apply Continuous.matrix_det;apply continuous_pi;intro l;apply continuous_pi;intro k
    fin_cases k <;> fin_cases l <;> dsimp [middleAmbientFrame,middleAmbientCoord] <;> fun_prop
  obtain ⟨t₁,p₂,p₃,p₄,p₅,g,d₁,d₂,d₃⟩:=S
  have R (i) (A : 0<P i i V) := (p i i).eventually (eventually_gt_nhds A)
  have G : ContinuousAt (fun q=>(P 2 4 q)^2-P 2 2 q*P 4 4 q) V := ((p 2 4).pow 2).sub ((p 2 2).mul (p 4 4))
  filter_upwards [t.continuousAt.eventually (eventually_gt_nhds t₁),R 2 p₂,R 3 p₃,R 4 p₄,R 5 p₅,
    G.eventually (eventually_gt_nhds g),((d 2 4).mul (d 2 5)).continuousAt.eventually (eventually_lt_nhds d₁),
    ((d 2 4).mul (d 3 4)).continuousAt.eventually (eventually_lt_nhds d₂),
    ((d 2 4).mul (d 3 5)).continuousAt.eventually (eventually_gt_nhds d₃)] with q a b c d e f g h i
  exact ⟨a,b,c,d,e,f,g,h,i⟩

theorem signed_turn_scale {cw₀ : ℝ} (k : 0<cw₀) (u v g : ℝ) :
    canonicalGramTurn (cw₀^2*u) v (cw₀*g)=canonicalGramTurn u v g := by
  unfold canonicalGramTurn GramSignedTurn
  have M : (cw₀*g)^2-(cw₀^2*u)*v=cw₀^2*(g^2-u*v) := by ring
  have S : normalGramSign (cw₀*g)=normalGramSign g := by
    unfold normalGramSign
    by_cases h : g<0
    · simp [h,mul_neg_of_pos_of_neg k h]
    · simp [h,not_lt.mpr (mul_nonneg k.le (not_lt.mp h))]
  rw [M,Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq k.le,S]
  congr 1
  by_cases Z : √u*√v=0
  · rw [mul_assoc,Z,mul_zero,div_zero,div_zero]
  · rw [mul_assoc]
    field_simp [k.ne',Z] <;> ring

theorem ambient_turn_scale {cw₀ : ℝ} (k : 0<cw₀) (a b x y : FlatWardVector) :
    middleAmbientTurn a b (cw₀•x) y=middleAmbientTurn a b x y := by
  unfold middleAmbientTurn
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [show cw₀*(cw₀*middleProjectedGram a b x x)=cw₀^2*middleProjectedGram a b x x by ring]
  exact signed_turn_scale k _ _ _

#print axioms cap_glue_general
#print axioms reference_cap_strict
#print axioms cap_strict_open
#print axioms signed_turn_scale
#print axioms ambient_turn_scale
end
end SAQG.Causal.FacetTransport
