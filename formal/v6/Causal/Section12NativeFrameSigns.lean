import Causal.Section12PerturbedStars
/-! Determinant orientations are uniform even for an arbitrarily thin step:
divide out the exact positive width before invoking continuity. -/
namespace SAQG.Causal.FacetTransport
open Filter Matrix
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 500000

theorem scale_first_ambient_frame (w : ℝ) (a b r s : FlatWardVector) :
    (middleAmbientFrame (w•a) b r s).det=w*(middleAmbientFrame a b r s).det := by
  let A:=middleAmbientFrame a b r s
  have L : A.updateCol 0 (w•middleAmbientCoord a)=middleAmbientFrame (w•a) b r s := by
    ext i j;fin_cases j <;> fin_cases i <;> rfl
  have R : A.updateCol 0 (middleAmbientCoord a)=A := by
    ext i j;fin_cases j <;> rfl
  rw [←L,Matrix.det_updateCol_smul,R]

abbrev StarPos := (ℝ×ℝ)×ℝ
def unitFrameDet (P : StarPos) (c r s : Link) :=
  let o:=lateralCut P.1.1 P.1.2
  (middleAmbientFrame (lineVel P.2) (actualShellVector c-o) (actualShellVector r-o) (actualShellVector s-o)).det

theorem unit_frame_cont (c r s : Link) : Continuous (fun P=>unitFrameDet P c r s) := by
  apply Continuous.matrix_det;apply continuous_pi;intro i;apply continuous_pi;intro j
  fin_cases j <;> fin_cases i <;> dsimp [middleAmbientFrame,middleAmbientCoord,lineVel,lateralCut] <;> fun_prop

def forwardTiltStep (P : StarPos) (w Q : ℝ) (u v : TipDirections) : TiltStep :=
  ⟨P.1.1,P.1.1+w,P.1.2,P.1.2+w*P.2,Q,u,v⟩

theorem tilted_frame_scaled (P : StarPos) (w Q : ℝ) (u v : TipDirections) (c r s : Link) :
    ((forwardTiltStep P w Q u v).frame c r s 0).det=w*unitFrameDet P c r s := by
  let D:=forwardTiltStep P w Q u v
  have M : D.pole 0=w•lineVel P.2 := by
    unfold TiltStep.pole TiltStep.chord
    rw [D.point_zero,D.point_zero]
    ext <;> dsimp [D,forwardTiltStep,lateralPoint,lineVel] <;> ring
  have S (i : Link) : D.shell i 0=actualShellVector i-lateralCut P.1.1 P.1.2 := by
    unfold TiltStep.shell TiltStep.chord
    rw [D.point_zero,D.point_zero]
    simp [D,forwardTiltStep,lateralPoint,lateralCut,heightTangent,northAxis]
  change (middleAmbientFrame (D.pole 0) (D.shell c 0) (D.shell r 0) (D.shell s 0)).det=_
  rw [M,S,S,S,scale_first_ambient_frame];rfl

private def atReference : ActualFlatClosedStep := ⟨2,3,0,0,0⟩
private theorem frame_ref (c r s : Link) : unitFrameDet ((2,0),0) c r s=(atReference.frame c r s 0).det := by
  unfold unitFrameDet ActualFlatClosedStep.frame ActualFlatClosedStep.pole ActualFlatClosedStep.shell ActualFlatClosedStep.chord ActualFlatClosedStep.point
  simp only [actualFlatMiddleStepPoint,flat_ward_tip_at_zero,flat_ward_shell_at_zero]
  have H : ((atReference.hi,0,0,0):FlatWardVector)-(atReference.lo,0,0,0)=lineVel 0 := by
    ext <;> norm_num [atReference,lineVel]
  rw [H]
  have F : lateralCut 2 0=(atReference.lo,0,0,0) := by simp [lateralCut,heightTangent,northAxis,atReference]
  rw [F]

theorem native_orient_uniform : ∀ᶠ P : StarPos in 𝓝 ((2,0),0),∀ w Q : ℝ,0<w→∀ u v : TipDirections,
    (∀ b,(forwardTiltStep P w Q u v).polarOriented b 0) ∧ (∀ h,(forwardTiltStep P w Q u v).eqOriented h 0) := by
  let P₀ : StarPos:=((2,0),0)
  have W : atReference.lo<atReference.hi := by norm_num [atReference]
  let M (c i j k l : Link) (p : StarPos) := unitFrameDet p c i j*unitFrameDet p c k l
  have cont (c i j k l): Continuous (M c i j k l) := (unit_frame_cont _ _ _).mul (unit_frame_cont _ _ _)
  have Jp (b : Bool) : ∀ᶠ p : StarPos in 𝓝 P₀,
      0<M (starPole b) (northEquator 0) (northEquator 1) (northEquator 1) (northEquator 2) p ∧
      0<M (starPole b) (northEquator 0) (northEquator 1) (northEquator 2) (northEquator 0) p := by
    obtain ⟨A,B⟩:=(atReference.polar_circuit_near W b).self_of_nhds
    exact ((cont _ _ _ _ _).continuousAt.eventually (eventually_gt_nhds (by simpa only [M,P₀,frame_ref] using A))).and
      ((cont _ _ _ _ _).continuousAt.eventually (eventually_gt_nhds (by simpa only [M,P₀,frame_ref] using B)))
  have Je (h : Fin 3) : ∀ᶠ p : StarPos in 𝓝 P₀,
      M (northEquator h) (otherEquator h true) (starPole false) (otherEquator h true) (starPole true) p<0 ∧
      M (northEquator h) (otherEquator h true) (starPole false) (otherEquator h false) (starPole false) p<0 ∧
      0<M (northEquator h) (otherEquator h true) (starPole false) (otherEquator h false) (starPole true) p := by
    obtain ⟨A,B,C⟩:=(atReference.equatorial_circuit_near W h).self_of_nhds
    exact ((cont _ _ _ _ _).continuousAt.eventually (eventually_lt_nhds (by simpa only [M,P₀,frame_ref] using A))).and
      (((cont _ _ _ _ _).continuousAt.eventually (eventually_lt_nhds (by simpa only [M,P₀,frame_ref] using B))).and
      ((cont _ _ _ _ _).continuousAt.eventually (eventually_gt_nhds (by simpa only [M,P₀,frame_ref] using C))))
  have mul (w a b : ℝ) : (w*a)*(w*b)=w^2*(a*b) := by ring
  filter_upwards [Filter.eventually_all.mpr Jp,Filter.eventually_all.mpr Je] with p P E w Q W u v
  have ww:=sq_pos_of_pos W
  constructor
  · intro b;obtain ⟨I,J⟩:=P b
    simp only [TiltStep.polarOriented,tilted_frame_scaled,mul]
    exact ⟨mul_pos ww I,mul_pos ww J⟩
  · intro h;obtain ⟨I,J,K⟩:=E h
    simp only [TiltStep.eqOriented,tilted_frame_scaled,mul]
    exact ⟨mul_neg_of_pos_of_neg ww I,mul_neg_of_pos_of_neg ww J,mul_pos ww K⟩

#print axioms scale_first_ambient_frame
#print axioms tilted_frame_scaled
#print axioms native_orient_uniform
end
end SAQG.Causal.FacetTransport
