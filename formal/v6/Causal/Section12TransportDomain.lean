import Causal.ActualWardConstraintDomains
/-! Height transport commutes with each gauge derivative on the genuine smooth
configuration core, including the spatial second derivative. Arbitrary cut
phases dress the operator/domain by conjugating the ENTIRE operator. -/
namespace SAQG.Causal.Section12
open Complex Filter
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 480000
abbrev FieldPoint := ℝ×TipDirections×ℝ
abbrev Field := FieldPoint→ℂ
def hVec : FieldPoint := (1,0,0)
def qVec : FieldPoint := (0,0,1)
def zVec (i : Fin 4) : FieldPoint := (0,constraintAxis i,0)
def dir (u : FieldPoint) (f : Field) (x : FieldPoint) := fderiv ℝ f x u
private theorem dir_smooth {n : ℕ} {f : Field} (H : ContDiff ℝ (n+1 : ℕ) f) (u : FieldPoint) :
    ContDiff ℝ n (dir u f) := by
  apply (H.fderiv_right (m:=n) (by simp)).clm_apply contDiff_const

theorem dirs_commute {f : Field} (H : ContDiff ℝ 2 f) (u v : FieldPoint) :
    dir u (dir v f)=dir v (dir u f) := by
  funext x
  have hd:=(H.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num : (1:ℕ∞ω)≠0) x
  have ev (r s : FieldPoint) : dir r (dir s f) x=(fderiv ℝ (fderiv ℝ f) x r) s := by
    have E := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const s x)).fderiv
    have K:=congrArg (fun m : FieldPoint→L[ℝ]ℂ=>m r) E
    change fderiv ℝ (fun y=>fderiv ℝ f y s) x r=_
    rw [K];simp
  rw [ev,ev]
  exact H.contDiffAt.isSymmSndFDerivAt (by norm_num) u v

def bareHeight (h : ℝ) (rate : ℝ→ℝ) (f : Field) : Field := fun x=>
    (-I*(h:ℂ))*dir hVec f x+(-(h:ℂ)^2/2)*(rate x.1:ℂ)*dir qVec (dir qVec f) x

private theorem height_z_derivative {rate : ℝ→ℝ} (H : Differentiable ℝ rate) (i : Fin 4) (x : FieldPoint) :
    dir (zVec i) (fun x : FieldPoint=>(rate x.1:ℂ)) x=0 := by
  let p:=ContinuousLinearMap.fst ℝ ℝ (TipDirections×ℝ)
  have η:=ofRealCLM.hasFDerivAt.comp x ((H x.1).hasFDerivAt.comp x p.hasFDerivAt)
  have K:=congrArg (fun m : FieldPoint→L[ℝ]ℂ=>m (zVec i)) η.fderiv
  change fderiv ℝ (fun x : FieldPoint=>ofRealCLM (rate (p x))) x (zVec i)=_
  apply K.trans;simp [p,zVec]

theorem height_commutes_gauge (h : ℝ) {rate : ℝ→ℝ} (H : Differentiable ℝ rate) {f : Field}
    (F : ContDiff ℝ 3 f) (i : Fin 4) : dir (zVec i) (bareHeight h rate f)=bareHeight h rate (dir (zVec i) f) := by
  let Z:=zVec i
  have F₂ : ContDiff ℝ 2 f := F.of_le (by norm_num)
  have fQ : ContDiff ℝ 2 (dir qVec f) := dir_smooth (n:=2) F _
  have E₀ := dirs_commute F₂ Z hVec
  have E₁ := dirs_commute fQ Z qVec
  have E₂ := dirs_commute F₂ Z qVec
  rw [E₂] at E₁
  let k : ℂ:=-I*h;let l : ℂ:= -(h:ℂ)^2/2
  funext x
  have Dp:=((dir_smooth (n:=1) F₂ hVec).differentiable (by norm_num) x).hasFDerivAt
  have Dq:=((dir_smooth (n:=1) fQ qVec).differentiable (by norm_num) x).hasFDerivAt
  have Da : Differentiable ℝ (fun p : FieldPoint=>(rate p.1:ℂ)) := ofRealCLM.differentiable.comp (H.comp differentiable_fst)
  have E:=((Dp.const_mul k).add ((((Da x).hasFDerivAt.const_mul l).mul Dq))).fderiv
  have K:=congrArg (fun m : FieldPoint→L[ℝ]ℂ=>m Z) E
  change fderiv ℝ (fun x : FieldPoint=>k*dir hVec f x+(l*(rate x.1:ℂ))*dir qVec (dir qVec f) x) x Z=_
  apply K.trans
  change k*dir Z (dir hVec f) x+(l*(rate x.1:ℂ)*dir Z (dir qVec (dir qVec f)) x+
    dir qVec (dir qVec f) x*(l*(fderiv ℝ (fun p : FieldPoint=>(rate p.1:ℂ)) x Z)))=_
  have hz:=height_z_derivative H i x
  change fderiv ℝ (fun x : FieldPoint=>(rate x.1:ℂ)) x Z=0 at hz
  simp only [hz,mul_zero,add_zero,zero_mul]
  change k*dir Z (dir hVec f) x+_ = _
  rw [E₀]
  change k*dir hVec (dir Z f) x+ l*(rate x.1:ℂ)*dir Z (dir qVec (dir qVec f)) x=_
  rw [E₁];rfl

def phaseField (h : ℝ) (G : FieldPoint→ℝ) (f : Field) : Field := fun x=>cexp (I*(G x:ℂ)/h)*f x
def dressedFieldOp (h : ℝ) (G : FieldPoint→ℝ) (op : Field→Field) (f : Field) :=
  phaseField h G (op (phaseField h (-G) f))

theorem full_height_dress (h : ℝ) (G : FieldPoint→ℝ) (op : Field→Field) (f : Field) :
    dressedFieldOp h G op (phaseField h G f)=phaseField h G (op f) := by
  have K : phaseField h (-G) (phaseField h G f)=f := by
    funext x;simp only [phaseField,Pi.neg_apply,ofReal_neg,mul_neg,neg_div]
    rw [←mul_assoc,←Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]
  unfold dressedFieldOp;rw [K]

theorem dressed_height_commutes (h : ℝ) (G : FieldPoint→ℝ) {rate : ℝ→ℝ} (H : Differentiable ℝ rate)
    {f : Field} (F : ContDiff ℝ 3 f) (i : Fin 4) :
    dressedFieldOp h G (dir (zVec i)) (dressedFieldOp h G (bareHeight h rate) (phaseField h G f))=
    dressedFieldOp h G (bareHeight h rate) (dressedFieldOp h G (dir (zVec i)) (phaseField h G f)) := by
  rw [full_height_dress,full_height_dress,full_height_dress,full_height_dress,height_commutes_gauge h H F i]

#print axioms dirs_commute
#print axioms height_commutes_gauge
#print axioms full_height_dress
#print axioms dressed_height_commutes
end
end SAQG.Causal.Section12
