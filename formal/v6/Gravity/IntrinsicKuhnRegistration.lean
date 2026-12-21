import Gravity.NormalGramPivot

/-! Exact moving-star registration of the length-only angle operation.
The four normal rays are developed in a single two-dimensional Gram pivot.
Their cyclic signs are controlled by continuous ambient pairings, not by
postulating either their angular sum or an angular derivative. -/
namespace SAQG.Sections.Gravity.IntrinsicKuhnAngle
open Set Filter AffineStar FlatDevelopedJet SignedGramAngle
open scoped Topology BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 150000

private theorem lorentz_symm (x y : Coord) : lorentz x y = lorentz y x := by
  simp only [lorentz,d4]
  ring

theorem ambientSchur_symm (u v x y : Coord) :
    ambientSchur u v x y = ambientSchur u v y x := by
  unfold ambientSchur
  rw [lorentz_symm x y]
  ring

private theorem lorentz_add (x y z : Coord) :
    lorentz (x+y) z = lorentz x z+lorentz y z := by
  unfold lorentz d4
  simp only [Pi.add_apply]
  ring

private theorem lorentz_smul (k : ℝ) (x y : Coord) : lorentz (k • x) y=k*lorentz x y := by
  unfold lorentz d4
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

private theorem ambientSchur_add (u v x y z : Coord) :
    ambientSchur u v (x+y) z = ambientSchur u v x z+ambientSchur u v y z := by
  unfold ambientSchur
  rw [lorentz_add, lorentz_symm u (x+y), lorentz_symm v (x+y), lorentz_add, lorentz_add,
    lorentz_symm x u,lorentz_symm y u,lorentz_symm x v,lorentz_symm y v]
  ring

private theorem ambientSchur_smul (u v x y : Coord) (k : ℝ) :
    ambientSchur u v (k • x) y = k*ambientSchur u v x y := by
  unfold ambientSchur
  rw [lorentz_smul, lorentz_symm u (k • x),lorentz_symm v (k • x),lorentz_smul,lorentz_smul,
    lorentz_symm x u,lorentz_symm x v]
  ring

theorem ambientSchur_hinge_left (u v x : Coord) (h : ambientHingeDet u v≠0) :
    ambientSchur u v u x=0 := by
  unfold ambientSchur
  rw [lorentz_symm v u, sub_eq_zero]
  apply (eq_div_iff h).2
  unfold ambientHingeDet
  ring

theorem ambientSchur_hinge_right (u v x : Coord) (h : ambientHingeDet u v≠0) :
    ambientSchur u v v x=0 := by
  unfold ambientSchur
  rw [sub_eq_zero]
  apply (eq_div_iff h).2
  unfold ambientHingeDet
  ring

theorem ambientSchur_pivot_expansion (u v A B : Coord) (p q r s p' q' r' s' : ℝ)
    (h : ambientHingeDet u v≠0) :
    ambientSchur u v (p • A+q • u+r • B+s • v) (p' • A+q' • u+r' • B+s' • v) =
    p*p'*ambientSchur u v A A+
      (p*r'+r*p')*ambientSchur u v A B+r*r'*ambientSchur u v B B := by
  have he (t : Coord) (k l m n : ℝ) :
      ambientSchur u v (k • A+l • u+m • B+n • v) t =
        k*ambientSchur u v A t+m*ambientSchur u v B t := by
    simp only [ambientSchur_add,ambientSchur_smul,ambientSchur_hinge_left _ _ _ h,
      ambientSchur_hinge_right _ _ _ h,mul_zero,add_zero]
  rw [he,ambientSchur_symm u v A,ambientSchur_symm u v B,he,he,
    ambientSchur_symm u v B A]
  ring

def movedRay (B : LinearStrain) (a : ℝ) (i : Fin 4) : Coord :=
  moved B a (vertex (cycleCell i) (incomingIndex i).val)

theorem movedRay_next (B : LinearStrain) (a : ℝ) (i : Fin 4) :
    movedRay B a (i+1) = moved B a (vertex (cycleCell i) (commonRayIndex i).val) := by
  have hidx : incomingIndex (nextCell i)=commonRayIndex i := by fin_cases i <;> decide
  change moved B a (vertex (cycleCell (nextCell i)) (incomingIndex (nextCell i)).val) =
    moved B a (commonRayPoint i)
  rw [hidx,commonRayPoint_shared]

def movedSchur (B : LinearStrain) (a : ℝ) (x y : Coord) : ℝ :=
  ambientSchur (moved B a hU) (moved B a hV) x y

theorem moved_wedge_gram (B : LinearStrain) (a : ℝ) (i : Fin 4) :
    wedgeR (registeredMovedLengths B a) i = movedSchur B a (movedRay B a i) (movedRay B a i) ∧
    wedgeS (registeredMovedLengths B a) i = movedSchur B a (movedRay B a (i+1)) (movedRay B a (i+1)) ∧
    wedgeQ (registeredMovedLengths B a) i = movedSchur B a (movedRay B a i) (movedRay B a (i+1)) := by
  unfold wedgeR wedgeS wedgeQ
  simp only [normalGram_actual_development,movedRay_next]
  exact ⟨rfl,rfl,rfl⟩

theorem moved_pivot_hinge (B : LinearStrain) (a : ℝ) (c : Bool×Bool) :
    hingeDet (registeredMovedLengths B a) c = ambientHingeDet (moved B a hU) (moved B a hV) := by
  unfold hingeDet ambientHingeDet
  have h2 : vertex c ((2:Fin 5):Nat)=hU := (shared_hinge c).2.1
  have h4 : vertex c ((4:Fin 5):Nat)=hV := (shared_hinge c).2.2
  simp only [spokeGram_moved,h2,h4]

def refW (j : Fin 5) : Coord := vertex (cycleCell 0) j.val

theorem refW_expansion (x : Coord) :
    x=(x 0-x 1) • refW 1+(x 1-x 2) • refW 2+(x 2-x 3) • refW 3+x 3 • refW 4 := by
  funext i
  fin_cases i <;>
    norm_num [refW,cycleCell,vertex,order,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

def DevelopedPivots (B : LinearStrain) (a : ℝ) (S : Developed B a) (x : Coord) : Fin 4 → ℝ :=
  let v := (S.frame 0).symm x
  ![v 0-v 1,v 1-v 2,v 2-v 3,v 3]

theorem developed_pivot_expansion (B : LinearStrain) (a : ℝ) (S : Developed B a) (z : Coord) :
    z = DevelopedPivots B a S z 0 • movedRay B a 0+
      DevelopedPivots B a S z 1 • moved B a hU+
      DevelopedPivots B a S z 2 • movedRay B a 1+
      DevelopedPivots B a S z 3 • moved B a hV := by
  have hs (j : Fin 5) : S.frame 0 (refW j)=moved B a (refW j) := by
    have h' := congrArg (fun f : Coord →L[ℝ] Coord => f (refW j)) (S.frame_eq 0)
    exact h'.trans (cellMap_vertices B (cycleCell 0) a j)
  have he := congrArg (S.frame 0) (refW_expansion ((S.frame 0).symm z))
  simp only [ContinuousLinearEquiv.apply_symm_apply,map_add,map_smul,hs] at he
  have hA : moved B a (refW 1)=movedRay B a 0 := rfl
  have hU' : refW 2=hU := (shared_hinge (cycleCell 0)).2.1
  have hB : moved B a (refW 3)=movedRay B a 1 := by
    rw [show (1:Fin 4)=0+1 by decide,movedRay_next]
    rfl
  have hV' : refW 4=hV := (shared_hinge (cycleCell 0)).2.2
  rw [hA,hU',hB,hV'] at he
  exact he

theorem movedSchur_pivots (B : LinearStrain) (a : ℝ) (S : Developed B a) (z z' : Coord)
    (h : ambientHingeDet (moved B a hU) (moved B a hV)≠0) :
    let P := movedSchur B a
    let A := movedRay B a 0
    let C := movedRay B a 1
    let x := fun w => DevelopedPivots B a S w 0
    let y := fun w => DevelopedPivots B a S w 2
    P z z' = x z*x z'*P A A+(x z*y z'+y z*x z')*P A C+y z*y z'*P C C := by
  dsimp only
  conv_lhs => rw [developed_pivot_expansion B a S z,developed_pivot_expansion B a S z']
  exact ambientSchur_pivot_expansion _ _ _ _ _ _ _ _ _ _ _ _ h

private theorem developed_pivots_on_spoke (B : LinearStrain) (a : ℝ) (S : Developed B a) (j : Fin 5) :
    DevelopedPivots B a S (moved B a (refW j)) =
      ![refW j 0-refW j 1,refW j 1-refW j 2,refW j 2-refW j 3,refW j 3] := by
  have h' := congrArg (fun f : Coord →L[ℝ] Coord => f (refW j)) (S.frame_eq 0)
  have h : S.frame 0 (refW j)=moved B a (refW j) :=
    h'.trans (cellMap_vertices B (cycleCell 0) a j)
  rw [←h]
  simp [DevelopedPivots]

theorem pivot_orientation_from_pairings (B : LinearStrain) (a : ℝ) (S : Developed B a)
    (z z' : Coord) (h : ambientHingeDet (moved B a hU) (moved B a hV)≠0) :
    let P := movedSchur B a
    let A := movedRay B a 0
    let C := movedRay B a 1
    let x := fun w => DevelopedPivots B a S w 0
    let y := fun w => DevelopedPivots B a S w 2
    P C z*P A z'-P A z*P C z' =
      gramDiscriminant (P A A) (P C C) (P A C)*(x z*y z'-y z*x z') := by
  have ha : movedRay B a 0=moved B a (refW 1) := rfl
  have hb : movedRay B a 1=moved B a (refW 3) := by
    rw [show (1:Fin 4)=0+1 by decide,movedRay_next]
    rfl
  have hA := developed_pivots_on_spoke B a S (1:Fin 5)
  have hB := developed_pivots_on_spoke B a S (3:Fin 5)
  rw [←ha] at hA
  rw [←hb] at hB
  dsimp only
  have hEx (w : Coord) := movedSchur_pivots B a S w z h
  have hEx' (w : Coord) := movedSchur_pivots B a S w z' h
  dsimp only at hEx hEx'
  rw [hEx (movedRay B a 0),hEx (movedRay B a 1),
    hEx' (movedRay B a 0),hEx' (movedRay B a 1)]
  simp only [hA,hB]
  norm_num [refW,cycleCell,vertex,order,gramDiscriminant]
  ring

def orientedPivotNumerator (B : LinearStrain) (a : ℝ) (i : Fin 4) : ℝ :=
  let P := movedSchur B a
  let X := movedRay B a
  P (X 1) (X i)*P (X 0) (X (i+1))-P (X 0) (X i)*P (X 1) (X (i+1))

theorem moved_continuous (B : LinearStrain) (x : Coord) :
    Continuous (fun a : ℝ => moved B a x) := by
  unfold moved
  exact continuous_const.add (continuous_id.smul continuous_const)

private theorem lorentz_continuousAt {f g : ℝ → Coord} (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0) :
    ContinuousAt (fun a => lorentz (f a) (g a)) 0 := by
  have hh : Continuous (fun z : Coord×Coord => lorentz z.1 z.2) := by
    unfold lorentz d4
    fun_prop
  let p : ℝ → Coord×Coord := fun t => (f t,g t)
  have hP : ContinuousAt p 0 := hf.prodMk hg
  change ContinuousAt ((fun z : Coord×Coord => lorentz z.1 z.2) ∘ p) 0
  exact (hh.continuousAt (x:=p 0)).comp hP

private theorem schurNumerator_continuousAt
    {a b c d e f g : ℝ → ℝ}
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) (hc : ContinuousAt c 0)
    (hd : ContinuousAt d 0) (he : ContinuousAt e 0) (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0) :
    ContinuousAt (fun t => a t*b t*c t-d t*(b t*e t+f t*c t)+g t*f t*e t) 0 :=
  ((((ha.mul hb).mul hc).sub (hd.mul ((hb.mul he).add (hf.mul hc)))).add ((hg.mul hf).mul he))

theorem movedSchur_continuousAt_zero (B : LinearStrain) (x y : ℝ → Coord)
    (hx : ContinuousAt x 0) (hy : ContinuousAt y 0) :
    ContinuousAt (fun a : ℝ => movedSchur B a (x a) (y a)) 0 := by
  let U := fun a => moved B a hU
  let V := fun a => moved B a hV
  have ul : ContinuousAt U 0 := (moved_continuous B hU).continuousAt
  have vl : ContinuousAt V 0 := (moved_continuous B hV).continuousAt
  have hNum := schurNumerator_continuousAt
    (lorentz_continuousAt vl vl) (lorentz_continuousAt ul hx) (lorentz_continuousAt ul hy)
    (lorentz_continuousAt ul vl) (lorentz_continuousAt vl hy) (lorentz_continuousAt vl hx)
    (lorentz_continuousAt ul ul)
  have hDen : ContinuousAt (fun a => ambientHingeDet (U a) (V a)) 0 :=
    ((lorentz_continuousAt ul ul).mul (lorentz_continuousAt vl vl)).sub
      ((lorentz_continuousAt ul vl).pow 2)
  have hNZ : ambientHingeDet (U 0) (V 0)≠0 := by
    change ambientHingeDet (moved B 0 hU) (moved B 0 hV)≠0
    rw [←moved_pivot_hinge B 0 (cycleCell 0),moved_zero,reference_hingePivot]
    norm_num
  exact (lorentz_continuousAt hx hy).sub (hNum.div hDen hNZ)

theorem orientedPivotNumerator_pos_zero (B : LinearStrain) (i : Fin 4) :
    0<orientedPivotNumerator B 0 i := by
  have ht : ambientHingeDet ![1,1,0,0] ![1,1,1,1]=991/2500 := hinge_gram.2.2.2
  fin_cases i <;>
    norm_num [orientedPivotNumerator,movedSchur,movedRay,moved,ambientSchur,ht,
      incomingIndex,cycleCell,vertex,order,hU,hV,lorentz,d4,tilt]

theorem orientedPivotNumerator_pos_near (B : LinearStrain) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ i : Fin 4, 0<orientedPivotNumerator B a i := by
  have each (i : Fin 4) : ∀ᶠ a in 𝓝 (0:ℝ), 0<orientedPivotNumerator B a i := by
    have hX (j : Fin 4) : ContinuousAt (fun a => movedRay B a j) 0 :=
      (moved_continuous B _).continuousAt
    have hP (j k : Fin 4) :
        ContinuousAt (fun a => movedSchur B a (movedRay B a j) (movedRay B a k)) 0 :=
      movedSchur_continuousAt_zero B _ _ (hX j) (hX k)
    have hh : ContinuousAt (fun a => orientedPivotNumerator B a i) 0 :=
      ((hP 1 i).mul (hP 0 (i+1))).sub ((hP 0 i).mul (hP 1 (i+1)))
    exact continuousAt_const.eventually_lt hh (orientedPivotNumerator_pos_zero B i)
  have ho := (eventually_all_finite (Set.toFinite (univ : Set (Fin 4)))).mpr (fun i _ => each i)
  exact ho.mono (by intro a h i; exact h i (mem_univ i))

set_option maxHeartbeats 750000 in
theorem moved_intrinsic_defect_zero_of_geometry (B : LinearStrain) (a : ℝ) (S : Developed B a)
    (hstrict : Strict (registeredMovedLengths B a))
    (hori : ∀ i : Fin 4, 0<orientedPivotNumerator B a i) :
    defect (registeredMovedLengths B a)=0 := by
  let P := movedSchur B a
  let X := movedRay B a
  let x := fun i => DevelopedPivots B a S (X i) 0
  let y := fun i => DevelopedPivots B a S (X i) 2
  let r := P (X 0) (X 0)
  let s := P (X 1) (X 1)
  let q := P (X 0) (X 1)
  have hn : ambientHingeDet (moved B a hU) (moved B a hV)≠0 := by
    rw [←moved_pivot_hinge B a (cycleCell 0)]
    exact (hstrict 0).1.ne'
  have hR₀ : r=wedgeR (registeredMovedLengths B a) 0 := (moved_wedge_gram B a 0).1.symm
  have hS₀ : s=wedgeS (registeredMovedLengths B a) 0 := (moved_wedge_gram B a 0).2.1.symm
  have hQ₀ : q=wedgeQ (registeredMovedLengths B a) 0 := (moved_wedge_gram B a 0).2.2.symm
  have hr : 0<r := hR₀ ▸ (hstrict 0).2.1
  have hD₀ : gramDiscriminant r s q = gramDiscriminant (wedgeR (registeredMovedLengths B a) 0)
      (wedgeS (registeredMovedLengths B a) 0) (wedgeQ (registeredMovedLengths B a) 0) :=
    (congrArg (fun v => gramDiscriminant v s q) hR₀).trans
      ((congrArg (fun v => gramDiscriminant (wedgeR (registeredMovedLengths B a) 0) v q) hS₀).trans
        (congrArg (fun v => gramDiscriminant (wedgeR (registeredMovedLengths B a) 0)
          (wedgeS (registeredMovedLengths B a) 0) v) hQ₀))
  have hd : 0<gramDiscriminant r s q :=
    lt_of_lt_of_eq (hstrict 0).2.2.2 hD₀.symm
  have hExp (i j : Fin 4) : P (X i) (X j)=
      x i*x j*r+(x i*y j+y i*x j)*q+y i*y j*s :=
    movedSchur_pivots B a S (X i) (X j) hn
  have hR (i : Fin 4) :
      wedgeR (registeredMovedLengths B a) i=x i*x i*r+(x i*y i+y i*x i)*q+y i*y i*s :=
    (moved_wedge_gram B a i).1.trans (hExp i i)
  have hS (i : Fin 4) :
      wedgeS (registeredMovedLengths B a) i=
        x (i+1)*x (i+1)*r+(x (i+1)*y (i+1)+y (i+1)*x (i+1))*q+y (i+1)*y (i+1)*s :=
    (moved_wedge_gram B a i).2.1.trans (hExp (i+1) (i+1))
  have hQ (i : Fin 4) :
      wedgeQ (registeredMovedLengths B a) i=
        x i*x (i+1)*r+(x i*y (i+1)+y i*x (i+1))*q+y i*y (i+1)*s :=
    (moved_wedge_gram B a i).2.2.trans (hExp i (i+1))
  have hp (i : Fin 4) : 0<x i*x i*r+(x i*y i+y i*x i)*q+y i*y i*s := by
    rw [←hR]
    exact (hstrict i).2.1
  have ho (i : Fin 4) : 0≤x i*y (i+1)-y i*x (i+1) := by
    have he : orientedPivotNumerator B a i =
        gramDiscriminant r s q*(x i*y (i+1)-y i*x (i+1)) :=
      pivot_orientation_from_pairings B a S (X i) (X (i+1)) hn
    have hh := hori i
    rw [he] at hh
    exact (pos_of_mul_pos_right hh hd.le).le
  unfold defect
  simp only [hR,hS,hQ]
  rw [pivot_cycle_matches_intrinsic r s q x y hr hd hp ho,neg_zero]

theorem moved_intrinsic_defect_zero_near (B : LinearStrain) :
    ∀ᶠ a in 𝓝 (0:ℝ), defect (registeredMovedLengths B a)=0 := by
  filter_upwards [locally_developed B,strict_moved_near B,orientedPivotNumerator_pos_near B] with
    a hS hD hO
  obtain ⟨S⟩ := hS
  exact moved_intrinsic_defect_zero_of_geometry B a S hD hO

theorem registers_developed_angle (B : LinearStrain) :
    RegistersDevelopedAngle B defect := by
  filter_upwards [locally_developed B,moved_intrinsic_defect_zero_near B] with a ha h
  obtain ⟨S⟩ := ha
  let n : Coord := ![1,0,0,0]
  let t : Coord →ₗ[ℝ] ℝ := LinearMap.proj 0
  let u : Coord →ₗ[ℝ] ℝ := LinearMap.proj 1
  have hT : t n=1 := rfl
  have hU : u n=0 := rfl
  exact ⟨S,n,t,u,hT,hU,h.trans (S.measuredDefect_zero n t u hT hU).symm⟩

/-- Cancellation now applies directly to the actual geodesic length family,
without a branch-agreement hypothesis on the intrinsic angle function. -/
theorem actual_intrinsic_affine_annihilation
    (U : GeodesicRescaled.UniformChart (ℝ × StarEdge) Coord) (B : LinearStrain)
    (hmatch : registeredActualLengths U 0=registeredMovedLengths B 0 ∧
      HasDerivAt (registeredActualLengths U) (registeredAffineJet B) 0 ∧
      HasDerivAt (registeredMovedLengths B) (registeredAffineJet B) 0) :
    HasDerivAt (fun a => defect (registeredActualLengths U a)) 0 0 :=
  (affine_annihilation_of_registered_first_jet U B defect _
    ((defect_smooth_at _ (reference_moved_strict B) 1).differentiableAt_one.hasFDerivAt)
    (registers_developed_angle B) hmatch).2

end
end SAQG.Sections.Gravity.IntrinsicKuhnAngle
