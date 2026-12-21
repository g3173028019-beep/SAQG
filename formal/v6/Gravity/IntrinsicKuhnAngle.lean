import Gravity.SignedGramAngle

/-! A concrete intrinsic angle operation for the actual four-cell Kuhn
registration. The Gram of the two normal rays is computed by a Schur
complement of the spacelike hinge Gram and uses only registered signed squared
lengths. The positive oriented area root is in actual cyclic ray order. -/
namespace SAQG.Sections.Gravity.IntrinsicKuhnAngle

open Set Filter AffineStar FlatDevelopedJet SignedGramAngle
open scoped Topology ContDiff BigOperators
set_option linter.unusedSectionVars false
noncomputable section

abbrev Lengths := StarEdge → ℝ

def spokeGram (L : Lengths) (c : Bool×Bool) (j k : Fin 5) : ℝ :=
  (L (c,0,j)+L (c,0,k)-L (c,j,k))/2

def hingeDet (L : Lengths) (c : Bool×Bool) : ℝ :=
  spokeGram L c 2 2 * spokeGram L c 4 4 - (spokeGram L c 2 4)^2

def normalGram (L : Lengths) (c : Bool×Bool) (j k : Fin 5) : ℝ :=
  spokeGram L c j k -
  (spokeGram L c 4 4 * spokeGram L c 2 j * spokeGram L c 2 k -
   spokeGram L c 2 4 * (spokeGram L c 2 j * spokeGram L c 4 k +
                         spokeGram L c 4 j * spokeGram L c 2 k) +
   spokeGram L c 2 2 * spokeGram L c 4 j * spokeGram L c 4 k) / hingeDet L c

def incomingIndex (i : Fin 4) : Fin 5 := if i=0 ∨ i=2 then 1 else 3
def wedgeR (L : Lengths) (i : Fin 4) : ℝ :=
  normalGram L (cycleCell i) (incomingIndex i) (incomingIndex i)
def wedgeS (L : Lengths) (i : Fin 4) : ℝ :=
  normalGram L (cycleCell i) (commonRayIndex i) (commonRayIndex i)
def wedgeQ (L : Lengths) (i : Fin 4) : ℝ :=
  normalGram L (cycleCell i) (incomingIndex i) (commonRayIndex i)

def Strict (L : Lengths) : Prop :=
  ∀ i : Fin 4, 0<hingeDet L (cycleCell i) ∧ 0<wedgeR L i ∧ 0<wedgeS L i ∧
    0<gramDiscriminant (wedgeR L i) (wedgeS L i) (wedgeQ L i)

def defect (L : Lengths) : ℝ :=
  -(∑ i : Fin 4, signedAngle true (wedgeR L i) (wedgeS L i) (wedgeQ L i))

def referenceLengths : Lengths := fun e =>
  let d := edgeEnd e-edgeStart e
  lorentz d d

theorem moved_zero (B : LinearStrain) :
    registeredMovedLengths B 0=referenceLengths := by
  funext e
  simp [registeredMovedLengths,movedLength,moved,referenceLengths]

private theorem reference_spoke (c : Bool×Bool) (j k : Fin 5) :
    spokeGram referenceLengths c j k = lorentz (vertex c j.val) (vertex c k.val) := by
  have h0 : vertex c 0=(0:Coord) := by
    rw [(shared_hinge c).1]
    funext z
    fin_cases z <;> rfl
  unfold spokeGram referenceLengths edgeEnd edgeStart
  dsimp only
  have hz : vertex c ((0:Fin 5):Nat)=0 := h0
  rw [hz,sub_zero,sub_zero]
  unfold lorentz d4
  simp only [Pi.sub_apply]
  ring

theorem reference_hingePivot (c : Bool×Bool) :
    hingeDet referenceLengths c = 991/2500 := by
  unfold hingeDet
  simp only [reference_spoke]
  obtain ⟨_,hu,hv⟩ := shared_hinge c
  change lorentz (vertex c 2) (vertex c 2)*lorentz (vertex c 4) (vertex c 4)-
    (lorentz (vertex c 2) (vertex c 4))^2=_
  rw [hu,hv]
  exact hinge_gram.2.2.2

/-- All four intrinsic normal-Gram pivots are strict on the actual reference
edge data for the registered star. This is the numerical reference geometry,
not asserted by a generic angle-branch hypothesis. -/
theorem reference_strict : Strict referenceLengths := by
  intro i
  refine ⟨by rw [reference_hingePivot]; norm_num,?_⟩
  fin_cases i <;>
    simp only [wedgeR,wedgeS,wedgeQ,normalGram,reference_hingePivot,reference_spoke] <;>
    norm_num [incomingIndex,commonRayIndex,cycleCell,gramDiscriminant,vertex,order,lorentz,d4,tilt]

theorem reference_moved_strict (B : LinearStrain) : Strict (registeredMovedLengths B 0) := by
  rw [moved_zero]
  exact reference_strict

theorem spokeGram_smooth (c : Bool×Bool) (j k : Fin 5) (n : ℕ∞ω) :
    ContDiff ℝ n (fun L => spokeGram L c j k) := by
  unfold spokeGram
  fun_prop

theorem hingeDet_smooth (c : Bool×Bool) (n : ℕ∞ω) :
    ContDiff ℝ n (fun L => hingeDet L c) := by
  unfold hingeDet
  exact ((spokeGram_smooth c 2 2 n).mul (spokeGram_smooth c 4 4 n)).sub
    ((spokeGram_smooth c 2 4 n).pow 2)

theorem normalGram_smooth_at (c : Bool×Bool) (j k : Fin 5) (n : ℕ∞ω)
    (L : Lengths) (h : hingeDet L c≠0) : ContDiffAt ℝ n (fun z => normalGram z c j k) L := by
  unfold normalGram
  have hg (u v : Fin 5) := (spokeGram_smooth c u v n).contDiffAt (x:=L)
  exact (hg j k).sub
    (((((hg 4 4).mul (hg 2 j)).mul (hg 2 k)).sub
      ((hg 2 4).mul (((hg 2 j).mul (hg 4 k)).add ((hg 4 j).mul (hg 2 k))))).add
      (((hg 2 2).mul (hg 4 j)).mul (hg 4 k)) |>.div (hingeDet_smooth c n).contDiffAt h)

theorem strict_open_neighborhood {L : Lengths} (h : Strict L) :
    ∀ᶠ p in 𝓝 L, Strict p := by
  have each (i : Fin 4) : ∀ᶠ p in 𝓝 L,
      0<hingeDet p (cycleCell i) ∧ 0<wedgeR p i ∧ 0<wedgeS p i ∧
        0<gramDiscriminant (wedgeR p i) (wedgeS p i) (wedgeQ p i) := by
    have hd := (hingeDet_smooth (cycleCell i) 1).continuous.continuousAt (x:=L)
    have hn := (h i).1.ne'
    have hr := (normalGram_smooth_at (cycleCell i) (incomingIndex i) (incomingIndex i) 1 L hn).continuousAt
    have hs := (normalGram_smooth_at (cycleCell i) (commonRayIndex i) (commonRayIndex i) 1 L hn).continuousAt
    have hq := (normalGram_smooth_at (cycleCell i) (incomingIndex i) (commonRayIndex i) 1 L hn).continuousAt
    have hm : ContinuousAt (fun p : Lengths => gramDiscriminant (wedgeR p i) (wedgeS p i) (wedgeQ p i)) L :=
      (hq.pow 2).sub (hr.mul hs)
    filter_upwards [continuousAt_const.eventually_lt hd (h i).1,
      continuousAt_const.eventually_lt hr (h i).2.1,
      continuousAt_const.eventually_lt hs (h i).2.2.1,
      continuousAt_const.eventually_lt hm (h i).2.2.2] with p hp1 hp2 hp3 hp4
    exact ⟨hp1,hp2,hp3,hp4⟩
  exact (eventually_all_finite (Set.toFinite (univ : Set (Fin 4)))).mpr
    (fun i _ => each i) |>.mono (by intro p h' i; exact h' i (mem_univ i))

theorem reference_common_neighborhood :
    ∀ᶠ L in 𝓝 referenceLengths, Strict L :=
  strict_open_neighborhood reference_strict

theorem spokeGram_moved (B : LinearStrain) (a : ℝ) (c : Bool×Bool) (j k : Fin 5) :
    spokeGram (registeredMovedLengths B a) c j k =
      lorentz (moved B a (vertex c j.val)) (moved B a (vertex c k.val)) := by
  have h0 : moved B a (vertex c ((0:Fin 5):Nat))=0 := by
    have hh : vertex c ((0:Fin 5):Nat)=(0:Coord) := by
      change vertex c 0 = 0
      rw [(shared_hinge c).1]
      funext i
      fin_cases i <;> rfl
    rw [hh]
    simp [moved,quadMove_zero]
  unfold spokeGram registeredMovedLengths movedLength edgeStart edgeEnd
  dsimp only
  rw [h0,sub_zero,sub_zero]
  unfold lorentz d4
  simp only [Pi.sub_apply]
  ring

def ambientHingeDet (u v : Coord) : ℝ :=
  lorentz u u*lorentz v v-(lorentz u v)^2

def ambientSchur (u v x y : Coord) : ℝ :=
  lorentz x y-
  (lorentz v v*lorentz u x*lorentz u y-
   lorentz u v*(lorentz u x*lorentz v y+lorentz v x*lorentz u y)+
   lorentz u u*lorentz v x*lorentz v y)/ambientHingeDet u v

/-- Each intrinsic normal Gram entry really is the ambient Schur complement
of the moved hinge in the shared exact development. -/
theorem normalGram_actual_development (B : LinearStrain) (a : ℝ) (c : Bool × Bool)
    (j k : Fin 5) :
    normalGram (registeredMovedLengths B a) c j k =
      ambientSchur (moved B a hU) (moved B a hV)
        (moved B a (vertex c j.val)) (moved B a (vertex c k.val)) := by
  unfold normalGram hingeDet ambientSchur ambientHingeDet
  simp only [spokeGram_moved]
  obtain ⟨_,hu,hv⟩ := shared_hinge c
  have hu' : vertex c ((2:Fin 5):Nat)=hU := hu
  have hv' : vertex c ((4:Fin 5):Nat)=hV := hv
  rw [hu',hv']

theorem normalGram_reference_rays (c : Bool×Bool) (f g : Bool) :
    normalGram referenceLengths c (if f then 1 else 3) (if g then 1 else 3) =
      lorentz (normalRay c f) (normalRay c g) := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> cases f <;> cases g <;>
    simp only [ite_true,ite_false,normalGram,reference_hingePivot,reference_spoke] <;>
    norm_num [normalRay,projectU,projectV,hU,hV,vertex,order,lorentz,d4,tilt]

theorem signed_wedge_smooth_at (L : Lengths) (H : Strict L) (i : Fin 4) (n : ℕ∞ω) :
    ContDiffAt ℝ n (fun z => signedAngle true (wedgeR z i) (wedgeS z i) (wedgeQ z i)) L := by
  have hn := (H i).1.ne'
  have hr := normalGram_smooth_at (cycleCell i) (incomingIndex i) (incomingIndex i) n L hn
  have hs := normalGram_smooth_at (cycleCell i) (commonRayIndex i) (commonRayIndex i) n L hn
  have hq := normalGram_smooth_at (cycleCell i) (incomingIndex i) (commonRayIndex i) n L hn
  let V := fun p : Lengths => Real.sqrt (gramDiscriminant (wedgeR p i) (wedgeS p i) (wedgeQ p i))
  have hD : ContDiffAt ℝ n (fun p : Lengths => gramDiscriminant (wedgeR p i) (wedgeS p i) (wedgeQ p i)) L :=
    (hq.pow 2).sub (hr.mul hs)
  have hV : ContDiffAt ℝ n V L := hD.sqrt (H i).2.2.2.ne'
  have hsquare : (V L)^2=gramDiscriminant (wedgeR L i) (wedgeS L i) (wedgeQ L i) :=
    Real.sq_sqrt (H i).2.2.2.le
  have hprod : (wedgeQ L i+V L)*(wedgeQ L i-V L)=wedgeR L i*wedgeS L i := by
    unfold gramDiscriminant at hsquare
    nlinarith only [hsquare]
  have hnonzero : wedgeQ L i+V L≠0 ∧ wedgeQ L i-V L≠0 := by
    apply mul_ne_zero_iff.mp
    rw [hprod]
    exact mul_ne_zero (H i).2.1.ne' (H i).2.2.1.ne'
  have hh := ((hq.add hV).div (hq.sub hV) hnonzero.2).log (div_ne_zero hnonzero.1 hnonzero.2)
  exact contDiffAt_const.mul hh

theorem defect_smooth_at (L : Lengths) (H : Strict L) (n : ℕ∞ω) :
    ContDiffAt ℝ n defect L := by
  unfold defect
  exact (ContDiffAt.sum fun i _ => signed_wedge_smooth_at L H i n).neg

theorem moved_lengths_continuous (B : LinearStrain) : Continuous (registeredMovedLengths B) := by
  apply continuous_pi
  intro e
  unfold registeredMovedLengths
  simp_rw [movedLength_polynomial]
  fun_prop

/-- The actual quadratic vertex-motion length data remain together on the
same strict intrinsic angle neighborhood for all sufficiently small scales. -/
theorem strict_moved_near (B : LinearStrain) :
    ∀ᶠ a in 𝓝 (0:ℝ), Strict (registeredMovedLengths B a) := by
  have h := strict_open_neighborhood (reference_moved_strict B)
  exact (moved_lengths_continuous B).continuousAt.eventually h

end
end SAQG.Sections.Gravity.IntrinsicKuhnAngle
