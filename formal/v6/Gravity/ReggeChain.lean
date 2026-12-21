import Gravity.GravityCore
import Gravity.MaterialCore

/-! # Normal-plane metric chain, pinned theory §8–9.
The first half represents finite spacelike-incidence data. In particular the
charge is not a second free copy on each side of a registered interface. -/
namespace SAQG.Sections.Gravity
set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false
open Lean.Grind SAQG.Gravity

section Finite
variable {K H T C : Type} [Field K] [DecidableEq H]

def Four.on (faces : Four H) (v : H → K) : Four K :=
  ⟨v faces.a,v faces.b,v faces.c,v faces.d⟩

def Four.Has (r : Four H) (h : H) :=
  h=r.a ∨ h=r.b ∨ h=r.c ∨ h=r.d

private def atH (i : H) (x : K) (h : H) : K :=
  if h=i then x else 0

private theorem tot_atH (xs : List H) (i : H) (x : K) (nd : xs.Nodup) :
    tot xs (atH i x) = if i ∈ xs then x else 0 := by
  induction xs with
  | nil => simp [tot]
  | cons y ys ih =>
    have np := List.nodup_cons.mp nd
    unfold tot
    rw [ih np.2]
    by_cases h : y=i
    · subst y
      simp [atH,np.1,Semiring.add_zero]
    · have h' : i≠y := fun he => h he.symm
      simp [atH,h,h']; grind

/-- The registered area and charge are single assignments from fixed-length
registration and line/dual pairing. The source explicitly assumes weightClosed;
the tetrahedral area closure and the geometric shape ranks are geometric facts
to establish on a model, not hypotheses about the derived calibration. -/
structure Mesh where
  hinges : List H
  hingesUnique : hinges.Nodup
  allHinges : ∀ h : H, h ∈ hinges
  faces : T → Four H
  facesUnique : ∀ t, [(faces t).a,(faces t).b,(faces t).c,(faces t).d].Nodup
  normal : T → Fin 3 → Four K
  registeredArea : H → K
  areaNe : ∀ h, registeredArea h ≠ 0
  charge : H → K
  areaClosed : ∀ t i, flux (Four.on (faces t) registeredArea) (normal t i)=0
  weightClosed : ∀ t i, flux (Four.on (faces t) charge) (normal t i)=0
  shape : ∀ t, rank3 (normal t)
  reference : H
  referenceTet : T
  referenceTouches : Four.Has (faces referenceTet) reference
  covered : ∀ h, ∃ t, Four.Has (faces t) h
  connected : ∀ t, FacePath
    (fun i j => ∃ h, Four.Has (faces i) h ∧ Four.Has (faces j) h) referenceTet t

variable (M : Mesh (K:=K) (H:=H) (T:=T))

def Mesh.calibratedGain : K := M.charge M.reference / M.registeredArea M.reference

theorem Mesh.local_ratio (t : T) :
    ∃ c : K, ∀ h, Four.Has (M.faces t) h → M.charge h=c*M.registeredArea h := by
  obtain ⟨c,hc,_⟩ := weighted_closure (M.normal t)
    (Four.on (M.faces t) M.registeredArea) (Four.on (M.faces t) M.charge)
    (M.areaClosed t) (M.weightClosed t) (M.shape t) (M.areaNe _)
  refine ⟨c,?_⟩
  intro h hh
  obtain ha|hb|hc'|hd := hh
  · subst h; exact hc.1
  · subst h; exact hc.2.1
  · subst h; exact hc.2.2.1
  · subst h; exact hc.2.2.2

/-- Eq. normal:gain on the entire connected region from registered areas,
the rest-frame Gauss law, and one calibration slot. -/
theorem Mesh.global_ratio (h : H) : M.charge h = M.calibratedGain * M.registeredArea h := by
  classical
  let f : T → K := fun t => Classical.choose (M.local_ratio t)
  have hf (t : T) (j : H) (hj : Four.Has (M.faces t) j) :
      M.charge j=f t*M.registeredArea j := Classical.choose_spec (M.local_ratio t) j hj
  have hf0 := hf M.referenceTet M.reference M.referenceTouches
  have h0 : f M.referenceTet=M.calibratedGain := by
    have hi := Field.mul_inv_cancel (M.areaNe M.reference)
    unfold Mesh.calibratedGain
    rw [Field.div_eq_mul_inv,hf0]; grind
  obtain ⟨t,ht⟩ := M.covered h
  have hp : f M.referenceTet=f t :=
    gain_on_face_path _ f
      (by
        intro i j h
        obtain ⟨j',hi,hj⟩ := h
        exact ⟨M.registeredArea j',M.charge j',M.areaNe j',hf i j' hi,hf j j' hj⟩)
      (M.connected t)
  rw [hf t h ht,←hp,h0]

/-- Use zero conormal outside the four actual faces. -/
def Mesh.conormal (h : H) (t : T) (i : Fin 3) : K :=
  let v := M.faces t; let m := M.normal t i
  atH v.a m.a h+atH v.b m.b h+atH v.c m.c h+atH v.d m.d h

private theorem weighted_at (xs : List H) (q : H → K) (i : H) (x : K)
    (nd : xs.Nodup) (hh : i ∈ xs) :
    tot xs (fun h => q h * atH i x h)=q i*x := by
  rw [tot_ext xs _ (atH i (q i*x))]
  · rw [tot_atH _ _ _ nd, ite_eq_left hh]
  · intro h
    by_cases e : h=i
    · subst h; simp [atH]
    · simp [atH,e,Semiring.mul_zero]

theorem Mesh.close_all (w : H → K) (t : T) (i : Fin 3) :
    tot M.hinges (fun h => w h * M.conormal h t i) =
       flux (Four.on (M.faces t) w) (M.normal t i) := by
  unfold Mesh.conormal
  rw [tot_ext M.hinges _ (fun h => (w h*atH (M.faces t).a (M.normal t i).a h+
        w h*atH (M.faces t).b (M.normal t i).b h)+
        w h*atH (M.faces t).c (M.normal t i).c h+
        w h*atH (M.faces t).d (M.normal t i).d h)]
  · simp only [tot_add, weighted_at _ _ _ _ M.hingesUnique (M.allHinges _)]
    rfl
  · intro h; grind

/-- Completing each wedge at a future-ordered cut supplies a signed normal
angle; orientation and causal branch live in the geometric construction.
Store this angle, not an independently chosen deficit. -/
structure Wedges where
  cells : List C
  cellsUnique : cells.Nodup
  hasHinge : C → H → Prop
  angle : C → H → K
  zeroOutside : ∀ c h, ¬ hasHinge c h → angle c h=0

def Wedges.defect (W : Wedges (K:=K) (H:=H) (C:=C)) (h : H) :=
  tot W.cells (fun c => W.angle c h)

def Wedges.weightedAction (W : Wedges (K:=K) (H:=H) (C:=C)) :=
  tot M.hinges (fun h => M.charge h * W.defect h)

/-- Eq. normal:regge: the branch-composed exponent parameter is exactly c ΣAε;
the matching c=2F determines coefficient from the calibrated gain. -/
theorem action_is_regge (W : Wedges (K:=K) (H:=H) (C:=C)) :
    W.weightedAction M=M.calibratedGain *
       tot M.hinges (fun h => M.registeredArea h * W.defect h) := by
  unfold Wedges.weightedAction
  rw [←tot_smul]
  apply tot_ext; intro h
  rw [M.global_ratio h]; grind

/-- Express the same exponent sum by composed individual simplex wedges. -/
theorem action_compose (W : Wedges (K:=K) (H:=H) (C:=C)) :
    W.weightedAction M =
      tot W.cells (fun c => tot M.hinges (fun h => M.charge h*W.angle c h)) := by
  unfold Wedges.weightedAction Wedges.defect
  rw [tot_ext M.hinges _ (fun h => tot W.cells (fun c => M.charge h*W.angle c h))]
  · exact tot_swap _ _ _
  · intro h; exact (tot_smul _ _ _).symm

/-- The actual angle derivatives supplied by varying the common branch.
Future/past orientation is absorbed into v. -/
structure Variation (W : Wedges (K:=K) (H:=H) (C:=C)) where
  tets : C → List T
  tetsUnique : ∀ c, (tets c).Nodup
  speed : C → T → Fin 3 → K
  angleD : C → H → K
  areaD : H → K
  cotOpp : H → K
  edge : K
  matterD : K
  signedAngleWork : ∀ c h, angleD c h =
    tot (tets c) (fun t => (M.conormal h t 0)*(speed c t 0)+
                           (M.conormal h t 1)*(speed c t 1)+
                           (M.conormal h t 2)*(speed c t 2))
  triangleAreaWork : ∀ h, 2 * areaD h=edge*cotOpp h

def Variation.defectD (W : Wedges (K:=K) (H:=H) (C:=C)) (V : Variation M W) (h : H) :=
  tot W.cells (fun c => V.angleD c h)

/-- Eq. normal:edge's missing term is proved to vanish for the same registered
mesh; it is not copied from the downstream edge equation as a premise. -/
theorem angle_work_cancels (W : Wedges (K:=K) (H:=H) (C:=C)) (V : Variation M W) :
    tot M.hinges (fun h => M.registeredArea h * Variation.defectD M W V h)=0 := by
  unfold Variation.defectD
  rw [tot_ext M.hinges _ (fun h => tot W.cells (fun c => M.registeredArea h*V.angleD c h))]
  · rw [tot_swap]
    rw [tot_ext W.cells _ (fun _ => 0)]
    · exact tot_zero _
    · intro c
      exact schlafli _ _ _ _ M.conormal (V.speed c) (V.signedAngleWork c)
        (by intro t i; rw [M.close_all]; exact M.areaClosed _ _)
  · intro h; exact (tot_smul _ _ _).symm

/-- Independent edge stationary variation implies the finite edge balance.
The stationarity input is the unexpanded action product rule, not the result. -/
theorem finite_edge_chain (W : Wedges (K:=K) (H:=H) (C:=C)) (V : Variation M W)
    (F : K) (gain : 2*F=M.calibratedGain)
    (st : M.calibratedGain * tot M.hinges (fun h =>
      V.areaD h*W.defect h+M.registeredArea h*Variation.defectD M W V h)+V.matterD=0) :
    F*V.edge*tot M.hinges (fun h => W.defect h * V.cotOpp h)+V.matterD=0 := by
  apply regge_edge_balance _ F V.edge V.matterD M.registeredArea V.areaD
    W.defect (Variation.defectD M W V) V.cotOpp
  · exact V.triangleAreaWork
  · exact angle_work_cancels _ _ _
  · rwa [gain]

end Finite
end SAQG.Sections.Gravity

namespace SAQG.Sections.Gravity
set_option linter.unusedSectionVars false
open Lean.Grind SAQG.Gravity

section Limit
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- One family of meshes sampled by histories t. No pointwise curvature is
defined by division through a dual volume. -/
structure SampledHistory where
  H : Nat → Type
  T : Nat → Type
  C : Nat → Type
  mesh : (n : Nat) → K → Mesh (K:=K) (H:=H n) (T:=T n)
  wedges : (n : Nat) → K → Wedges (K:=K) (H:=H n) (C:=C n)
  test : (n : Nat) → K → H n → K
  F : K
  fixedGain : ∀ n t, (mesh n t).calibratedGain=2*F

def SampledHistory.action (P : SampledHistory (K:=K)) (n : Nat) (t : K) : K :=
  tot (P.mesh n t).hinges (fun h => P.test n t h *
    ((P.mesh n t).charge h * (P.wedges n t).defect h))

def SampledHistory.bare (P : SampledHistory (K:=K)) (n : Nat) (t : K) : K :=
  2 * tot (P.mesh n t).hinges (fun h => P.test n t h *
    ((P.mesh n t).registeredArea h * (P.wedges n t).defect h))

theorem SampledHistory.normalize (P : SampledHistory (K:=K)) (n : Nat) (t : K) :
    P.action n t = P.F * P.bare n t := by
  classical
  unfold SampledHistory.action SampledHistory.bare
  have l : ∀ h, P.test n t h * ((P.mesh n t).charge h * (P.wedges n t).defect h) =
    (2*P.F)*(P.test n t h * ((P.mesh n t).registeredArea h * (P.wedges n t).defect h)) := by
    intro h; rw [(P.mesh n t).global_ratio h, P.fixedGain n t]; grind
  rw [tot_ext _ _ _ l, tot_smul]
  grind

variable (P : SampledHistory (K:=K))

/-- Inputs for the analytic part of §8.5, before passing either limit. The
linearized flat jump and strong test estimates are locations for further
formalization, not aliases for the continuum assertion being proved. The
partitioned flat summand is the object whose limiting relation must be verified
separately; no premise allows the unflattened action to converge by assumption. -/
structure LocalChartEstimates where
  radius : K
  radiusPos : 0<radius
  meshScale : Nat → K
  countConst : K
  countNonneg : 0≤countConst
  errorConst : K
  errorNonneg : 0≤errorConst
  flatTerm : (n : Nat) → K → K → P.H n → K
  flatLimit : K → K → K
  smoothIntegral : K → K
  flatWeak : ∀ t r, 0<r → r≤radius →
    converges (fun n => tot (P.mesh n t).hinges (flatTerm n t r)) (flatLimit t r)
  count : ∀ n t, tot (P.mesh n t).hinges (fun _ => (1:K)) * (meshScale n)^4 ≤ countConst
  nonlin : ∀ t r, 0<r → r≤radius → ∃ N : Nat, ∀ n, N≤n →
    ∀ h ∈ (P.mesh n t).hinges,
      close (errorConst*((meshScale n)^4)*(r*r))
        (2 * (P.test n t h * ((P.mesh n t).registeredArea h * (P.wedges n t).defect h)))
        (flatTerm n t r h)
  continuumError : ∀ t r, 0<r → r≤radius →
    close ((countConst*errorConst)*(r*r)) (smoothIntegral t) (flatLimit t r)

private theorem tot_sub {ι : Type} (xs : List ι) (f g : ι → K) :
    tot xs (fun i => f i-g i) = tot xs f - tot xs g := by
  induction xs with
  | nil => simp only [tot]; grind
  | cons x xs h => simp only [tot,h]; grind

/-- Eq. normal:weak quantified over the sampled one-parameter histories, from
the actual per-hinge geometric estimates. -/
theorem bare_weak (L : LocalChartEstimates P) (t : K) :
    converges (fun n => P.bare n t) (L.smoothIntegral t) := by
  apply weak_action_limit _ _ (fun n r => tot (P.mesh n t).hinges (L.flatTerm n t r))
    (L.flatLimit t) (L.countConst*L.errorConst) L.radius
  · exact OrderedRing.mul_nonneg L.countNonneg L.errorNonneg
  · exact L.radiusPos
  · exact L.flatWeak t
  · intro r hr hR
    obtain ⟨N,hN⟩ := L.nonlin t r hr hR
    refine ⟨N,?_⟩
    intro n hn
    let f := fun h => 2*(P.test n t h*((P.mesh n t).registeredArea h*(P.wedges n t).defect h))
    have bound := hinge_remainder (P.mesh n t).hinges
      (fun h => f h-L.flatTerm n t r h) L.errorConst L.countConst (L.meshScale n) r
      L.errorNonneg (L.count n t) (by
        intro h hh
        have q := hN n hn h hh
        dsimp only [close] at q ⊢
        constructor <;> grind)
    rw [tot_sub,show tot (P.mesh n t).hinges f=P.bare n t from tot_smul _ _ _] at bound
    dsimp [close] at bound ⊢
    constructor <;> grind
  · exact L.continuumError t

private theorem close_mul_nonneg (C e x y : K) (hC : 0≤C) (h : close e x y) :
    close (C*e) (C*x) (C*y) := by
  obtain ⟨h₁,h₂⟩ := h
  have u:=OrderedRing.mul_le_mul_of_nonneg_left h₁ hC
  have v:=OrderedRing.mul_le_mul_of_nonneg_left h₂ hC
  dsimp [close]; constructor <;> grind

theorem weak_calibrated_action (L : LocalChartEstimates P) (hF : 0≤P.F) (t : K) :
    converges (fun n => P.action n t) (P.F*L.smoothIntegral t) := by
  intro e he
  have hp : 0<P.F+1 := by grind
  have hi : 0<(P.F+1)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hp
  have hII:=Field.mul_inv_cancel (show P.F+1≠0 by grind)
  let d := e*(P.F+1)⁻¹
  have hd : 0<d := OrderedRing.mul_pos he hi
  have heq : (P.F+1)*d=e := by dsimp [d]; grind
  obtain ⟨N,hN⟩ := bare_weak P L t d hd
  refine ⟨N,?_⟩
  intro n hn
  have a := close_mul_nonneg P.F d _ _ hF (hN n hn)
  change close e (P.action n t) (P.F*L.smoothIntegral t)
  rw [P.normalize]
  obtain ⟨l,h⟩ := a
  dsimp [close]; constructor <;> grind

/-- Centered first difference control of the exact calibrated action; this
holds when common Taylor remainders are bounded in a fixed parameter tube. -/
def uniformFirst (f : Nat → K → K) (J : Nat → K) : Prop :=
  ∀ e : K, 0<e → ∃ r : K, 0<r ∧ ∀ d, 0<d → d≤r →
    ∀ n, close (e*(2*d)) (J n*(2*d)) (f n d-f n (-d))

theorem first_limit (f : Nat → K → K) (s : K → K) (J : Nat → K) (J₀ : K)
    (hf : ∀ t, converges (fun n => f n t) (s t))
    (uniform : uniformFirst f J) (smooth : uniformFirst (fun _ => s) (fun _ => J₀)) :
    converges J J₀ := by
  intro e he
  have he' : 0<e/4 := by grind
  obtain ⟨r,hr,hu⟩ := uniform _ he'
  obtain ⟨t,ht,hv⟩ := smooth _ he'
  obtain ⟨d, hd, hdr, hdt⟩ : ∃ d : K, 0<d ∧ d≤r ∧ d≤t := by
    by_cases h:r≤t
    · exact ⟨r,hr,by grind,h⟩
    · exact ⟨t,ht,by grind,by grind⟩
  have hp : 0<2*d := by grind
  have he'' : 0<(e/4)*(2*d) := OrderedRing.mul_pos he' hp
  obtain ⟨N,hN⟩ := hf d _ he''
  obtain ⟨M,hM⟩ := hf (-d) _ he''
  refine ⟨N+M, ?_⟩
  intro n hn
  obtain ⟨a₁,a₂⟩:=hu d hd hdr n
  obtain ⟨b₁,b₂⟩:=hN n (by omega)
  obtain ⟨c₁,c₂⟩:=hM n (by omega)
  have cc := hv d hd hdt 0
  change close ((e/4)*(2*d)) (J₀*(2*d)) (s d - s (-d)) at cc
  obtain ⟨v₁,v₂⟩:=cc
  have eq : e / 4 * (2*d) + e / 4 * (2*d) + e / 4 * (2*d) + e / 4 * (2*d) = e*(2*d) := by grind
  dsimp [close]
  constructor
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp; grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp; grind

/-- The two actual derivatives of the *same finite action* pass to the limit,
as a conditional estimate-transfer theorem. No statements about arbitrary
discrete solutions or rough/quantum meshes are made. -/
theorem smooth_variation_chain (L : LocalChartEstimates P) (hF : 0≤P.F)
    (J H : Nat → K) (J₀ H₀ : K)
    (u1 : uniformFirst P.action J) (u2 : uniformSecond P.action H)
    (s1 : uniformFirst (fun _ t => P.F*L.smoothIntegral t) (fun _ => J₀))
    (s2 : uniformSecond (fun _ t => P.F*L.smoothIntegral t) (fun _ => H₀)) :
    converges J J₀ ∧ converges H H₀ := by
  let f := fun t => P.F*L.smoothIntegral t
  have weak : ∀ t, converges (fun n => P.action n t) (f t) := weak_calibrated_action P L hF
  exact ⟨first_limit _ _ _ _ weak u1 s1, hessian_limit _ _ _ _ weak u2 s2⟩
end Limit
end SAQG.Sections.Gravity
