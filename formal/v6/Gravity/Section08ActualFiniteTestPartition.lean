import Gravity.Section08RestrictedAtlasLimit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Construct the actual compact test partition from an available
open cover. A smooth auxiliary function supported away from the
original compact set makes the finite bump denominator strictly
positive globally, without altering the partition on the test. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar
open scoped Topology BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 1750000

theorem original_compact_test_smooth_partition
    {I : Type} (U : I→Set Coord) (O : ∀ i,IsOpen (U i))
    (K : Set Coord) (hK : IsCompact K) (cover : K⊆⋃ i,U i) :
    ∃ (J : Type) (_fin : Fintype J) (i : J→I) (ρ : J→Coord→ℝ),
      (∀ j,ContDiff ℝ ∞ (ρ j) ∧ HasCompactSupport (ρ j) ∧ tsupport (ρ j)⊆U (i j)) ∧
      (∀ j x,0≤ρ j x) ∧
      (∀ x∈K,∑ j : J,ρ j x=1) := by
  classical
  have existsBump (x : K) : ∃ i : I,∃ f : Coord→ℝ,
      tsupport f⊆U i ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ Set.range f⊆Icc 0 1 ∧ f x=1 := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cover x.2)
    exact ⟨i,exists_contDiff_tsupport_subset ((O i).mem_nhds hi)⟩
  choose i f sub comp sm range one using existsBump
  have Pos (j : K) (x : Coord) : 0≤f j x := (range j (Set.mem_range_self x)).1
  have Vopen (j : K) : IsOpen {x | 0<f j x} := isOpen_lt continuous_const (sm j).continuous
  have cov : K⊆⋃ j : K,{x | 0<f j x} := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,by change 0<f ⟨x,hx⟩ x; rw [one]; norm_num⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover (fun j : K=>{x | 0<f j x}) Vopen cov
  let J := {j : K // j∈F}
  let fj := fun j : J=>f j.1
  let M := fun x=>∑ j : J,fj j x
  have M0 (x : Coord) : 0≤M x := Finset.sum_nonneg (fun j _=>Pos j.1 x)
  have MK (x : Coord) (hx : x∈K) : 0<M x := by
    obtain ⟨j,hj,h⟩ := Set.mem_iUnion₂.mp (hF hx)
    have h' : 0<fj ⟨j,hj⟩ x := h
    have H : fj ⟨j,hj⟩ x≤M x :=
      Finset.single_le_sum (f:=fun t : J=>fj t x) (fun t _=>Pos t.1 x)
        (Finset.mem_univ (⟨j,hj⟩ : J))
    exact h'.trans_le H
  obtain ⟨g,supp,gs,gr⟩ := hK.isClosed.isOpen_compl.exists_contDiff_support_eq (n:=⊤)
  let D := fun x=>M x+g x
  have g0 (x : Coord) : 0≤g x := (gr (Set.mem_range_self x)).1
  have gK (x : Coord) (hx : x∈K) : g x=0 := by
    by_contra e
    have H : x∈Function.support g := e
    rw [supp] at H
    exact H hx
  have Dpos (x : Coord) : 0<D x := by
    by_cases hx : x∈K
    · exact add_pos_of_pos_of_nonneg (MK x hx) (g0 x)
    · have gx : g x≠0 := by change x∈Function.support g; rw [supp]; exact hx
      exact add_pos_of_nonneg_of_pos (M0 x) (lt_of_le_of_ne (g0 x) gx.symm)
  have Ds : ContDiff ℝ ∞ D := (ContDiff.sum (s:=(Finset.univ : Finset J)) (fun j _=>sm j.1)).add gs
  let ρ : J→Coord→ℝ := fun j x=>fj j x/D x
  have suppSub (j : J) : tsupport (ρ j)⊆tsupport (fj j) := by
    apply closure_mono
    intro x hx
    by_contra bad
    exact hx (div_eq_zero_iff.mpr (Or.inl (not_ne_iff.mp bad)))
  refine ⟨J,inferInstance,fun j=>i j.1,ρ,
    fun j=>⟨(sm j.1).div Ds (fun x=>(Dpos x).ne'),(show IsCompact (tsupport (ρ j)) from
        (comp j.1).of_isClosed_subset isClosed_closure (suppSub j)),
      (suppSub j).trans (sub j.1)⟩,
    fun j x=>div_nonneg (Pos j.1 x) (Dpos x).le,?_⟩
  intro x hx
  unfold ρ
  rw [←Finset.sum_div]
  change M x/D x=1
  have E : M x=D x := by unfold D; rw [gK x hx,add_zero]
  rw [E,div_self (Dpos x).ne']

#print axioms original_compact_test_smooth_partition
end
end SAQG.Sections.Gravity.ReggeInterpolation
