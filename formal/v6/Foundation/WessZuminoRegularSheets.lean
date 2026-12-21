import Foundation.WessZuminoRegularValue

/-! Finite evenly covered local target neighborhood over an actual
regular value of a compact source region. Local signs and all branches
are obtained from inverse calculus and compactness; no abstract
degree or covering assumption is supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

def wzRegularPreimage (f : Real3 → Real3) (K : Set Real3) (y : Real3) : Set Real3 :=
  {x ∈ K | f x = y}

theorem wzRegularCompact_exactSheets (f : Real3 → Real3) (D K : Set Real3) (hD : IsOpen D)
    (hKD : K ⊆ D) (hK : IsCompact K) (hf : ContDiffOn ℝ 1 f D) (y : Real3)
    (O : Set Real3) (hO : IsOpen O) (hyO : y ∈ O)
    (hreg : ∀ x ∈ K, f x = y → x ∈ interior K ∧ (fderiv ℝ f x).det ≠ 0) :
    (wzRegularPreimage f K y).Finite ∧
    ∃ B : Set Real3, IsOpen B ∧ y ∈ B ∧ B ⊆ O ∧
      ∃ S : wzRegularPreimage f K y → Set Real3,
        ∃ ε : wzRegularPreimage f K y → ℤ,
          (∀ a, IsOpen (S a) ∧ a.val ∈ S a ∧ S a ⊆ interior K ∧
            InjOn f (S a) ∧ f '' S a = B ∧ (ε a = 1 ∨ ε a = -1) ∧
            (∀ x ∈ S a, (fderiv ℝ f x).det = (ε a : ℝ)*|(fderiv ℝ f x).det|)) ∧
          Pairwise (fun a b => Disjoint (S a) (S b)) ∧
          K ∩ f ⁻¹' B = ⋃ a, S a := by
  classical
  let P := wzRegularPreimage f K y
  have hPc : IsCompact P := hK.of_isClosed_subset
    ((hf.continuousOn.mono hKD).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
    (fun _ hx => hx.1)
  have hr (a : P) : a.val ∈ interior K ∧ (fderiv ℝ f a.val).det ≠ 0 :=
    hreg a.val a.property.1 a.property.2
  have hAt (x : Real3) (hx : x ∈ K) : ContDiffAt ℝ 1 f x :=
    hf.contDiffAt (hD.mem_nhds (hKD hx))
  have hP : P.Finite := wzRegularFiber_finite_of_compact f P hPc y
    (fun _ hx => hx.2) (fun x hx => ⟨hAt x hx.1,(hreg x hx.1 hx.2).2⟩)
  letI : Fintype P := hP.fintype
  obtain ⟨W,hWopen,hWdisj⟩ := hP.t2_separation
  have he (a : P) : ∃ e : OpenPartialHomeomorph Real3 Real3,
      (e : Real3 → Real3) = f ∧ a.val ∈ e.source ∧ f a.val ∈ e.target :=
    wzRegularLocalInverse f a.val (hAt a.val a.property.1) (hr a).2
  choose e he using he
  let ε (a : P) : ℤ := if 0 < (fderiv ℝ f a.val).det then 1 else -1
  let det (x : Real3) := (fderiv ℝ f x).det
  have hdet : ContinuousOn det D := ContinuousLinearMap.continuous_det.comp_continuousOn
    (hf.fderiv_of_isOpen (m := 0) hD (by decide)).continuousOn
  let T (a : P) := D ∩ (fun x => (ε a : ℝ)*det x) ⁻¹' Ioi 0
  have hT (a : P) : IsOpen (T a) :=
    (continuousOn_const.mul hdet).isOpen_inter_preimage hD isOpen_Ioi
  have hTa (a : P) : a.val ∈ T a := by
    refine ⟨hKD a.property.1,?_⟩
    change 0 < (ε a : ℝ)*(fderiv ℝ f a.val).det
    by_cases hh : 0 < (fderiv ℝ f a.val).det
    · simpa [ε,hh] using hh
    · have hneg : (fderiv ℝ f a.val).det < 0 :=
        lt_of_le_of_ne (le_of_not_gt hh) (hr a).2
      simpa [ε,hh] using hneg
  let V (a : P) := W a.val ∩ (e a).source ∩ interior K ∩ T a
  have hV (a : P) : IsOpen (V a) :=
    ((((hWopen a.val).2.inter (e a).open_source).inter isOpen_interior).inter (hT a))
  have hVa (a : P) : a.val ∈ V a := ⟨⟨⟨(hWopen a.val).1,(he a).2.1⟩,(hr a).1⟩,hTa a⟩
  have hVsrc (a : P) : V a ⊆ (e a).source := fun _ h => h.1.1.2
  have hVint (a : P) : V a ⊆ interior K := fun _ h => h.1.2
  have hVD (a : P) : V a ⊆ D := (hVint a).trans (interior_subset.trans hKD)
  have hVimage (a : P) : IsOpen (f '' V a) := by
    rw [← (he a).1]
    exact (e a).isOpen_image_of_subset_source (hV a) (hVsrc a)
  let R := K \ ⋃ a, V a
  have hRc : IsCompact R := hK.diff (isOpen_iUnion hV)
  have hRclosed : IsClosed (f '' R) :=
    (hRc.image_of_continuousOn (hf.continuousOn.mono (sdiff_subset.trans hKD))).isClosed
  let B := O ∩ ((⋂ a, f '' V a) \ (f '' R))
  have hB : IsOpen B := hO.inter ((isOpen_iInter_of_finite hVimage).sdiff hRclosed)
  have hy : y ∈ B := by
    refine ⟨hyO,mem_iInter.2 (fun a => ⟨a.val,hVa a,a.property.2⟩),?_⟩
    rintro ⟨x,hx,hxy⟩
    let a : P := ⟨x,hx.1,hxy⟩
    exact hx.2 (mem_iUnion_of_mem a (hVa a))
  let S (a : P) := V a ∩ f ⁻¹' B
  refine ⟨hP,B,hB,hy,inter_subset_left,S,ε,?_,?_,?_⟩
  · intro a
    refine ⟨(hf.continuousOn.mono (hVD a)).isOpen_inter_preimage (hV a) hB,
      ⟨hVa a,by simpa only [mem_preimage,a.property.2] using hy⟩,
      inter_subset_left.trans (hVint a),?_,?_,?_,?_⟩
    · rw [← (he a).1]
      exact (e a).injOn.mono (inter_subset_left.trans (hVsrc a))
    · ext z
      constructor
      · rintro ⟨_, ⟨_, h⟩, rfl⟩
        exact h
      · intro hz
        obtain ⟨x,hx,rfl⟩ := mem_iInter.mp hz.2.1 a
        exact ⟨x,⟨hx,hz⟩,rfl⟩
    · by_cases h : 0 < det a.val <;> simp [ε,det,h]
    · intro x hx
      have hsg : 0 < (ε a : ℝ)*det x := hx.1.2.2
      change det x = (ε a : ℝ)*|det x|
      by_cases hp : 0 < det a.val
      · have hp' : 0 < det x := by simpa [ε,det,hp] using hsg
        simp [ε,det,hp,abs_of_pos hp']
      · have hn' : det x < 0 := by simpa [ε,det,hp] using hsg
        simp [ε,det,hp,abs_of_neg hn']
  · intro a b hab
    exact (hWdisj a.property b.property (fun h => hab (Subtype.ext h))).mono
      (fun _ h => h.1.1.1.1) (fun _ h => h.1.1.1.1)
  · ext x
    constructor
    · intro hx
      have hxV : x ∈ ⋃ a, V a := by
        by_contra hn
        exact hx.2.2.2 ⟨x,⟨hx.1,hn⟩,rfl⟩
      obtain ⟨a,ha⟩ := mem_iUnion.mp hxV
      exact mem_iUnion_of_mem a ⟨ha,hx.2⟩
    · intro hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      exact ⟨interior_subset ((hVint a) ha.1),ha.2⟩

end SAQG.Foundation.WessZumino
