import Gravity.Section09HamiltonSplitInverse

/-! Joint tame finite patch assembly on the same physical eleven
rows. Fixed smooth multiplication by a given partition member is
the order-zero compact-base tame operator; finite summation and the
passage from local tame families to the global split family are
checked below, not external assumptions of the conclusion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Filter
open scoped Topology BigOperators
namespace SAQG.Sections.Gravity.Hamilton09

section Sum
variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
  [AddCommGroup B] [Module ℝ B] [TopologicalSpace B] [IsTopologicalAddGroup B]

omit [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] in
private theorem directionGrade_mono (p : ℕ→A→ℝ) (hm : ∀ a,Monotone (fun n=>p n a))
    (j : ℕ) (z : A×(Fin j→A)) : Monotone (fun n=>directionGrade p j n z) := by
  intro a b hab
  exact add_le_add (hm z.1 hab) (Finset.sum_le_sum (fun i _=>hm (z.2 i) hab))

omit [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] in
private theorem directionGrade_nonneg (p : ℕ→A→ℝ) (nn : ∀ n a,0≤p n a)
    (j n : ℕ) (z : A×(Fin j→A)) : 0≤directionGrade p j n z :=
  add_nonneg (nn n z.1) (Finset.sum_nonneg (fun i _=>nn n (z.2 i)))

theorem smoothTameOn_actual_sum_pair (p : ℕ→A→ℝ) (q : ℕ→Seminorm ℝ B)
    (pm : ∀ a,Monotone (fun n=>p n a)) (U : Set A) {f g : A→B}
    (F : SmoothTameOn p (fun n=>q n) U f) (G : SmoothTameOn p (fun n=>q n) U g) :
    SmoothTameOn p (fun n=>q n) U (fun z=>f z+g z) := by
  obtain ⟨J,j0,jc,jd,jt⟩ := F
  obtain ⟨K,k0,kc,kd,kt⟩ := G
  refine ⟨fun m x v=>J m x v+K m x v,?_,?_,?_,?_⟩
  · intro x hx v; exact congrArg₂ (·+·) (j0 x hx v) (k0 x hx v)
  · exact fun m=>(jc m).add (kc m)
  · intro m x hx v w
    refine ((jd m x hx v w).add (kd m x hx v w)).congr'
      (Filter.Eventually.of_forall (fun t=>?_))
    simp only [←smul_add]
    congr 1
    abel
  · intro m a ha
    obtain ⟨V,oV,aV,UV,b,d,H⟩ := jt m a ha
    obtain ⟨W,oW,aW,UW,b',d',H'⟩ := kt m a ha
    refine ⟨V∩W,oV.inter oW,⟨aV,aW⟩,fun z hz=>UV hz.1,max b b',max d d',?_⟩
    intro n hn
    obtain ⟨C,Cpos,Ce⟩ := H n ((le_max_left _ _).trans hn)
    obtain ⟨C',C'pos,Ce'⟩ := H' n ((le_max_right _ _).trans hn)
    refine ⟨C+C',add_pos Cpos C'pos,?_⟩
    intro z hz
    let Q := directionGrade p m (n+max d d') z
    have E : directionGrade p m (n+d) z ≤ Q :=
      directionGrade_mono p pm m z (Nat.add_le_add_left (le_max_left _ _) _)
    have E' : directionGrade p m (n+d') z ≤ Q :=
      directionGrade_mono p pm m z (Nat.add_le_add_left (le_max_right _ _) _)
    calc
      q n (J m z.1 z.2+K m z.1 z.2) ≤ q n (J m z.1 z.2)+q n (K m z.1 z.2) :=
        map_add_le_add _ _ _
      _ ≤ C*(1+directionGrade p m (n+d) z)+C'*(1+directionGrade p m (n+d') z) :=
        add_le_add (Ce z hz.1) (Ce' z hz.2)
      _ ≤ C*(1+Q)+C'*(1+Q) := add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) E) Cpos.le)
        (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) E') C'pos.le)
      _ = (C+C')*(1+Q) := by ring

omit [IsTopologicalAddGroup B] in
private theorem smoothTameOn_actual_zero (p : ℕ→A→ℝ) (q : ℕ→Seminorm ℝ B)
    (pn : ∀ n a,0≤p n a) (U : Set A) (oU : IsOpen U) :
    SmoothTameOn p (fun n=>q n) U (fun _=>(0:B)) := by
  refine ⟨fun _ _ _=>0,fun _ _ _=>rfl,fun _=>continuousOn_const,?_,?_⟩
  · intro m x hx v w
    simpa only [sub_self,smul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(0:B)) (𝓝[≠] (0:ℝ)) (𝓝 0))
  · intro m a ha
    refine ⟨U×ˢ univ,oU.prod isOpen_univ,ha,subset_rfl,0,0,fun n _=>⟨1,zero_lt_one,?_⟩⟩
    intro z hz
    simpa only [map_zero,one_mul,Nat.add_zero] using
      add_nonneg zero_le_one (directionGrade_nonneg p pn m n z)

theorem smoothTameOn_actual_finite_sum {ι : Type*}
    (p : ℕ→A→ℝ) (q : ℕ→Seminorm ℝ B)
    (pm : ∀ a,Monotone (fun n=>p n a)) (pn : ∀ n a,0≤p n a)
    (U : Set A) (oU : IsOpen U) (s : Finset ι) (f : ι→A→B)
    (h : ∀ i∈s,SmoothTameOn p (fun n=>q n) U (f i)) :
    SmoothTameOn p (fun n=>q n) U (fun z=>∑ i∈s,f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smoothTameOn_actual_zero p q pn U oU
  | @insert i s hi ih =>
    have a := h i (Finset.mem_insert_self _ _)
    have b := ih (fun k hk=>h k (Finset.mem_insert_of_mem hk))
    simpa only [Finset.sum_insert hi] using smoothTameOn_actual_sum_pair p q pm U a b
end Sum

section Actual
variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

/-- Cited standard tame calculus on the same section space, specialized
to a fixed smooth zero-order multiplication on the request slot
of a product. The operator itself is the actual linear map above. -/
def StandardFixedElevenTargetMultiplication (p : TameFrechetGrade E) (T : PhysicalTarget F) : Prop :=
  ∀ (U : Set E) (w : PhysicalTargetWeight),IsOpen U→
    SmoothTameOn (productGrade (fun n=>p.seminorms n) T.grade)
      (productGrade (fun n=>p.seminorms n) T.grade) (U ×ˢ univ)
      (fun z : E×F=>(z.1,physicalTargetMultiplier T w z.2))

theorem original_Hamilton_eleven_split_family_jointly_tame {n : ℕ}
    (p : TameFrechetGrade E) (T : PhysicalTarget F)
    (U : Set E) (oU : IsOpen U)
    (weight : Fin n→PhysicalTargetWeight) (localR : Fin n→E→F→ₗ[ℝ]E)
    (exterior : E→F→ₗ[ℝ]E)
    (multiply : StandardFixedElevenTargetMultiplication p T)
    (compose : StandardTameChain (productGrade (fun k=>p.seminorms k) T.grade)
      (productGrade (fun k=>p.seminorms k) T.grade) (fun k=>p.seminorms k))
    (preparedLocal : ∀ i,SmoothTameOn (productGrade (fun k=>p.seminorms k) T.grade)
      (fun k=>p.seminorms k) (U ×ˢ univ) (fun z : E×F=>localR i z.1 z.2))
    (preparedExterior : SmoothTameOn (productGrade (fun k=>p.seminorms k) T.grade)
      (fun k=>p.seminorms k) (U ×ˢ univ) (fun z : E×F=>exterior z.1 z.2)) :
    SmoothTameOn (productGrade (fun k=>p.seminorms k) T.grade)
      (fun k=>p.seminorms k) (U ×ˢ univ)
      (fun z : E×F=>physicalSplitInverse T weight localR exterior z.1 z.2) := by
  let : IsTopologicalAddGroup E := p.topologicalAdd
  let V : Set (E×F) := U ×ˢ univ
  let P := productGrade (fun k=>p.seminorms k) T.grade
  let Q := fun (j : Fin n) (z : E×F)=>localR j z.1 (physicalTargetMultiplier T (weight j) z.2)
  have oV : IsOpen V := oU.prod isOpen_univ
  have pm : ∀ z,Monotone (fun n=>P n z) := by
    intro z a b hab
    exact add_le_add (p.increasing hab z.1) (T.graded.increasing hab z.2)
  have pn : ∀ n z,0≤P n z :=
    fun n z=>add_nonneg (apply_nonneg (p.seminorms n) z.1) (apply_nonneg (T.graded.seminorms n) z.2)
  have qT : ∀ j,SmoothTameOn P (fun k=>p.seminorms k) V (Q j) := by
    intro j
    exact compose V V (fun z : E×F=>(z.1,physicalTargetMultiplier T (weight j) z.2))
      (fun z : E×F=>localR j z.1 z.2) oV oV (fun z hz=>⟨hz.1,mem_univ _⟩)
      (multiply U (weight j) oU) (preparedLocal j)
  have sT : SmoothTameOn P (fun k=>p.seminorms k) V (fun z=>∑ j,Q j z) :=
    smoothTameOn_actual_finite_sum P p.seminorms pm pn V oV Finset.univ Q (fun j _=>qT j)
  have rT := smoothTameOn_actual_sum_pair P p.seminorms pm V preparedExterior sT
  simpa only [physicalSplitInverse,LinearMap.add_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,Q] using rT
end Actual
#print axioms smoothTameOn_actual_finite_sum
#print axioms original_Hamilton_eleven_split_family_jointly_tame
end SAQG.Sections.Gravity.Hamilton09

