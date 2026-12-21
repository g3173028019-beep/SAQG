import Causal.ActualChronologicalRegistration

/-! Uniform geometric source margins for the same nonsymmetric tilt on
the entire compact height range [1,3]. This concerns actual spacelike
cut facets and normalized internal planes, not spectral convergence of
the stationary action at unverified continuous heights. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.FixedFacet
noncomputable section
set_option maxHeartbeats 3500000

def uniformCapLink (s : Bool×Fin 3) (i : Fin 3) : Link :=
  if i=0 then starPole (!s.1) else
  if i=1 then northEquator (s.2+1) else northEquator (s.2+2)

def uniformCapVector {K : Type*} [Field K] (p : K) (s : Bool×Fin 3) (i : Fin 3) : K×K×K×K :=
  let v := obliqueReferencePoint K (.shell (uniformCapLink s i))
  (-p,v.2.1,v.2.2.1,v.2.2.2)

def uniformCapEntry {K : Type*} [Field K] (p : K) (s : Bool×Fin 3) (i j : Fin 3) : K :=
  referenceMetric (uniformCapVector p s i) (uniformCapVector p s j)

def leadingSpatialMinor {K : Type*} [Field K] (g : Fin 3→Fin 3→K) (k : Fin 3) : K :=
  if k=0 then g 0 0 else if k=1 then g 0 0*g 1 1-(g 0 1)^2 else
    g 0 0*g 1 1*g 2 2+2*g 0 1*g 0 2*g 1 2-g 0 0*(g 1 2)^2-g 1 1*(g 0 2)^2-g 2 2*(g 0 1)^2

def capMinorAt {K : Type*} [Field K] (p : K) (s : Bool×Fin 3) (k : Fin 3) : K :=
  leadingSpatialMinor (uniformCapEntry p s) k

def capMinorC0 (s : Bool×Fin 3) (k : Fin 3) : ℚ := capMinorAt 0 s k
def capMinorC1 (s : Bool×Fin 3) (k : Fin 3) : ℚ := (capMinorAt 1 s k-capMinorAt (-1) s k)/2
def capMinorC2 (s : Bool×Fin 3) (k : Fin 3) : ℚ := (capMinorAt 1 s k+capMinorAt (-1) s k-2*capMinorC0 s k)/2

def capMinorLowerRat (s : Bool×Fin 3) (k : Fin 3) : ℚ :=
  capMinorC0 s k+min (capMinorC1 s k) (3*capMinorC1 s k)+min (capMinorC2 s k) (9*capMinorC2 s k)

theorem exact_cap_minor_lower_table :
    ∀ (s : Bool×Fin 3) (k : Fin 3), 2/5≤capMinorLowerRat s k := by
  decide +kernel

theorem uniform_actual_cap_minor_is_quadratic (s : Bool×Fin 3) (k : Fin 3) (p : ℝ) :
    capMinorAt p s k=(capMinorC0 s k:ℝ)+(capMinorC1 s k:ℝ)*p+(capMinorC2 s k:ℝ)*p^2 := by
  rcases s with ⟨b,i⟩
  cases b <;> fin_cases i <;> fin_cases k <;>
    norm_num [capMinorAt,leadingSpatialMinor,capMinorC0,capMinorC1,capMinorC2,uniformCapEntry,
      uniformCapVector,uniformCapLink,starPole,northEquator,obliqueReferencePoint,referenceMetric,
      referenceAlpha,obliqueEuclidean,referenceTiltForm] <;> ring

private theorem min_endpoint_mul_lower (a x y : ℝ) (h₁ : 1≤x) (h₂ : x≤y) :
    min a (y*a)≤a*x := by
  by_cases n : 0≤a
  · exact (min_le_left _ _).trans (by simpa using mul_le_mul_of_nonneg_left h₁ n)
  · exact (min_le_right _ _).trans
      (by simpa only [mul_comm y a] using mul_le_mul_of_nonpos_left h₂ (le_of_not_ge n))

theorem uniform_actual_cap_minor_bound (s : Bool×Fin 3) (k : Fin 3) {p : ℝ}
    (h₁ : 1≤p) (h₃ : p≤3) : 2/5≤capMinorAt p s k := by
  have p1 : 1≤p^2 := by nlinarith
  have p9 : p^2≤9 := by nlinarith
  have A := min_endpoint_mul_lower (capMinorC1 s k:ℝ) p 3 h₁ h₃
  have B := min_endpoint_mul_lower (capMinorC2 s k:ℝ) (p^2) 9 p1 p9
  have C : (((2/5 : ℚ):ℝ))≤(capMinorLowerRat s k:ℝ) :=
    Rat.cast_le.2 (exact_cap_minor_lower_table s k)
  unfold capMinorLowerRat at C
  push_cast [Rat.cast_min] at C
  rw [uniform_actual_cap_minor_is_quadratic]
  linarith

def spatialFromSymmetricEntries (g : Fin 3→Fin 3→ℝ) : SpatialGram :=
  ⟨g 0 0,g 0 1,g 0 2,g 1 1,g 1 2,g 2 2⟩

theorem strict_spatial_from_actual_leading_minors (g : Fin 3→Fin 3→ℝ)
    (H0 : 0<leadingSpatialMinor g 0) (H1 : 0<leadingSpatialMinor g 1) (H2 : 0<leadingSpatialMinor g 2) :
    (spatialFromSymmetricEntries g).Strict := by
  let G := spatialFromSymmetricEntries g
  have a : 0<G.g00 := H0
  have b2 : G.b^2=G.g01^2/G.g00 := by
    rw [SpatialGram.b,SpatialGram.a,div_pow,Real.sq_sqrt a.le]
  have d2 : G.d^2=G.g02^2/G.g00 := by
    rw [SpatialGram.d,SpatialGram.a,div_pow,Real.sq_sqrt a.le]
  have bd : G.b*G.d=G.g01*G.g02/G.g00 := by
    rw [SpatialGram.b,SpatialGram.d,SpatialGram.a,div_mul_div_comm,←pow_two,Real.sq_sqrt a.le]
  have m₁ : 0<G.g00*G.g11-G.g01^2 := by simpa [leadingSpatialMinor,spatialFromSymmetricEntries,G] using H1
  have e₁ : G.pivot1=(G.g00*G.g11-G.g01^2)/G.g00 := by
    rw [SpatialGram.pivot1,b2]
    field_simp [a.ne']
  have p1 : 0<G.pivot1 := by rw [e₁]; exact div_pos m₁ a
  have e2 : G.e^2=(G.g12-G.g01*G.g02/G.g00)^2/G.pivot1 := by
    rw [SpatialGram.e,bd,div_pow,SpatialGram.c,Real.sq_sqrt p1.le]
  have e₃ : G.pivot2=leadingSpatialMinor g 2/(G.g00*G.g11-G.g01^2) := by
    rw [SpatialGram.pivot2,d2,e2,e₁]
    have A0 : g 0 0≠0 := a.ne'
    have A1 : g 0 0*g 1 1-g 0 1^2≠0 := m₁.ne'
    norm_num [leadingSpatialMinor,spatialFromSymmetricEntries,G]
    field_simp [A0,A1]
    ring
  exact ⟨a,p1,by rw [e₃]; exact div_pos H2 m₁⟩

def actualUniformCapSpatial (s : Bool×Fin 3) (p : ℝ) : SpatialGram :=
  spatialFromSymmetricEntries (uniformCapEntry p s)

theorem actual_uniform_cap_spacelike (s : Bool×Fin 3) {p : ℝ} (h₁ : 1≤p) (h₃ : p≤3) :
    (actualUniformCapSpatial s p).Strict :=
  strict_spatial_from_actual_leading_minors _ (lt_of_lt_of_le (by norm_num) (uniform_actual_cap_minor_bound s 0 h₁ h₃))
    (lt_of_lt_of_le (by norm_num) (uniform_actual_cap_minor_bound s 1 h₁ h₃))
    (lt_of_lt_of_le (by norm_num) (uniform_actual_cap_minor_bound s 2 h₁ h₃))

def internalPlaneBasis {K : Type*} [Field K] (e : ShellEdge) (i : Fin 3) : K×K×K×K :=
  if i=0 then (1,0,0,0) else
    obliqueReferencePoint K (.shell (if i=1 then e.first else e.second))

def internalPlaneEntry {K : Type*} [Field K] (e : ShellEdge) (i j : Fin 3) : K :=
  referenceMetric (internalPlaneBasis e i) (internalPlaneBasis e j)

theorem exact_uniform_normalized_internal_minor :
    ∀ (e : ShellEdge) (k : Fin 3), 1/100000≤leadingSpatialMinor (internalPlaneEntry (K:=ℚ) e) k := by
  decide +kernel

private theorem internal_minor_cast (e : ShellEdge) (k : Fin 3) :
    leadingSpatialMinor (internalPlaneEntry (K:=ℝ) e) k =
      ((leadingSpatialMinor (internalPlaneEntry (K:=ℚ) e) k:ℚ):ℝ) := by
  cases e <;> rename_i n <;> fin_cases n <;> fin_cases k <;>
    norm_num [leadingSpatialMinor,internalPlaneEntry,internalPlaneBasis,ShellEdge.first,ShellEdge.second,
      equatorialVertex,obliqueReferencePoint,referenceMetric,referenceAlpha,obliqueEuclidean,referenceTiltForm]

theorem actual_uniform_internal_plane_spacelike (e : ShellEdge) :
    (spatialFromSymmetricEntries (internalPlaneEntry (K:=ℝ) e)).Strict := by
  apply strict_spatial_from_actual_leading_minors
  all_goals
    rw [internal_minor_cast]
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℚ)<1/100000)
      (exact_uniform_normalized_internal_minor e _)

/-- From the actual two-tip facet basis to its fixed normalized plane.
Shrinking y−x never changes its spacelike span until the tips coincide. -/
def internalFacetCoordinates (x y : ℝ) (v : ℝ×ℝ×ℝ) : ℝ×ℝ×ℝ :=
  ((y-x)*v.1-x*(v.2.1+v.2.2),v.2.1,v.2.2)

theorem actual_thin_facet_coordinates_nondegenerate {x y : ℝ} (H : x<y) :
    Function.Injective (internalFacetCoordinates x y) := by
  intro u v E
  have E2 := congrArg (fun r : ℝ×ℝ×ℝ => r.2) E
  change u.2=v.2 at E2
  have E1 := congrArg (fun r : ℝ×ℝ×ℝ => r.1) E
  change (y-x)*u.1-x*(u.2.1+u.2.2)=(y-x)*v.1-x*(v.2.1+v.2.2) at E1
  rw [E2] at E1
  have H1 : (y-x)*u.1=(y-x)*v.1 := by linarith
  exact Prod.ext (mul_left_cancel₀ (sub_pos.2 H).ne' H1) E2

def actualUniformHeightPartition (n : ℕ) (i : Fin (n+1)) : ℝ :=
  1+2*(i.val:ℝ)/(n:ℝ)

theorem actual_uniform_height_partition_window (n : ℕ) (hn : 0<n) (i : Fin (n+1)) :
    1≤actualUniformHeightPartition n i ∧ actualUniformHeightPartition n i≤3 := by
  have N : 0<(n:ℝ) := by exact_mod_cast hn
  have E : (i.val:ℝ)≤(n:ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have Z : 0≤(i.val:ℝ) := by positivity
  unfold actualUniformHeightPartition
  constructor
  · have := div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) Z) N.le
    linarith
  · have A : 2*(i.val:ℝ)/(n:ℝ)≤2 := (div_le_iff₀ N).2 (by linarith)
    linarith

theorem actual_uniform_height_partition_gap (n : ℕ) (hn : 0<n) (i : Fin n) :
    actualUniformHeightPartition n i.succ-actualUniformHeightPartition n i.castSucc=2/(n:ℝ) := by
  unfold actualUniformHeightPartition
  simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  have N : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp [N]
  ring

/-- Genuinely arbitrarily fine source cap partitions. The uniform bounds
are for actual facets / normalized planes, not the unrescaled simplex
four-volume or the limit of unverified transfer coefficients. -/
theorem actual_arbitrarily_fine_uniform_cut_facets (ε : ℝ) (hε : 0<ε) :
    ∃ n : ℕ, 0<n ∧ 2/(n:ℝ)<ε ∧
      (∀ i : Fin (n+1), ∀ s : Bool×Fin 3,
        (actualUniformCapSpatial s (actualUniformHeightPartition n i)).Strict) ∧
      (∀ i : Fin n,
        Function.Injective (internalFacetCoordinates (actualUniformHeightPartition n i.castSucc)
          (actualUniformHeightPartition n i.succ))) := by
  obtain ⟨n, h⟩ := exists_nat_gt ((2:ℝ)/ε)
  have P : 0<(n:ℝ) := (div_pos (by norm_num : (0:ℝ)<2) hε).trans h
  have N : 0<n := by exact_mod_cast P
  have S : 2/(n:ℝ)<ε := (div_lt_iff₀ P).2 (by
    have H := (div_lt_iff₀ hε).1 h
    simpa only [mul_comm] using H)
  refine ⟨n,N,S,?_,?_⟩
  · intro i s
    obtain ⟨A,B⟩ := actual_uniform_height_partition_window n N i
    exact actual_uniform_cap_spacelike s A B
  · intro i
    apply actual_thin_facet_coordinates_nondegenerate
    apply sub_pos.1
    rw [actual_uniform_height_partition_gap n N i]
    exact div_pos (by norm_num) P

#print axioms uniform_actual_cap_minor_bound
#print axioms actual_uniform_cap_spacelike
#print axioms actual_uniform_internal_plane_spacelike
#print axioms actual_thin_facet_coordinates_nondegenerate
#print axioms actual_arbitrarily_fine_uniform_cut_facets
end
end SAQG.Causal.FacetTransport
