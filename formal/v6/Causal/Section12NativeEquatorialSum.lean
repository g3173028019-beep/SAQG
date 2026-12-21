import Causal.Section12NativePolarSum
/-! Four unequal measured wedges at each equatorial hinge. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12
noncomputable section
set_option maxHeartbeats 1600000
local notation "M" => middleMetricLinear

private theorem eq_cycle_sum {V : Type*} [AddCommMonoid V] (f : Link→V) (k : Fin 3) :
    f (northEquator k)+f (otherEquator k true)+f (otherEquator k false)=f .E₁+f .E₂+f .E₃ := by
  fin_cases k <;> dsimp [northEquator,otherEquator] <;> abel

private theorem hat_reads {x y h b : ℝ} (W : x<y) (A : lineA b≠0)
    (C : ClosedBranchAt (lateralLineRegistration x y h b)) (k : Fin 3) (r : LinkData ℝ) :
    let i := northEquator k; let v := lineFirstRay h b; let F := M (v i)
    let κ := F (lineFirstDrop b northAxis)/F (v i)
    let R := hatColumn (registeredPoleGram (lateralLineRegistration x y h b)) i r
    R (otherEquator k true)+R (otherEquator k false)=equatorSum r+3*h*κ*r i ∧
    R .U=r .U-(1-h)*κ*r i ∧ R .V=r .V+(1+h)*κ*r i := by
  dsimp only
  let i := northEquator k
  let v := lineFirstRay h b
  let F := M (v i)
  let z := lineFirstDrop b northAxis
  have n : F (v i)≠0 := by
    have L := ((C.1.2 k).1).ne'
    rwa [native_tilted_first_gram W A] at L
  have E := congrArg F ((eq_cycle_sum v k).trans (actual_first_equator_relation h b))
  simp only [map_add,map_smul,smul_eq_mul] at E
  change F (v i)+F (v (otherEquator k true))+F (v (otherEquator k false)) = -3*h*F z at E
  have U : v .U=(1-h)•z := actual_first_pole_relation h b false
  have V : v .V=(-(1+h))•z := actual_first_pole_relation h b true
  have S := eq_cycle_sum r k
  change r i+r (otherEquator k true)+r (otherEquator k false)=equatorSum r at S
  have read (j : Link) : hatColumn (registeredPoleGram (lateralLineRegistration x y h b)) i r j=
      r j-F (v j)*r i/F (v i) := by
    unfold hatColumn
    rw [native_tilted_first_gram W A,native_tilted_first_gram W A,middle_metric_symm (v j) (v i)]
  let R := hatColumn (registeredPoleGram (lateralLineRegistration x y h b)) i r
  change R (otherEquator k true)+R (otherEquator k false)=equatorSum r+3*h*(F z/F (v i))*r i ∧
    R .U=r .U-(1-h)*(F z/F (v i))*r i ∧ R .V=r .V+(1+h)*(F z/F (v i))*r i
  dsimp only [R]
  rw [read _,read _,read _,read _]
  change _=equatorSum r+3*h*(F z/F (v i))*r i ∧ _=r .U-(1-h)*(F z/F (v i))*r i ∧
    _=r .V+(1+h)*(F z/F (v i))*r i
  rw [←S,U,V];simp only [map_smul,smul_eq_mul]
  constructor
  · field_simp [n];linear_combination -r i*E
  constructor <;> ring

theorem actual_four_dyad_brackets {x y h b : ℝ} (W : x<y) (A : lineA b≠0)
    (C : ClosedBranchAt (lateralLineRegistration x y h b)) (H : |h|<1)
    (k : Fin 3) (r s : LinkData ℝ) :
    let d := lateralLineRegistration x y h b
    let B := latDyadBracket d r s (northEquator k)
    let j := otherEquator k true; let l := otherEquator k false
    (B j .U/(1-h)+B j .V/(1+h))+(B l .U/(1-h)+B l .V/(1+h)) =
      equatorialCoeff h (aggregated r) (aggregated s)/2 := by
  let d := lateralLineRegistration x y h b
  let i := northEquator k; let j := otherEquator k true; let l := otherEquator k false
  let u := lineFirstRay h b i; let κ := M u (lineFirstDrop b northAxis)/M u u
  let v := fun z => bothDrop h b i (lineShifted h z)
  let z := bothDrop h b i northAxis
  let R := hatColumn (registeredPoleGram d) i r; let S := hatColumn (registeredPoleGram d) i s
  let T := registeredStarGram d i
  have q := (C.1.2 k).1.ne'
  have n := q
  rw [native_tilted_first_gram W A] at n
  have V (j l : Link) : T j l=M (v j) (v l) := native_tilted_second_gram (h:=h) W A i j l q
  have e := native_shifted_ray_sums h b i
  have U : v .U=(1-h)•z := e.2.1
  have N : v .V=(-(1+h))•z := e.2.2
  have C₀ : v i=0 := by
    change rayDrop (M u) u u=0
    exact rayDrop_kills (M u) u n
  have Z := (eq_cycle_sum v k).trans e.1
  change v i+v j+v l=(-3*h)•z at Z
  rw [C₀,zero_add] at Z
  have J := congrArg (M z) Z
  simp only [map_add,map_smul,smul_eq_mul] at J
  rw [middle_metric_symm z (v j),middle_metric_symm z (v l)] at J
  have a : T .U .U=(1-h)^2*(M z z) := by rw [V,U];simp [pow_two,mul_assoc]
  have b' : T .V .V=(1+h)^2*(M z z) := by rw [V,N];simp [pow_two,mul_assoc];ring
  have au (m) : T m .U=(1-h)*(M (v m) z) := by rw [V,U,map_smul,smul_eq_mul]
  have bu (m) : T m .V= -(1+h)*(M (v m) z) := by rw [V,N,map_smul,smul_eq_mul]
  obtain ⟨lo,hi⟩ := abs_lt.mp H
  have hd : 1-h≠0 := by linarith only [hi]
  have hf : 1+h≠0 := by linarith only [lo]
  have hn : 0<T .U .U := ((C.1.2 k).2 true false).2.1
  rw [a] at hn
  have mz : M z z≠0 := by intro Q;rw [Q,mul_zero] at hn;exact (lt_irrefl 0 hn)
  have P := four_angular_brackets (R j) (R l) (S j) (S l) (R .U) (R .V) (S .U) (S .V)
    (1-h) (1+h) (T j j) (T l l) (M z z) (M (v j) z) (M (v l) z) h hd hf mz J
  have rr := hat_reads W A C k r
  have ss := hat_reads W A C k s
  change R j+R l=equatorSum r+3*h*κ*r i ∧ R .U=_ ∧ R .V=_ at rr
  change S j+S l=equatorSum s+3*h*κ*s i ∧ S .U=_ ∧ S .V=_ at ss
  have BU (m : Link) : latDyadBracket d r s i m .U=
      wedgeBracket (R m) (R .U) (S m) (S .U) (T m m) ((1-h)^2*M z z) ((1-h)*M (v m) z) := by
    change wedgeBracket _ _ _ _ (T m m) (T .U .U) (T m .U)=_
    rw [a,au]
  have BV (m : Link) : latDyadBracket d r s i m .V=
      wedgeBracket (R m) (R .V) (S m) (S .V) (T m m) ((1+h)^2*M z z) ((-(1+h))*M (v m) z) := by
    change wedgeBracket _ _ _ _ (T m m) (T .V .V) (T m .V)=_
    rw [b',bu]
  change (latDyadBracket d r s i j .U/(1-h)+latDyadBracket d r s i j .V/(1+h))+
      (latDyadBracket d r s i l .U/(1-h)+latDyadBracket d r s i l .V/(1+h))=_
  rw [BU j,BV j,BU l,BV l,P,rr.1,ss.1,rr.2.1,rr.2.2,ss.2.1,ss.2.2]
  change _/2=(_)/2
  congr 1
  exact projected_equatorial_sum (equatorSum r) (equatorSum s) (r i) (s i)
    (r .U) (r .V) (s .U) (s .V) _ _ h κ hd hf

#print axioms actual_four_dyad_brackets
end
end SAQG.Causal.FacetTransport
