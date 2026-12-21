import CommonControl
import LocalCloudSameRing9

/- The joint parameter and physical slice are compared on the physical
   ring. No off-slice equality of normal or connection fields is used. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option maxRecDepth 2400
set_option autoImplicit false

open ParameterCircle Metric Moving9 Moving9.Site
open SAQG.Sections.Gravity.Smooth9.RingMask SAQG.Sections.Gravity.Hamilton09
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
open scoped ContDiff
set_option synthInstance.maxSize 1024


open SAQG.Sections.Gravity.MaterialCurl
set_option maxRecDepth 1200
attribute [local irreducible] Matrix.det movingLaboratory movingU movingInv movingActualMark
  profileOuterGram profileOuterNine correctionProfileCOuter actualMaterialDensityOmega
  actualMaterialRaisedSymbols actualMaterialGramArray actualMaterialNineNormalMatrix actualMaterialMissingArray
  correctionProfileDensityOuter correctionProfileCurlOuter
  Site.gram Site.C Site.nine Site.Γ

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
def j2 (L : Site H) := actualCorrectionDirectionalJet L.d 2 (fun x=>(L.X x,L.R x))
def good (L : Site H) (x : H) : Prop :=
  ContDiffAt ℝ ∞ L.X x ∧ ContDiffAt ℝ ∞ L.R x ∧ L.X x∈exactAnalyticReferenceTarget L.p

theorem core_at (L : Site H) (q : H) (h : ∀ᶠ x in 𝓝 q, good L x) :
    profileTargetBase (j2 L q)=L.X q ∧ profileOuterGram L.p (j2 L q)=L.gram q ∧
    profileOuterNine L.p (j2 L q)=L.nine q ∧ correctionProfileCOuter L.p (j2 L q)=L.C q := by
  obtain ⟨O,sub,op,mem⟩:=_root_.mem_nhds_iff.mp h
  unfold Site.gram Site.nine Site.C j2 Site.F Site.U Site.I Site.N
  exact original_actual_profile_jet_core_readback L.p L.X L.R L.d op
    (fun _ a=>(show good L _ from sub a).1.contDiffWithinAt)
    (fun _ a=>(show good L _ from sub a).2.1.contDiffWithinAt)
    (fun _ a=>exact_analytic_reference_target_smooth L.p _ (show good L _ from sub a).2.2) mem

private theorem density_here (L : Site H) {O : Set H} (op : IsOpen O)
    (hO : ∀ x∈O, good L x) (x : H) (hxx : x∈O)
    (hC : j2 L x∈profileOpenC L.p (exactAnalyticReferenceTarget L.p)) (k : Fin 4) :
    actualMaterialDensityOmega L.d L.C L.Γ x k =
    correctionProfileDensityOuter L.p (actualCorrectionDirectionalJet L.d 3 (fun y=>(L.X y,L.R y)) x) k := by
  have F := exact_analytic_reference_target_smooth L.p
  have sX : ContDiffOn ℝ ∞ L.X O:=fun w hw=>(hO w hw).1.contDiffWithinAt
  have sR : ContDiffOn ℝ ∞ L.R O:=fun w hw=>(hO w hw).2.1.contDiffWithinAt
  have atx : ∀ᶠ t in 𝓝 x,good L t := Filter.mem_of_superset (op.mem_nhds hxx) (fun _ ht=>hO _ ht)
  obtain ⟨_,a,b,_⟩:=core_at L x atx
  have g' : (L.gram x).det≠0 := (congrArg Matrix.det a.symm).trans_ne hC.1.1.2
  have n' : (L.nine x).det≠0 := (congrArg Matrix.det b.symm).trans_ne hC.1.2
  unfold Site.gram Site.F Site.U Site.I at g'
  unfold Site.nine Site.F Site.U Site.I Site.N at n'
  unfold Site.C Site.Γ Site.F Site.U Site.I Site.N
  exact (original_actual_correction_profile_density_exact L.p L.X L.R L.d op sX sR
    (fun w hw=>F _ (hO w hw).2.2) hxx k g' n').symm

#print axioms density_here

private theorem core_ok (L : Site H) (q : H) (h : ∀ᶠ x in 𝓝 q, good L x)
    (g : (L.gram q).det≠0) (n : (L.nine q).det≠0) (c : (L.C q).det≠0) :

    j2 L q∈profileOpenC L.p (exactAnalyticReferenceTarget L.p) := by
  let D:=exactAnalyticReferenceTarget L.p
  obtain ⟨e,a,b,d⟩:=core_at L q h
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · change profileTargetBase (j2 L q)∈D
    rw [e]; exact h.self_of_nhds.2.2
  · change (profileOuterGram L.p (j2 L q)).det≠0
    exact (congrArg Matrix.det a).trans_ne g
  · change (profileOuterNine L.p (j2 L q)).det≠0
    exact (congrArg Matrix.det b).trans_ne n
  · change (correctionProfileCOuter L.p (j2 L q)).det≠0
    exact (congrArg Matrix.det d).trans_ne c

private theorem curl_eq_of_density (p : ChartParameters) (Y : H→CorrectionProfileBase) (d : Fin 4→H)
    (C : H→MaterialSmallMatrix) (Γ : MaterialSymbols H)
    {D : Set MovingInput} (F : SmoothPhysicalProfileChart p D)
    {O : Set H} (op : IsOpen O) (s : ContDiffOn ℝ ∞ Y O)
    (q : H) (hq : q∈O) (ok : actualCorrectionDirectionalJet d 2 Y q∈profileOpenC p D)
    (read : ∀ k,EqOn (fun x=>actualMaterialDensityOmega d C Γ x k)
      ((fun u=>correctionProfileDensityOuter p u k) ∘ actualCorrectionDirectionalJet d 3 Y) O) :
    correctionProfileCurlOuter p (actualCorrectionDirectionalJet d 4 Y q)=materialPhysicalCurlRow d C Γ q := by
  have h3 : actualCorrectionDirectionalJet d 3 Y q ∈ profileOpenOmega p D := by
    change correctionJetValue (actualCorrectionDirectionalJet d 3 Y q) ∈ profileOpenC p D
    rw [original_actual_directional_jet_value]
    exact ok
  exact funext fun i=>original_correction_profile_curl_from_literal_density p Y d op s hq i
    (actualMaterialDensityOmega d C Γ) read
    (fun k=>(original_profile_Omega_regular_smooth p D F _ h3 k).differentiableAt (by simp))

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
private theorem read_comp {A B : Type*} (O : Set H) (P : H→Prop)
    (f : H→A→ℝ) (j : H→B) (R : B→A→ℝ)
    (h : ∀ x∈O,P x→∀ k,f x k=R (j x) k) :
    ∀ k, EqOn (fun x=>f x k) ((fun u=>R u k) ∘ j) (O ∩ {x | P x}) :=
  fun k x hx=>h x hx.1 hx.2 k

private theorem ambient_curl (p : ChartParameters) (Y : H→CorrectionProfileBase) (d : Fin 4→H)
    (C : H→MaterialSmallMatrix) (Γ : MaterialSymbols H)
    {D : Set MovingInput} (oD : IsOpen D) (F : SmoothPhysicalProfileChart p D)
    {O : Set H} (op : IsOpen O) (s : ContDiffOn ℝ ∞ Y O)
    (q : H) (hq : q∈O) (ok : actualCorrectionDirectionalJet d 2 Y q∈profileOpenC p D)
    (read : ∀ x∈O,actualCorrectionDirectionalJet d 2 Y x∈profileOpenC p D → ∀ k,
      actualMaterialDensityOmega d C Γ x k = correctionProfileDensityOuter p (actualCorrectionDirectionalJet d 3 Y x) k) :
    correctionProfileCurlOuter p (actualCorrectionDirectionalJet d 4 Y q)=materialPhysicalCurlRow d C Γ q := by
  have oc := (original_profile_actual_regular_domains_open p D oD F).2.2
  have oj := (original_actual_directional_jet_smooth d Y 2 op s).continuousOn.isOpen_inter_preimage op oc
  exact curl_eq_of_density p Y d C Γ F oj (s.mono inter_subset_left) q ⟨hq,ok⟩ ok
    (read_comp O (fun x=>actualCorrectionDirectionalJet d 2 Y x∈profileOpenC p D)
      (actualMaterialDensityOmega d C Γ) (actualCorrectionDirectionalJet d 3 Y)
      (correctionProfileDensityOuter p) read)

theorem curl_at (L : Site H) (q : H) (h : ∀ᶠ x in 𝓝 q, good L x)
    (g : (L.gram q).det≠0) (n : (L.nine q).det≠0) (c : (L.C q).det≠0) :
    correctionProfileCurlOuter L.p (L.physicalFourthJet q)= materialPhysicalCurlRow L.d L.C L.Γ q := by
  obtain ⟨O,sub,op,mem⟩:=_root_.mem_nhds_iff.mp h
  have hO : ∀ x∈O, good L x := fun _ hx=>sub hx
  have sm : ContDiffOn ℝ ∞ (fun x=>(L.X x,L.R x)) O := fun w hw=>
    ((hO w hw).1.prodMk (hO w hw).2.1).contDiffWithinAt
  exact ambient_curl L.p (fun x=>(L.X x,L.R x)) L.d L.C L.Γ
    (exact_analytic_reference_target_open L.p) (exact_analytic_reference_target_smooth L.p)
    op sm q mem (core_ok L q h g n c) (density_here L op hO)
#print axioms curl_at

/- The spacetime section of the very same parameterized history. -/
abbrev zeroSection : Spacetime→L[ℝ]JointSpace :=
  injTilt.comp (ContinuousLinearMap.inl ℝ Spacetime FieldOffsets)
def slice (L : Site JointSpace) : Site Spacetime :=
  ⟨L.p,L.X ∘ zeroSection,L.R ∘ zeroSection,fourthBasis temporalStages⟩

theorem jet_on_cut (L : Site JointSpace) (hd : L.d=jointDirections)
    (z : Spacetime) (h : ∀ᶠ q in 𝓝 (zeroSection z),good L q) (r : ℕ) :
    actualCorrectionDirectionalJet (slice L).d r (fun q=>((slice L).X q,(slice L).R q)) z =
      actualCorrectionDirectionalJet L.d r (fun q=>(L.X q,L.R q)) (zeroSection z) := by
  obtain ⟨O,sub,op,mem⟩:=_root_.mem_nhds_iff.mp h
  have eq : (fun i=>zeroSection (fourthBasis temporalStages i))=L.d := by
    rw [hd]
    funext i
    fin_cases i <;> rfl
  have sm : ContDiffOn ℝ ∞ (fun q=>(L.X q,L.R q)) O := by
    intro x hx
    have H : good L x := sub hx
    exact (H.1.prodMk H.2.1).contDiffWithinAt
  have A:=sliceJet _ zeroSection zeroSection (fun _=>zeroSection.hasFDerivAt)
    (fourthBasis temporalStages) r op sm z mem
  rw [eq] at A
  exact A

theorem physical_readout (L : Site JointSpace) (hd : L.d=jointDirections)
    (z : Spacetime) (h : ∀ᶠ q in 𝓝 (zeroSection z),good L q) :
    let B:=slice L
    L.gram (zeroSection z)=B.gram z ∧ L.nine (zeroSection z)=B.nine z ∧ L.C (zeroSection z)=B.C z ∧
    ((B.gram z).det≠0→(B.nine z).det≠0→(B.C z).det≠0→
      materialPhysicalCurlRow L.d L.C L.Γ (zeroSection z)=materialPhysicalCurlRow B.d B.C B.Γ z) := by
  intro B
  have hs : ∀ᶠ q in 𝓝 z,good B q := by
    filter_upwards [zeroSection.continuous.continuousAt.tendsto.eventually h] with q hq
    exact ⟨hq.1.comp q zeroSection.contDiff.contDiffAt,
      hq.2.1.comp q zeroSection.contDiff.contDiffAt,hq.2.2⟩
  have j : j2 B z=j2 L (zeroSection z):=jet_on_cut L hd z h 2
  obtain ⟨_,a,b,c⟩:=core_at L _ h
  obtain ⟨_,A,D,E⟩:=core_at B _ hs
  have G:=a.symm.trans ((congrArg (profileOuterGram L.p) j.symm).trans A)
  have N:=b.symm.trans ((congrArg (profileOuterNine L.p) j.symm).trans D)
  have C:=c.symm.trans ((congrArg (correctionProfileCOuter L.p) j.symm).trans E)
  refine ⟨G,N,C,?_⟩
  intro g n k
  have F : B.physicalFourthJet z=L.physicalFourthJet (zeroSection z) := jet_on_cut L hd z h 4
  exact (curl_at L _ h ((congrArg Matrix.det G).trans_ne g)
    ((congrArg Matrix.det N).trans_ne n) ((congrArg Matrix.det C).trans_ne k)).symm.trans
      ((congrArg (correctionProfileCurlOuter L.p) F.symm).trans (curl_at B _ hs g n k))

theorem physical_curl_local (d : Fin 4→H) (C D : H→MaterialSmallMatrix) (Γ Δ : MaterialSymbols H)
    (z:H) (c : C =ᶠ[𝓝 z] D) (g : Γ =ᶠ[𝓝 z] Δ) :
    materialPhysicalCurlRow d C Γ z=materialPhysicalCurlRow d D Δ z := by
  have e : actualMaterialDensityOmega d C Γ =ᶠ[𝓝 z] actualMaterialDensityOmega d D Δ := by
    filter_upwards [c.eventually_nhds,g] with x cx gx
    have de : actualMaterialArrayDivergence d C Γ x = actualMaterialArrayDivergence d D Δ x := by
      have f (i k : Fin 4) : scalarPartial (fun q=>C q i k) (d i) x =
          scalarPartial (fun q=>D q i k) (d i) x := by
        have eq : (fun q=>C q i k) =ᶠ[𝓝 x] (fun q=>D q i k) :=
          cx.mono fun q h=>congrArg (fun m=>m i k) h
        unfold scalarPartial
        rw [eq.fderiv_eq]
      funext k
      simp only [actualMaterialArrayDivergence,f,cx.self_of_nhds,gx]
    funext k
    unfold actualMaterialDensityOmega
    rw [de,cx.self_of_nhds]
  have p (i:Fin 4) : (fun q=>actualMaterialDensityOmega d C Γ q i) =ᶠ[𝓝 z]
      (fun q=>actualMaterialDensityOmega d D Δ q i) := e.mono fun q h=>congrFun h i
  funext i
  unfold materialPhysicalCurlRow materialActualCurl scalarPartial
  rw [(p i.succ).fderiv_eq,(p 0).fderiv_eq]

#print axioms physical_readout
#print axioms physical_curl_local

open SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
open scoped BigOperators

/- The product rule below is the differentiated identity Cω = -H from
   Gravity.Section09ActualCurlFourthJet, adapted to two different
   connection fields. Only the contracted rows and their first derivatives
   enter the comparison. -/
private theorem material_local_diff {A : H→ℝ} {q : H} (h : ContDiffAt ℝ ∞ A q) :
    DifferentiableAt ℝ A q := h.differentiableAt (by simp)

private theorem actual_omega_pointwise_linear_equation
    (d : Fin 4→H) (C : H→MaterialSmallMatrix) (Γ : MaterialSymbols H)
    (q : H) (h : (C q).det≠0) :
    C q *ᵥ actualMaterialDensityOmega d C Γ q=
      -actualMaterialArrayDivergence d C Γ q := by
  unfold actualMaterialDensityOmega
  change C q *ᵥ (-((C q)⁻¹ *ᵥ actualMaterialArrayDivergence d C Γ q))=_
  rw [mulVec_neg,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),one_mulVec]

private theorem actual_material_smooth_div (d : Fin 4→H) (Γ : MaterialSymbols H) (q : H)
    (hΓ : ∀ i j k, ContDiffAt ℝ ∞ (fun x=>Γ x i j k) q)
    (A : H→MaterialSmallMatrix) (ha : MaterialSmoothRows A q) (k : Fin 4) :
      ContDiffAt ℝ ∞ (fun x=>actualMaterialArrayDivergence d A Γ x k) q :=
    (ContDiffAt.sum (s:=Finset.univ)
      (fun i _=>original_material_smooth_scalar_partial (ha i k) (d i))).add
      (ContDiffAt.sum (s:=Finset.univ) (fun i _=>
        ContDiffAt.sum (s:=Finset.univ) (fun j _=>(hΓ k i j).mul (ha i j))))

private theorem actual_omega_differentiated_linear_equation
    (d : Fin 4→H) (Γ : MaterialSymbols H) (q : H)
    (hΓ : ∀ i j k, ContDiffAt ℝ ∞ (fun x=>Γ x i j k) q)
    (A : H→MaterialSmallMatrix) (ha : MaterialSmoothRows A q) (hn : (A q).det≠0)
      (a k : Fin 4) :
      let Z := actualMaterialDensityOmega d A Γ
      (∑ i,(scalarPartial (fun x=>A x k i) (d a) q*Z q i+
        A q k i*scalarPartial (fun x=>Z x i) (d a) q)) =
        -scalarPartial (fun x=>actualMaterialArrayDivergence d A Γ x k) (d a) q := by
  intro Z
  have HN := ha.det.continuousAt.eventually_ne hn
  have near : (fun x=>(A x *ᵥ Z x) k)=ᶠ[𝓝 q]
    (fun x=>-actualMaterialArrayDivergence d A Γ x k) := by
    filter_upwards [HN] with x hx
    exact congrFun (actual_omega_pointwise_linear_equation d A Γ x hx) k
  have E : scalarPartial (fun x=>(A x *ᵥ Z x) k) (d a) q=
      scalarPartial (fun x=>-actualMaterialArrayDivergence d A Γ x k) (d a) q := by
    unfold scalarPartial
    rw [near.fderiv_eq]
  have zD (i : Fin 4) : DifferentiableAt ℝ (fun x=>Z x i) q :=
    material_local_diff (original_actual_smooth_material_density_Omega d A Γ q ha hn hΓ i)
  let G₀ (i : Fin 4) := fun x=>A x k i*Z x i
  have dg (i : Fin 4) : DifferentiableAt ℝ (G₀ i) q :=
    (material_local_diff (ha k i)).mul (zD i)
  change scalarPartial (fun x=>∑ i,G₀ i x) (d a) q=_ at E
  rw [material_actual_partial_sum dg,
    material_actual_partial_neg (material_local_diff (actual_material_smooth_div d Γ q hΓ A ha k))] at E
  rw [←E]
  apply Finset.sum_congr rfl
  intro i _
  exact (material_actual_partial_mul (material_local_diff (ha k i)) (zD i) (d a)).symm


private theorem finite_jet_difference
    (d : Fin 4→H) (C C' : H→MaterialSmallMatrix) (Γ Γ' : MaterialSymbols H) (q : H)
    (hC : MaterialSmoothRows C q) (hC' : MaterialSmoothRows C' q)
    (hΓ : ∀ i j k,ContDiffAt ℝ ∞ (fun x=>Γ x i j k) q)
    (hΓ' : ∀ i j k,ContDiffAt ℝ ∞ (fun x=>Γ' x i j k) q)
    (value : actualMaterialArrayDivergence d C' Γ' q=actualMaterialArrayDivergence d C Γ q)
    (nd : (C q).det≠0) (e : C' q=C q)
    (h1 : ∀ a i j,scalarPartial (fun x=>C' x i j) (d a) q=
      scalarPartial (fun x=>C x i j) (d a) q) (a : Fin 4) :
    let DW := fun k=>scalarPartial (fun x=>actualMaterialDensityOmega d C' Γ' x k) (d a) q-
      scalarPartial (fun x=>actualMaterialDensityOmega d C Γ x k) (d a) q
    let DV := fun k=>scalarPartial (fun x=>actualMaterialArrayDivergence d C' Γ' x k) (d a) q-
      scalarPartial (fun x=>actualMaterialArrayDivergence d C Γ x k) (d a) q
    DW= -((C q)⁻¹ *ᵥ DV) := by
  intro DW DV
  let V := actualMaterialArrayDivergence d C Γ
  let V' := actualMaterialArrayDivergence d C' Γ'
  let W := actualMaterialDensityOmega d C Γ
  let W' := actualMaterialDensityOmega d C' Γ'
  have v0 : V' q=V q := value
  have w0 : W' q=W q := by
    funext i
    unfold W' W actualMaterialDensityOmega
    change -((C' q)⁻¹ *ᵥ V' q) i= -((C q)⁻¹ *ᵥ V q) i
    rw [v0,e]
  have nd' : (C' q).det≠0 := by rwa [e]
  have rel : C q *ᵥ DW= -DV := by
    funext k
    have P := actual_omega_differentiated_linear_equation d Γ' q hΓ' C' hC' nd' a k
    have Q := actual_omega_differentiated_linear_equation d Γ q hΓ C hC nd a k
    let F := fun i=>scalarPartial (fun x=>C x k i) (d a) q*W q i
    let G := fun i=>C q k i*scalarPartial (fun x=>W x i) (d a) q
    let G' := fun i=>C q k i*scalarPartial (fun x=>W' x i) (d a) q
    have X0 : (∑ i,(F i+G i))= -scalarPartial (fun x=>V x k) (d a) q := Q
    have X1 : (∑ i,(F i+G' i))= -scalarPartial (fun x=>V' x k) (d a) q := by
      change (∑ i,(scalarPartial (fun x=>C' x k i) (d a) q*W' q i+
        C' q k i*scalarPartial (fun x=>W' x i) (d a) q))=
        -scalarPartial (fun x=>V' x k) (d a) q at P
      simpa only [h1,w0,e,F,G'] using P
    change (∑ i,C q k i*(scalarPartial (fun x=>W' x i) (d a) q-
      scalarPartial (fun x=>W x i) (d a) q)) =
      -(scalarPartial (fun x=>V' x k) (d a) q-scalarPartial (fun x=>V x k) (d a) q)
    have E : (∑ i,C q k i*(scalarPartial (fun x=>W' x i) (d a) q-
      scalarPartial (fun x=>W x i) (d a) q))=(∑ i,(G' i-G i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact mul_sub _ _ _
    rw [E,Finset.sum_sub_distrib]
    rw [Finset.sum_add_distrib] at X0 X1
    linarith only [X0,X1]
  have P := congrArg (fun v=>(C q)⁻¹ *ᵥ v) rel
  rwa [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr nd),one_mulVec,mulVec_neg] at P


structure ContactRows (d : Fin 4→H) (C D : H→MaterialSmallMatrix)
    (Γ Δ : MaterialSymbols H) (x:H) : Prop where
  c : MaterialSmoothRows C x
  dSmooth : MaterialSmoothRows D x
  left : ∀ i j k,ContDiffAt ℝ ∞ (fun y=>Γ y i j k) x
  right : ∀ i j k,ContDiffAt ℝ ∞ (fun y=>Δ y i j k) x
  first : ∀ a i j, scalarPartial (fun y=>C y i j) (d a) x =
    scalarPartial (fun y=>D y i j) (d a) x
  value : actualMaterialArrayDivergence d C Γ x=actualMaterialArrayDivergence d D Δ x
  grad : ∀ a k, scalarPartial (fun y=>actualMaterialArrayDivergence d C Γ y k) (d a) x =
    scalarPartial (fun y=>actualMaterialArrayDivergence d D Δ y k) (d a) x

theorem physical_curl_finite (d : Fin 4→H) (C D : H→MaterialSmallMatrix)
    (Γ Δ : MaterialSymbols H) (x:H) (eq : C x=D x) (nd : (D x).det≠0)
    (matchRows : ContactRows d C D Γ Δ x) :
    materialPhysicalCurlRow d C Γ x=materialPhysicalCurlRow d D Δ x := by
  have h (a k : Fin 4) :
      scalarPartial (fun y=>actualMaterialDensityOmega d C Γ y k) (d a) x =
      scalarPartial (fun y=>actualMaterialDensityOmega d D Δ y k) (d a) x := by
    have h0 := finite_jet_difference d D C Δ Γ x matchRows.dSmooth matchRows.c
      matchRows.right matchRows.left matchRows.value nd eq matchRows.first a
    have z : (fun i=>scalarPartial (fun y=>actualMaterialArrayDivergence d C Γ y i) (d a) x -
      scalarPartial (fun y=>actualMaterialArrayDivergence d D Δ y i) (d a) x) = 0 :=
      funext fun i=>sub_eq_zero.mpr (matchRows.grad a i)
    dsimp only at h0
    rw [z,mulVec_zero,neg_zero] at h0
    exact sub_eq_zero.mp (congrFun h0 k)
  funext i
  exact congrArg₂ (·-·) (h 0 i.succ) (h i.succ 0)

def visitCfield {Q : PhysicalFourthRing} {τ : RingControls} (v : PhysicalFourthRingVisit Q τ) :=
  (fourthNativeFields Q.p v.Y v.normals).C Q.p.κ (fourthBasis temporalStages)

#print axioms physical_curl_finite
open SAQG.Sections.Gravity.MaterialGramProjection
/- Compare the *actual* four-dimensional visit and the joint-parameter
history, restricting derivatives to the four spacetime directions. -/
theorem visit_readout
    (Q : PhysicalFourthRing) {τ : RingControls} (v : PhysicalFourthRingVisit Q τ)
    (Y : JointLift→MovingInput) (e : ℝ) (R : JointSpace→CorrectionBackgroundProfile)
    (same : v.Y=StageOut Y (actualRingTiltPreparation e (τpair τ) 0))
    (angle : Q.angle=angularCenter tOriginalOrder)
    (y : ℝ) :
    let L:=probe Q.p Y e R τ
    let B:=slice L
    let z:Spacetime:=(0,angularCenter tOriginalOrder y)
    (∀ᶠ q in 𝓝 (jointCut (0,y)),good L q) →
    (B.gram z).det≠0 →
    B.N z=v.normals z →
    ContactRows B.d B.C (visitCfield v) B.Γ Q.symbols z →
    (actualLocalRingVisitBlock v y).det≠0 →
    0 < (actualLocalRingVisitComputed v y).det →
    (L.gram (jointCut (0,y))).det≠0 ∧ (L.nine (jointCut (0,y))).det≠0 ∧
    0 < (L.C (jointCut (0,y))).det ∧
    materialPhysicalCurlRow jointDirections L.C L.Γ (jointCut (0,y))=v.curl y := by
  intro L B z hg gram hn hΓ nine co
  have hx : v.Y=B.X := same
  let C' := (fourthNativeFields Q.p v.Y v.normals).C Q.p.κ (fourthBasis temporalStages)
  have EqC : B.C z=C' z := by
    unfold Site.C C' MaterialFourthHistoryFields.C
    rw [hx,hn]
    rfl
  have EqN : B.nine z=actualLocalRingVisitBlock v y := by
    unfold Site.nine actualLocalRingVisitBlock MaterialFourthHistoryFields.normalM
    rw [hx,hn,angle]
    rfl
  have EqZ : B.C z=actualLocalRingVisitComputed v y := by
    unfold actualLocalRingVisitComputed
    rw [angle]
    exact EqC
  have N : (B.nine z).det≠0 := (congrArg Matrix.det EqN).trans_ne nine
  have C : 0<(B.C z).det := lt_of_lt_of_eq co (congrArg Matrix.det EqZ.symm)
  obtain ⟨G,A,D,T⟩:=physical_readout L rfl z hg
  refine ⟨(congrArg Matrix.det G).trans_ne gram,(congrArg Matrix.det A).trans_ne N,
    lt_of_lt_of_eq C (congrArg Matrix.det D.symm),?_⟩
  have eq : materialPhysicalCurlRow B.d B.C B.Γ z = v.curl y := by
    unfold PhysicalFourthRingVisit.curl
    rw [angle]
    exact physical_curl_finite B.d B.C C' B.Γ Q.symbols z EqC
      ((congrArg Matrix.det EqC.symm).trans_ne (ne_of_gt C)) hΓ
  exact (T gram N (ne_of_gt C)).trans eq
#print axioms visit_readout

/- Select one physical visitor first. There is no requirement that every
visitor have nonzero curl. The decoder is the one at the unchanged position
on the reference cut. Only four physical derivatives enter the comparison. -/
theorem zero_tilt_from_physical_visit
    (Q : PhysicalFourthRing) (reg : PhysicalFourthRingRegular Q)
    (angle : Q.angle=angularCenter tOriginalOrder)
    (Y : JointLift→MovingInput) (e : ℝ) (R : JointSpace→CorrectionBackgroundProfile)
    (a : ℝ) (ha : 0<a)
    {Ft : ParameterStageRhs (Fin 3)} {tpos tvel : JointTransverse→MovingInput}
    {Dt : StageInput tOriginalOrder temporalStages Ft tpos tvel} {rt : ℝ}
    (timeStage : OnStage Dt rt Y) (smallE : |e|<rt) (controlsInTube : a≤rt)
    (vis : ∀ τ : RingControls,‖τ‖<a→PhysicalFourthRingVisit Q τ)
    (history : ∀ τ h,(vis τ h).Y=StageOut Y (actualRingTiltPreparation e (τpair τ) 0))
    (normals : ∀ y∈initialAngularPeriod, ∀ᶠ q in 𝓝 (jointCut (0,y)), ContDiffAt ℝ ∞ R q ∧
      ∀ j,skewTraceless ((R q j).2))
    (M : RingControls×ℝ→Matrix (Fin 9) (Fin 9) ℝ)
    (C : RingControls×ℝ→MaterialSmallMatrix)
    (Mphys : ∀ τ (ht : ‖τ‖<a) y, y∈angularRing →
      M (τ,y)=actualLocalRingVisitBlock (vis τ ht) y)
    (Cphys : ∀ τ (ht : ‖τ‖<a) y, y∈angularRing →
      C (τ,y)=actualLocalRingVisitComputed (vis τ ht) y)
    (hc : actualRingStrictReadoutsContinuous Q.p.S0 M C)
    (base : ∀ y∈angularRing,(M (0,y)).det≠0 ∧ 0<(C (0,y)).det ∧
      intervalSq Q.p.S0 (C (0,y))<0)
    (physical : ∀ τ (ht : ‖τ‖<a) y, y∈angularRing →
      let L:=probe Q.p Y e R τ
      let B:=slice L
      let z:Spacetime:=(0,angularCenter tOriginalOrder y)
      (B.gram z).det≠0 ∧ B.N z=(vis τ ht).normals z ∧
      ContactRows B.d B.C (visitCfield (vis τ ht)) B.Γ Q.symbols z ∧
      actualMovingMarkJet L.X (jointDirections 3) (jointCut (0,y))∈exactAnalyticReferenceMark Q.p) :
    ∃ τ : RingControls, ‖τ‖<a ∧ ZeroTilt Q.p Y e (τpair τ) R := by
  obtain ⟨τ,ht,m,hm,bounds⟩ := original_one_actual_ring_visit_strict_and_curl
    Q reg a ha vis M C Mphys Cphys hc base
  let L:=probe Q.p Y e R τ
  let v:=vis τ ht
  have same : v.Y=StageOut Y (actualRingTiltPreparation e (τpair τ) 0):=history τ ht
  have pos (y : ℝ) (hy : y∈initialAngularPeriod) :
      Q.X (0,Q.angle y)=L.X (jointCut (0,y)) := by
    have h:=v.C (Q.angle y) (reg.angleMem y hy)
    rw [same,angle] at h
    rw [angle]
    exact h
  have target (y : ℝ) (hy : y∈initialAngularPeriod) :
      L.X (jointCut (0,y))∈exactAnalyticReferenceTarget Q.p := by
    rw [←pos y hy]
    exact reg.PX _ ⟨reg.I₀,reg.angleMem y hy⟩
  refine ⟨τ,ht,?_,normals,target,?_⟩
  · intro y hy
    obtain ⟨gram,hn,hΓ,_⟩:=physical τ ht y hy
    have hY : AnalyticAt ℝ Y (tParam e (τpair τ) (jointCut (0,y))) := by
      rw [tParam_center]
      refine (timeStage.2 _ ?_).1
      have bound := ht.trans_le controlsInTube
      change ‖((0:Lateral),actualRingTiltPreparation e (τpair τ) 0)‖<rt
      unfold actualRingTiltPreparation τpair
      simp only [Prod.norm_def,norm_zero,max_lt_iff]
      exact ⟨timeStage.1,timeStage.1,by simpa using smallE,
        (norm_le_pi_norm τ 0).trans_lt bound,(norm_le_pi_norm τ 1).trans_lt bound⟩
    have ax : AnalyticAt ℝ L.X (jointCut (0,y)) :=
      hY.comp (tParam_analytic e (τpair τ) (jointCut (0,y)))
    have hg : ∀ᶠ q in 𝓝 (jointCut (0,y)), good L q := by
      have chart := ax.continuousAt.eventually
        ((exact_analytic_reference_target_open Q.p).mem_nhds (target y hy))
      filter_upwards [ax.eventually_analyticAt,normals y hy,chart] with q aq nq cq
      exact ⟨aq.contDiffAt.of_le le_top,nq.1,cq⟩
    obtain ⟨nine,co,_,lower⟩:=bounds y hy
    obtain ⟨g,n,c,eq⟩:=visit_readout Q v Y e R same angle y hg gram hn hΓ nine co
    refine ⟨g,n,ne_of_gt c,?_,?_⟩
    · change (offsetDecodedMatrix Q.p (L.X (jointCut (0,y)))).det≠0
      rw [←pos y hy]
      exact (reg.nativeFrames y hy).2.2.1
    · unfold Site.curl
      change (∑ i,(materialPhysicalCurlRow jointDirections L.C L.Γ (jointCut (0,y)) i)^2) ≠ 0
      have E : materialPhysicalCurlRow jointDirections L.C L.Γ (jointCut (0,y))=v.curl y:=eq
      rw [E]
      exact ne_of_gt (hm.trans_le lower)
  · intro y hy
    exact (physical τ ht y hy).2.2.2

#print axioms zero_tilt_from_physical_visit
end
end SAQG.Sections.Gravity.MaterialExterior


