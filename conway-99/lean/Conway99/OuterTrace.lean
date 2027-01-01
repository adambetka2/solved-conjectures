module

public import Conway99.OuterModes
public import Conway99.OuterPeriods
public import Conway99.ThinRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {T S : Finset V} {x y u v : V} {X Y : Matrix V V ℚ}

def siteSquares (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | X ∈ squareSpace G ∧ ∀ i ∉ S, ∀ j, X i j = 0}
  zero_mem' := ⟨Submodule.zero_mem _,by simp⟩
  add_mem' := fun p q => ⟨Submodule.add_mem _ p.1 q.1,
    fun i hi j => by simp [p.2 i hi j,q.2 i hi j]⟩
  smul_mem' := fun r _ p => ⟨Submodule.smul_mem _ r p.1,fun i hi j => by simp [p.2 i hi j]⟩

def OuterTraceBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T : Finset V, G.IsNClique 3 T →
      2 * finrank ℚ (siteSquares G (outerPoints G T)) ≤
        15 * (8 + finrank ℚ (fringeConstants G T))

omit [DecidableEq V] in
def rowForm (H : Submodule ℚ (Matrix V V ℚ)) :
    Matrix V V ℚ →ₗ[ℚ] (H →ₗ[ℚ] ℚ) where
  toFun X :=
    { toFun Y := entryPair X Y.val
      map_add' := fun _ _ => entry_add_right _ _ _
      map_smul' := fun r _ => entry_smul_right r _ _ }
  map_add' := fun X Y => LinearMap.ext fun Z => entry_add X Y Z.val
  map_smul' := fun r X => LinearMap.ext fun Z => entry_smul r X Z.val

noncomputable def rowDual (H : Submodule ℚ (Matrix V V ℚ)) :
    H ≃ₗ[ℚ] (H →ₗ[ℚ] ℚ) := by
  let L := (rowForm H).comp H.subtype
  have i : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro u hu
    exact Subtype.ext (entry_zero (LinearMap.congr_fun hu u))
  have d : finrank ℚ H = finrank ℚ (H →ₗ[ℚ] ℚ) := by
    rw [finrank_linearMap ℚ ℚ, finrank_self, mul_one]
  exact LinearEquiv.ofBijective L
    ⟨i, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp i⟩

noncomputable def rowProject (H : Submodule ℚ (Matrix V V ℚ)) :
    Matrix V V ℚ →ₗ[ℚ] H := (rowDual H).symm.toLinearMap.comp (rowForm H)

omit [DecidableEq V] in
lemma row_project_pair (H : Submodule ℚ (Matrix V V ℚ)) (X : Matrix V V ℚ) (Y : H) :
    entryPair (rowProject H X).val Y.val = entryPair X Y.val :=
  LinearMap.congr_fun ((rowDual H).apply_symm_apply (rowForm H X)) Y

omit [DecidableEq V] in
lemma row_project_fix (H : Submodule ℚ (Matrix V V ℚ)) (Y : H) :
    rowProject H Y.val = Y := (rowDual H).symm_apply_apply Y

omit [DecidableEq V] in
lemma row_project_bound (H : Submodule ℚ (Matrix V V ℚ)) (X : Matrix V V ℚ) :
    entryPair (rowProject H X).val (rowProject H X).val ≤ entryPair X X := by
  have a := entry_nonneg (X - (rowProject H X).val)
  rw [entry_sub,entry_sub_right,entry_sub_right,entry_comm (rowProject H X).val X,
    row_project_pair] at a
  rw [row_project_pair]
  linarith

lemma mixed_row_split (h : G.IsSRGWith 99 14 1 2) (p : X ∈ mixed G) :
    projF G * X + (projF G * X)ᵀ = X := by
  have q : X.IsSymm := p.1
  have e := (cross_proj h).2 X p
  rw [cross_apply, exchange_proj h p, Matrix.mul_assoc,projF_mul_self h,transpose_mul,
    projF_transpose,q.eq] at e
  rw [transpose_mul,projF_transpose,q.eq,add_comm]
  exact e

lemma mixed_half_projection (h : G.IsSRGWith 99 14 1 2) {H : Submodule ℚ (Matrix V V ℚ)}
    (p : H ≤ mixed G) (X : H) : rowProject H (projF G * X.val) = (1/2 : ℚ) • X := by
  apply (rowDual H).injective
  apply LinearMap.ext
  intro Y
  change entryPair (rowProject H (projF G * X.val)).val Y.val =
    entryPair ((1/2 : ℚ) • X.val) Y.val
  have a : Y.val.IsSymm := (p Y.property).1
  have q := congrArg (fun M => entryPair M Y.val) (mixed_row_split h (p X.property))
  rw [entry_add,entry_transpose,a.eq] at q
  rw [row_project_pair,entry_smul]
  linarith

lemma column_entry (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j : V) (Y : Matrix V V ℚ) :
    entryPair (projF G * Matrix.single i j 1) Y = (projF G * Y) i j := by
  rw [entryPair,Matrix.mul_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single j]
  · have s : projF G x i = projF G i x := congrArg (fun M => M i x) projF_transpose
    simp [Matrix.mul_apply,Matrix.single_apply,s]
  · intro y _ n
    simp [Matrix.mul_apply,n.symm]
  · simp

lemma mixed_row_trace (h : G.IsSRGWith 99 14 1 2) {H : Submodule ℚ (Matrix V V ℚ)}
    (p : H ≤ mixed G) :
    ∑ i, ∑ j, entryPair (rowProject H (projF G * Matrix.single i j 1)).val
      (rowProject H (projF G * Matrix.single i j 1)).val = (finrank ℚ H : ℚ) / 2 := by
  let L : H →ₗ[ℚ] Matrix V V ℚ := (LinearMap.mulLeft ℚ (projF G)).comp H.subtype
  let R := (rowProject H).comp (LinearMap.mulLeft ℚ (projF G))
  have a : R.comp L = (1/2 : ℚ) • LinearMap.id := by
    apply LinearMap.ext
    intro X
    change rowProject H (projF G * (projF G * X.val)) = (1/2 : ℚ) • X
    rw [← Matrix.mul_assoc,projF_mul_self h,mixed_half_projection h p X]
  have e := LinearMap.trace_comp_comm' L R
  rw [a, map_smul,LinearMap.trace_id,smul_eq_mul,trace_entries] at e
  simp only [row_project_pair, column_entry]
  change ∑ i, ∑ j, (L.comp R) (Matrix.single i j 1) i j = _
  linarith only [e]

lemma site_far_col (h : G.IsSRGWith 99 14 1 2) (p : X ∈ siteSquares G S) (j : V) :
    (projF G * X).col j ∈ siteModes (eigenspaceF G) S := by
  refine ⟨?_,fun i hi => ?_⟩
  · rw [← range_projF_eq_eigenspaceF h]
    exact ⟨X.col j,rfl⟩
  have a := congrArg (fun M => M i j) (mixed_row_split h (X := X) p.1.2)
  simp only [Matrix.add_apply,transpose_apply,p.2 i hi] at a
  have d : (projF G * X) j i = 0 := by
    rw [Matrix.mul_apply]
    exact sum_eq_zero fun k _ => by rw [p.1.1.symm.apply i k, p.2 i hi, mul_zero]
  rw [d,add_zero] at a
  exact a

lemma local_col_eval (h : G.IsSRGWith 99 14 1 2) (p : X ∈ siteSquares G S) (i j : V) :
    (projF G * X) i j =
      ∑ k, (faceColumn (siteModes (eigenspaceF G) S) i).val k * X k j := by
  let H := siteModes (eigenspaceF G) S
  let v := faceColumn H i
  have a := faceColumn_pair H i ⟨(projF G * X).col j,site_far_col h p j⟩
  have e : projF G *ᵥ v.val = v.val := by
    have d : v.val ∈ eigenspaceF G := v.property.1
    rw [← range_projF_eq_eigenspaceF h] at d
    obtain ⟨w,r⟩ := d
    rw [← r,mulVecLin_apply, mulVec_mulVec,projF_mul_self h]
  change v.val ⬝ᵥ (projF G *ᵥ X.col j) = (projF G * X) i j at a
  rw [dotProduct_mulVec, ← mulVec_transpose,projF_transpose,e] at a
  exact a.symm

def squareSites (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  S.filter fun y => x ∈ S ∧ ∃ u ∈ S, ∃ v ∈ S, circuit G x u y v

lemma square_site_support (h : G.IsSRGWith 99 14 1 2) (p : X ∈ siteSquares G S)
    (n : X x y ≠ 0) : y ∈ squareSites G S x := by
  have b : Opposed G X := p.1.1
  have r (i j) (e : X i j ≠ 0) : i ∈ S := by
    by_contra q
    exact e (p.2 i q j)
  have f : y ∈ across G x :=
    mem_across.mpr ⟨fun e => n (by rw [e,b.diag]),fun a => n (b.edge a)⟩
  obtain ⟨u,v,c⟩ := circuit_of_across h f
  have k : X u v ≠ 0 := fun e => n (by rw [b.square c,e,neg_zero])
  exact mem_filter.mpr ⟨r y x (by rwa [b.symm.apply x y]),r _ _ n,u,r _ _ k,
    v,r v u (by rwa [b.symm.apply u v]),c⟩

def cutColumn (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (j : V) (f : V → ℚ) : Matrix V V ℚ :=
  Matrix.of fun x y => if y = j ∧ j ∈ squareSites G S x then f x else 0

lemma cut_pair (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (j : V) (f : V → ℚ) (Y : Matrix V V ℚ) :
    entryPair (cutColumn G S j f) Y =
      ∑ k, if j ∈ squareSites G S k then f k * Y k j else 0 := by
  rw [entryPair]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single j]
  · simp [cutColumn]
  · intro l _ n
    simp [cutColumn,n]
  · simp

lemma cut_signal (h : G.IsSRGWith 99 14 1 2) (p : X ∈ siteSquares G S) (i j : V) :
    entryPair (projF G * Matrix.single i j 1) X =
      entryPair (cutColumn G S j (faceColumn (siteModes (eigenspaceF G) S) i).val) X := by
  rw [column_entry,local_col_eval h p,cut_pair]
  refine sum_congr rfl fun k _ => ?_
  split
  · rfl
  · next n => rw [not_not.mp (mt (square_site_support h p) n),mul_zero]

lemma cut_energy (h : G.IsSRGWith 99 14 1 2) (S : Finset V) (j : V) (f : V → ℚ) :
    entryPair (signProjection G (cutColumn G S j f)) (signProjection G (cutColumn G S j f)) =
      (∑ k, if j ∈ squareSites G S k then f k ^ 2 else 0) / 4 := by
  rw [sign_dual h, (sign_proj h).2 _ ((sign_proj h).map_mem _),cut_pair,sum_div]
  refine sum_congr rfl fun k _ => ?_
  split
  · next m =>
    obtain ⟨u,_,v,_,q⟩ := (mem_filter.mp m).2.2
    rw [sign_circuit h _ q]
    simp only [cutColumn,of_apply,q.1,q.2.2.2.1.ne,q.2.2.2.2.1.ne.symm,m,
      false_and,true_and,↓reduceIte]
    ring
  · simp

lemma squared_column_bound (h : G.IsSRGWith 99 14 1 2) (S : Finset V) (i j : V) :
    let H := siteSquares G S
    let W := rowProject H (projF G * Matrix.single i j 1)
    entryPair W.val W.val ≤
      (∑ k, if j ∈ squareSites G S k then
        (faceColumn (siteModes (eigenspaceF G) S) i).val k ^ 2 else 0) / 4 := by
  let H := siteSquares G S
  let f := (faceColumn (siteModes (eigenspaceF G) S) i).val
  let D := signProjection G (cutColumn G S j f)
  have e : rowProject H (projF G * Matrix.single i j 1) = rowProject H D := by
    apply (rowDual H).injective
    apply LinearMap.ext
    intro Y
    change entryPair (rowProject H (projF G * Matrix.single i j 1)).val Y.val =
      entryPair (rowProject H (signProjection G (cutColumn G S j f))).val Y.val
    rw [row_project_pair,row_project_pair,sign_dual h, (sign_proj h).2 _ Y.property.1.1]
    exact cut_signal h Y.property i j
  change entryPair (rowProject H (projF G * Matrix.single i j 1)).val
      (rowProject H (projF G * Matrix.single i j 1)).val ≤ _
  rw [e]
  exact (row_project_bound H D).trans_eq (cut_energy h S j f)

theorem site_trace_bound (h : G.IsSRGWith 99 14 1 2) (S : Finset V) (n : ℕ)
    (w : ∀ k, (squareSites G S k).card ≤ n) :
    2 * finrank ℚ (siteSquares G S) ≤ n * finrank ℚ (siteModes (eigenspaceF G) S) := by
  let F := siteModes (eigenspaceF G) S
  let u := fun i k => (faceColumn F i).val k ^ 2
  have b (i : V) : (∑ j, (∑ k, if j ∈ squareSites G S k then u i k else 0) / 4) ≤
      n * faceMass F i / 4 := by
    rw [← sum_div, sum_comm, ← faceMass_energy, mul_sum]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine sum_le_sum fun k _ => ?_
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w k) (sq_nonneg _)
  have c := sum_le_sum (s := univ) fun i _ =>
    (sum_le_sum (s := univ) fun j _ => squared_column_bound h S i j).trans (b i)
  rw [mixed_row_trace h (H := siteSquares G S) (fun _ m => m.1.2),← sum_div,← mul_sum,
    faceMass_sum] at c
  have d : 2 * (finrank ℚ (siteSquares G S) : ℚ) ≤ n * (finrank ℚ F : ℚ) := by linarith
  exact_mod_cast d

open Rigidity

lemma outer_incident_triangle (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (hx : x ∈ outerPoints G T) : ∃ f ∈ cornerFaces G T x, f.val.card = 3 := by
  have l : outerLabels G T x ⊆ G.neighborFinset x := inter_subset_right
  have d : fringeLabels G T x ⊆ G.neighborFinset x := inter_subset_right
  have m := mass_le d l h
  rw [fringe_label_size h t hx] at m
  have r := Diagonal.adjacent_mass h l
  rw [← label_split hx,mass_union label_disjoint, mass_symm (outerLabels G T x) (fringeLabels G T x),
    outer_label_size h t hx] at r
  have a : 0 < mass G (outerLabels G T x) (outerLabels G T x) := by omega
  obtain ⟨i,mi,j,mj,ij⟩ := mass_pos.mp a
  obtain ⟨oi,xi⟩ := outer_label_mem.mp mi
  obtain ⟨oj,xj⟩ := outer_label_mem.mp mj
  exact ⟨⟨_,outer_triangle hx oi oj xi xj ij⟩,corner_mem.mpr (by simp),
    by simp [xi.ne,xj.ne,ij.ne]⟩

lemma outer_square_sites (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) (x : V) :
    (squareSites G (outerPoints G T) x).card ≤ 15 := by
  classical
  by_cases hx : x ∈ outerPoints G T
  swap
  · simp [squareSites,hx]
  obtain ⟨f,mf,cf⟩ := outer_incident_triangle h t hx
  let _ : Nonempty ↥(outerFaces G T) := ⟨f⟩
  have e (y : V) (hy : y ∈ squareSites G (outerPoints G T) x) :
      ∃ g ∈ (cornerFaces G T x).erase f, y ∈ g.val ∧ x ≠ y ∧ ¬ G.Adj x y := by
    obtain ⟨oy,_,i,oi,j,oj,q⟩ := mem_filter.mp hy
    let g : ↥(outerFaces G T) := ⟨_,outer_square h hx oi oj oy q.2.2.1 q.2.2.2.2.2.symm
      q.2.2.2.1.symm q.2.2.2.2.1 q.2.1 q.1⟩
    have mx : x ∈ g.val := by simp [g]
    have my : y ∈ g.val := by simp [g]
    have c := (corner_nonedge mx my q.1 (q.missing h)).1
    have n : g ≠ f := by intro b; rw [b,cf] at c; contradiction
    exact ⟨g,mem_erase.mpr ⟨n,corner_mem.mpr mx⟩,my,q.1,q.missing h⟩
  choose! g mg eg using e
  have a : Set.InjOn g ↑(squareSites G (outerPoints G T) x) := by
    intro i hi j hj eq
    obtain ⟨mi,ni,ai⟩ := eg i hi
    obtain ⟨mj,nj,aj⟩ := eg j hj
    have mx := corner_mem.mp (mem_erase.mp (mg i hi)).2
    rw [← eq] at mj
    by_contra n
    have l := (corner_nonedge mx mi ni ai).2
    have k : j ∈ ((g i).val.erase x).erase i :=
      mem_erase.mpr ⟨Ne.symm n,mem_erase.mpr ⟨nj.symm,mj⟩⟩
    rw [← l] at k
    exact aj (mem_filter.mp k).2
  have b := card_le_card_of_injOn g (fun y hy => mg y hy) a
  rw [card_erase_of_mem mf] at b
  have c := (outer_face_counts h t hx).1
  omega

theorem outer_trace_bound : OuterTraceBound := by
  intro V _ _ G _ h T t
  have a := site_trace_bound h (outerPoints G T) 15 (outer_square_sites h t)
  rwa [(outer_mode_ranks h T t).2.2] at a

theorem outer_square_sixty (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (a : fringeConstants G T = ⊥) :
    finrank ℚ (siteSquares G (outerPoints G T)) ≤ 60 := by
  have e := outer_trace_bound h T t
  rw [a,finrank_bot] at e
  omega

lemma fringe_disjoint_neighbor (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (i : ↥(triangleFringe G T)) :
    ∃ j ∈ (fringeGraph G T).neighborFinset i,
      Disjoint ((fringeGraph G T).neighborFinset i) ((fringeGraph G T).neighborFinset j) := by
  let B := fringeGraph G T
  let N := B.neighborFinset i
  by_contra! p
  have a (j) (m : j ∈ N) : hit B N j = 1 := by
    have d : 0 < (N ∩ B.neighborFinset j).card :=
      card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (p j m))
    have c : (N ∩ B.neighborFinset j).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro u a v b
      obtain ⟨iu,ju⟩ := mem_inter.mp a
      obtain ⟨iv,jv⟩ := mem_inter.mp b
      apply Subtype.ext
      exact Diagonal.unique h (x := i.val) (y := j.val) ((B.mem_neighborFinset _ _).mp m)
        ((B.mem_neighborFinset _ _).mp iu) ((B.mem_neighborFinset _ _).mp ju)
        ((B.mem_neighborFinset _ _).mp iv) ((B.mem_neighborFinset _ _).mp jv)
    rw [hit_eq]
    omega
  have e := Rigidity.mass_even B N
  rw [mass,sum_congr rfl a,sum_const,fringe_regular h t] at e
  obtain ⟨b,hb⟩ := e
  norm_num at hb
  omega

lemma fringe_projection_cap (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (i : ↥(triangleFringe G T)) : faceMass (fringeConstants G T) i ≤ 5/36 := by
  let H := fringeConstants G T
  let U := triangleFringe G T
  let B := fringeGraph G T
  let f := faceColumn H i
  let c := faceMass H i
  obtain ⟨j,mj,p⟩ := fringe_disjoint_neighbor h t i
  let D := B.neighborFinset i ∪ B.neighborFinset j
  have n : D.card = 6 := by
    rw [card_union_of_disjoint p,fringe_regular h t,fringe_regular h t]
  have z (u) (mu : u ∈ D) : f.val u = c := by
    have ij : f.val i = f.val j := f.property.2 i j ((B.mem_neighborFinset _ _).mp mj)
    rcases mem_union.mp mu with a|a
    · exact (f.property.2 i u ((B.mem_neighborFinset _ _).mp a)).symm
    · exact ((f.property.2 j u ((B.mem_neighborFinset _ _).mp a)).symm.trans ij.symm)
  have e : ∑ u, (f.val u + 1/36)^2 = c + 1/36 := by
    have a (u) : (f.val u + 1/36)^2 = f.val u ^ 2 + (1/18)*f.val u + 1/1296 := by ring
    have d : ∑ u, f.val u = 0 := f.property.1
    have g : ∑ u, f.val u ^ 2 = c := faceMass_energy H i
    rw [sum_congr rfl fun u _ => a u,sum_add_distrib,sum_add_distrib,g,← mul_sum,d,
      sum_const,card_univ,Fintype.card_coe,fringe_size h t,nsmul_eq_mul]
    norm_num
  have a : ∑ u ∈ D, (f.val u + 1/36)^2 ≤ ∑ u, (f.val u + 1/36)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ D) fun _ _ _ => sq_nonneg _
  rw [e,sum_congr rfl fun u m => congrArg (fun x : ℚ => (x + 1/36)^2) (z u m),sum_const,n,
    nsmul_eq_mul] at a
  push_cast at a
  change c ≤ _
  nlinarith [sq_nonneg (c-5/36)]

theorem fringe_constants_five (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    finrank ℚ (fringeConstants G T) ≤ 5 := by
  have e := sum_le_sum (s := univ) fun i _ => fringe_projection_cap h t i
  rw [faceMass_sum,sum_const,card_univ,Fintype.card_coe,fringe_size h t,nsmul_eq_mul] at e
  norm_num at e
  exact_mod_cast e

theorem outer_square_ninety_seven (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    finrank ℚ (siteSquares G (outerPoints G T)) ≤ 97 := by
  have a := fringe_constants_five h t
  have b := outer_trace_bound h T t
  omega

end Conway99.Correspondence
