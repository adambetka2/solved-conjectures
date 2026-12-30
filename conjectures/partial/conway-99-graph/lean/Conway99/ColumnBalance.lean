module

public import Conway99.ColumnExtension
public import Conway99.WindowTurns
public import Conway99.GridThreshold

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport CornerForms TriangleForest Diagonal Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {s : ℕ} {w : Fin s → V} {W : Matrix V V ℚ}

def hiddenColumns (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (w : Fin s → V) :
    Submodule ℚ (Matrix V V ℚ) :=
  squareSpace G ⊓ LinearMap.ker (readRows w)

def farFaces (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (w : Fin s → V) : Finset (Face G) :=
  univ.filter fun L => ∀ i, L ∉ nearFaces G (w i)

theorem column_balance (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) (l : s ≤ 7) :
    84 * s + finrank ℚ (hiddenColumns G w) =
      s * s + finrank ℚ (squareSpace G) + finrank ℚ (unfilledColumns G w) := by
  have a := Submodule.finrank_quotient_add_finrank
    ((columnReadings G w).comap (columnData G w).subtype)
  have b : finrank ℚ ((columnReadings G w).comap (columnData G w).subtype) =
      finrank ℚ (columnReadings G w) := by
    rw [← Submodule.finrank_map_subtype_eq (columnData G w),Submodule.map_comap_subtype,
      inf_eq_right.mpr (readings_data h)]
  have c := column_law h r l
  have d := image_dimension (squareSpace G) (readRows w)
  change finrank ℚ (unfilledColumns G w) + _ = _ at a
  change finrank ℚ (columnReadings G w) + finrank ℚ (hiddenColumns G w) = _ at d
  omega

lemma far_turn_hidden (h : G.IsSRGWith 99 14 1 2) (p : W ∈ turns G)
    (z : ∀ i j a, G.Adj (w a) i → W i j = 0) : boundary G W ∈ hiddenColumns G w := by
  refine ⟨(turns_signs h p).2,LinearMap.mem_ker.mpr (funext fun a => funext fun j => ?_)⟩
  change boundary G W (w a) j = 0
  have own (t : V) : W (w a) t = 0 := by
    by_cases e : G.Adj (w a) t
    · rw [skew_apply p.1,z t _ a e,neg_zero]
    · exact p.1.2 e
  rw [(turns_signs h p).1,commutator_apply,Matrix.sub_apply,
    _root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.mul_adjMatrix_apply,
    sum_eq_zero fun t m => z t j a ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m),
    sum_eq_zero fun t _ => own t,sub_zero]

theorem far_hidden (h : G.IsSRGWith 99 14 1 2) :
    #(farFaces G w) ≤ finrank ℚ (hiddenColumns G w) := by
  obtain ⟨c⟩ := corners_exist G
  let N := (farFaces G w)ᶜ
  let K := turns G ⊓ LinearMap.ker (measureTurns c N)
  have a := restrict_rank (turns G) (measureTurns c N)
  have b := (turns G |>.map (measureTurns c N)).finrank_le
  rw [finrank_pi,Fintype.card_coe] at b
  rw [turns_dimension h] at a
  have n : #N + #(farFaces G w) = 231 := (card_compl_add_card _).trans (face_count h)
  have k : K ⊓ LinearMap.ker (boundary G) = ⊥ := by
    apply bot_unique
    rintro W ⟨p,q⟩
    have t : boundary G W = 0 := q
    rw [(turns_signs h p.1).1] at t
    exact (Submodule.mem_bot ℚ).mpr (skew_commuting_zero h p.1.1 t)
  have d := restrict_rank K (boundary G)
  rw [k,finrank_bot,add_zero] at d
  have e : K.map (boundary G) ≤ hiddenColumns G w := by
    rintro _ ⟨W,⟨p,q⟩,rfl⟩
    refine far_turn_hidden h p fun i j t f => ?_
    by_cases g : G.Adj i j
    · obtain ⟨u,x,y⟩ := Diagonal.triangle h g
      let L : Face G := ⟨{i,j,u},_root_.SimpleGraph.mem_cliqueFinset_iff.mpr
        (_root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨g,x,y⟩)⟩
      have m : L ∈ N := by
        refine mem_compl.mpr fun o => (mem_filter.mp o).2 t ?_
        simp only [nearFaces,mem_filter,mem_univ,true_and,Diagonal.hit_pos]
        exact ⟨i,by simp [L],f⟩
      have v : measureTurns c N W = 0 := q
      exact turn_triangle_zero h c p L (congrFun v ⟨L,m⟩) i j (by simp [L]) (by simp [L])
    · exact p.1.2 g
  have f := Submodule.finrank_mono e
  change _ + finrank ℚ K = _ at a
  omega

theorem far_bound (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) (l : s ≤ 7) :
    84 * s + #(farFaces G w) ≤
      s * s + finrank ℚ (squareSpace G) + finrank ℚ (unfilledColumns G w) := by
  have a := column_balance h r l
  have b := far_hidden h (w := w)
  omega

def outerVertices (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (w : Fin s → V) : Finset V :=
  univ.filter fun x => ∀ i, x ≠ w i ∧ ¬ G.Adj (w i) x

lemma outer_iff {x : V} : x ∈ outerVertices G w ↔ ∀ i, x ≠ w i ∧ ¬ G.Adj (w i) x := by
  simp only [outerVertices,mem_filter,mem_univ,true_and]

lemma Separated.cons (r : Separated G w) {x : V} (m : x ∈ outerVertices G w) :
    Separated G (Fin.cons x w : Fin (s+1) → V) := by
  have f := outer_iff.mp m
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro n
  · exact (n rfl).elim
  · simp only [Fin.cons_zero,Fin.cons_succ]
    exact ⟨(f j).1,fun e => (f j).2 e.symm⟩
  · simp only [Fin.cons_zero,Fin.cons_succ]
    exact ⟨(f i).1.symm,(f i).2⟩
  · simp only [Fin.cons_succ]
    exact r i j fun e => n (congrArg Fin.succ e)

lemma triple_sees (h : G.IsSRGWith 99 14 1 2) {v a b : V} (va : b ≠ a ∧ ¬ G.Adj b a)
    (x : v ≠ a ∧ ¬ G.Adj v a) (y : v ≠ b ∧ ¬ G.Adj v b) :
    3 ≤ #(G.neighborFinset v ∩ (G.neighborFinset a ∪ G.neighborFinset b)) := by
  have p : #(G.neighborFinset v ∩ G.neighborFinset a) = 2 := two h (mem_across.mpr x)
  have q : #(G.neighborFinset v ∩ G.neighborFinset b) = 2 := two h (mem_across.mpr y)
  have t : #((G.neighborFinset v ∩ G.neighborFinset a) ∩
      (G.neighborFinset v ∩ G.neighborFinset b)) ≤ 1 := by
    by_contra! o
    obtain ⟨i,mi,j,mj,n⟩ := one_lt_card.mp o
    simp only [mem_inter,_root_.SimpleGraph.mem_neighborFinset] at mi mj
    by_cases e : G.Adj i j
    · exact x.1 (Diagonal.unique h e mi.1.1.symm mj.1.1.symm mi.1.2.symm mj.1.2.symm)
    · have c : #(G.neighborFinset i ∩ G.neighborFinset j) = 2 := two h (mem_across.mpr ⟨n,e⟩)
      have d : ({v,a,b} : Finset V) ⊆ G.neighborFinset i ∩ G.neighborFinset j := by
        intro k m
        simp only [mem_insert,mem_singleton] at m
        simp only [mem_inter,_root_.SimpleGraph.mem_neighborFinset]
        rcases m with rfl | rfl | rfl
        · exact ⟨mi.1.1.symm,mj.1.1.symm⟩
        · exact ⟨mi.1.2.symm,mj.1.2.symm⟩
        · exact ⟨mi.2.2.symm,mj.2.2.symm⟩
      have f := card_le_card d
      rw [card_eq_three.mpr ⟨v,a,b,x.1,y.1,va.1.symm,rfl⟩,c] at f
      omega
  have u := card_union_add_card_inter (G.neighborFinset v ∩ G.neighborFinset a)
    (G.neighborFinset v ∩ G.neighborFinset b)
  rw [inter_union_distrib_left]
  omega

lemma outer_degree (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) (l : 2 ≤ s) {x : V}
    (m : x ∈ outerVertices G w) : #(G.neighborFinset x ∩ outerVertices G w) ≤ 11 := by
  have f := outer_iff.mp m
  let i : Fin s := ⟨0,by omega⟩
  let j : Fin s := ⟨1,by omega⟩
  have n : i ≠ j := by simp [i,j]
  have t := triple_sees h (r j i n.symm) ⟨(f i).1,fun e => (f i).2 e.symm⟩
    ⟨(f j).1,fun e => (f j).2 e.symm⟩
  have d : Disjoint (G.neighborFinset x ∩ outerVertices G w)
      (G.neighborFinset x ∩ (G.neighborFinset (w i) ∪ G.neighborFinset (w j))) := by
    refine disjoint_left.mpr fun k a b => ?_
    have o := outer_iff.mp (mem_inter.mp a).2
    rcases mem_union.mp (mem_inter.mp b).2 with e | e
    · exact (o i).2 ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp e)
    · exact (o j).2 ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp e)
  have c := card_union_of_disjoint d
  have e := card_le_card (union_subset inter_subset_left inter_subset_left :
    G.neighborFinset x ∩ outerVertices G w ∪
      G.neighborFinset x ∩ (G.neighborFinset (w i) ∪ G.neighborFinset (w j)) ⊆ G.neighborFinset x)
  rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq] at e
  omega

lemma far_outer {L : Face G} (m : L ∈ farFaces G w) : L.val ⊆ outerVertices G w := by
  intro x p
  refine outer_iff.mpr fun i => ?_
  have f : ¬ 0 < hit G L.val (w i) := fun k =>
    (mem_filter.mp m).2 i (mem_filter.mpr ⟨mem_univ _,k⟩)
  have g : ¬ G.Adj (w i) x := fun e => f (Diagonal.hit_pos.mpr ⟨x,p,e⟩)
  refine ⟨fun e => ?_,g⟩
  subst e
  have c : 1 < #L.val := by rw [(triangle_face L).card_eq]; norm_num
  obtain ⟨y,q,n⟩ := exists_mem_ne c (w i)
  exact f (Diagonal.hit_pos.mpr ⟨y,q,(triangle_face L).1 p q n.symm⟩)

lemma far_met (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) (l : 2 ≤ s) {L : Face G}
    (m : L ∈ farFaces G w) :
    #((outerVertices G w).filter fun x => L ∈ nearFaces G x) ≤ 30 := by
  have o := far_outer m
  have c : #L.val = 3 := (triangle_face L).card_eq
  have sub : ((outerVertices G w).filter fun x => L ∈ nearFaces G x) ⊆
      L.val ∪ L.val.biUnion fun a => (G.neighborFinset a ∩ outerVertices G w) \ L.val := by
    intro x p
    obtain ⟨q,k⟩ := mem_filter.mp p
    obtain ⟨a,e,f⟩ := Diagonal.hit_pos.mp (mem_filter.mp k).2
    by_cases g : x ∈ L.val
    · exact mem_union_left _ g
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a,e,mem_sdiff.mpr ⟨mem_inter.mpr
        ⟨(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr f.symm,q⟩,g⟩⟩)
  have each (a : V) (e : a ∈ L.val) :
      #((G.neighborFinset a ∩ outerVertices G w) \ L.val) ≤ 9 := by
    have d := outer_degree h r l (o e)
    have t : L.val.erase a ⊆ (G.neighborFinset a ∩ outerVertices G w) ∩ L.val := by
      intro k p
      obtain ⟨n,q⟩ := mem_erase.mp p
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((triangle_face L).1 e q n.symm),o q⟩,q⟩
    have u := card_le_card t
    rw [card_erase_of_mem e,c] at u
    have v := card_sdiff_add_card_inter (G.neighborFinset a ∩ outerVertices G w) L.val
    omega
  have a := card_le_card sub
  have b := card_union_le L.val
    (L.val.biUnion fun a => (G.neighborFinset a ∩ outerVertices G w) \ L.val)
  have d := card_biUnion_le_card_mul L.val
    (fun a => (G.neighborFinset a ∩ outerVertices G w) \ L.val) 9 each
  rw [c] at b d
  omega

lemma far_step (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) (l : 2 ≤ s) {n o k : ℕ}
    (a : n ≤ #(farFaces G w)) (b : o ≤ #(outerVertices G w)) (c : k * o < n * (o - 30))
    (d : 30 ≤ o) (e : k ≤ n) : ∃ x ∈ outerVertices G w,
      k + 1 ≤ #(farFaces G (Fin.cons x w : Fin (s+1) → V)) := by
  by_contra! u
  have cut (x : V) : farFaces G (Fin.cons x w : Fin (s+1) → V) =
      (farFaces G w).filter fun L => L ∉ nearFaces G x := by
    ext L
    simp only [farFaces,mem_filter,mem_univ,true_and,Fin.forall_fin_succ,Fin.cons_zero,
      Fin.cons_succ]
    exact and_comm
  have t : ∑ x ∈ outerVertices G w, #((farFaces G w).filter fun L => L ∉ nearFaces G x) =
      ∑ L ∈ farFaces G w, #((outerVertices G w).filter fun x => L ∉ nearFaces G x) := by
    simp only [card_filter]
    exact sum_comm
  have p : ∑ x ∈ outerVertices G w, #((farFaces G w).filter fun L => L ∉ nearFaces G x) ≤
      #(outerVertices G w) * k := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun x m => ?_
    rw [← cut]
    exact Nat.lt_succ_iff.mp (u x m)
  have q : #(farFaces G w) * (#(outerVertices G w) - 30) ≤
      ∑ L ∈ farFaces G w, #((outerVertices G w).filter fun x => L ∉ nearFaces G x) := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun L m => ?_
    have f := far_met h r l m
    have g := card_filter_add_card_filter_not (s := outerVertices G w) fun x => L ∈ nearFaces G x
    omega
  rw [t] at p
  have z := q.trans p
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le b
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le d
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le e
  rw [hi,hj] at z
  have w1 : o + i - 30 = y + i := by omega
  have w2 : o - 30 = y := by omega
  rw [w1] at z
  rw [w2] at c
  subst hv
  nlinarith [Nat.zero_le (v * i),Nat.zero_le (j * (y + i))]

lemma outer_step (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) (l : 2 ≤ s) {x : V}
    (m : x ∈ outerVertices G w) :
    #(outerVertices G w) ≤ #(outerVertices G (Fin.cons x w : Fin (s+1) → V)) + 12 := by
  have sub : outerVertices G w ⊆ outerVertices G (Fin.cons x w : Fin (s+1) → V) ∪
      insert x (G.neighborFinset x ∩ outerVertices G w) := by
    intro y p
    by_cases a : y = x
    · exact mem_union_right _ (mem_insert.mpr (.inl a))
    by_cases b : G.Adj x y
    · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr
        ⟨(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr b,p⟩))
    refine mem_union_left _ (outer_iff.mpr fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact ⟨a,b⟩
    · simp only [Fin.cons_succ]
      exact outer_iff.mp p i
  have a := card_le_card sub
  have b := card_union_le (outerVertices G (Fin.cons x w : Fin (s+1) → V))
    (insert x (G.neighborFinset x ∩ outerVertices G w))
  have c := card_insert_le x (G.neighborFinset x ∩ outerVertices G w)
  have d := outer_degree h r l m
  omega

lemma pair_far (h : G.IsSRGWith 99 14 1 2) {w : Fin 2 → V} (r : Separated G w) :
    #(farFaces G w) = 85 := by
  have n := r 0 1 (by decide)
  have g := near_faces_gram h (w 0) (w 1)
  have i : ((#(nearFaces G (w 0) ∩ nearFaces G (w 1)) : ℕ) : ℤ) = 36 := by
    rw [← mark_sum]
    norm_num [edge,n.1,n.2] at g
    rw [← g]
    refine sum_congr rfl fun L _ => ?_
    by_cases a : L ∈ nearFaces G (w 0) <;> by_cases b : L ∈ nearFaces G (w 1) <;> simp [a,b,mark]
  have e : farFaces G w = (nearFaces G (w 0) ∪ nearFaces G (w 1))ᶜ := by
    ext L
    simp only [farFaces,mem_filter,mem_univ,true_and,Fin.forall_fin_two,mem_compl,mem_union,
      not_or]
  have u := card_union_add_card_inter (nearFaces G (w 0)) (nearFaces G (w 1))
  rw [near_faces_count h,near_faces_count h] at u
  have c := card_compl (nearFaces G (w 0) ∪ nearFaces G (w 1))
  rw [face_count h] at c
  rw [e,c]
  omega

lemma pair_outer (h : G.IsSRGWith 99 14 1 2) {w : Fin 2 → V} (r : Separated G w) :
    71 ≤ #(outerVertices G w) := by
  have sub : (univ : Finset V) ⊆ outerVertices G w ∪
      ({w 0,w 1} ∪ (G.neighborFinset (w 0) ∪ G.neighborFinset (w 1))) := by
    intro x _
    by_cases a : x = w 0
    · simp [a]
    by_cases b : x = w 1
    · simp [b]
    by_cases c : G.Adj (w 0) x
    · simp [c]
    by_cases d : G.Adj (w 1) x
    · simp [d]
    exact mem_union_left _ (outer_iff.mpr (Fin.forall_fin_two.mpr ⟨⟨a,c⟩,b,d⟩))
  have a := card_le_card sub
  have b := card_union_le (outerVertices G w)
    ({w 0,w 1} ∪ (G.neighborFinset (w 0) ∪ G.neighborFinset (w 1)))
  have c := card_union_le ({w 0,w 1} : Finset V) (G.neighborFinset (w 0) ∪ G.neighborFinset (w 1))
  have d := card_union_add_card_inter (G.neighborFinset (w 0)) (G.neighborFinset (w 1))
  have e := card_le_two (a := w 0) (b := w 1)
  rw [r.shared h (by decide),_root_.SimpleGraph.card_neighborFinset_eq_degree,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq,h.regular.degree_eq] at d
  rw [card_univ,h.card] at a
  omega

theorem four_far (h : G.IsSRGWith 99 14 1 2) :
    ∃ w : Fin 4 → V, Separated G w ∧ 25 ≤ #(farFaces G w) := by
  obtain ⟨w,r⟩ := separated_exists h 2 (by norm_num)
  have o := pair_outer h r
  obtain ⟨x,m,f⟩ := far_step h r le_rfl (n := 85) (o := 71) (k := 49)
    (pair_far h r).ge o (by norm_num) (by norm_num) (by norm_num)
  have t := r.cons m
  have u := outer_step h r le_rfl m
  obtain ⟨y,n,g⟩ := far_step h t (by norm_num) (n := 50) (o := 59) (k := 24) f (by omega)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,t.cons n,g⟩

theorem four_criterion (h : G.IsSRGWith 99 14 1 2) {w : Fin 4 → V} (r : Separated G w) :
    320 ≤ finrank ℚ (squareSpace G) ↔
      finrank ℚ (unfilledColumns G w) ≤ finrank ℚ (hiddenColumns G w) := by
  have a := column_balance h r (by norm_num)
  omega

theorem four_columns (h : G.IsSRGWith 99 14 1 2) : ∃ w : Fin 4 → V, Separated G w ∧
    345 ≤ finrank ℚ (squareSpace G) + finrank ℚ (unfilledColumns G w) ∧
      (finrank ℚ (unfilledColumns G w) ≤ 25 → 320 ≤ finrank ℚ (squareSpace G)) := by
  obtain ⟨w,r,f⟩ := four_far h
  have a := far_bound h r (by norm_num)
  exact ⟨w,r,by omega,fun u => by omega⟩

theorem twenty_periods (h : G.IsSRGWith 99 14 1 2) :
    320 ≤ finrank ℚ (squareSpace G) ↔
      22 + finrank ℚ (edgeKernel G) ≤ finrank ℚ (periodSpace G) := by
  have a := period_rank h
  omega

theorem grids_or_blocked (h : G.IsSRGWith 99 14 1 2) :
    320 ≤ finrank ℚ (squareSpace G) ∨ #(Diagonal.grids G) ≤ 31 ∧
      ∃ w : Fin 4 → V, Separated G w ∧ 26 ≤ finrank ℚ (unfilledColumns G w) := by
  obtain ⟨w,r,a,_⟩ := four_columns h
  have b := threshold_lower h
  by_cases c : 320 ≤ finrank ℚ (squareSpace G)
  · exact .inl c
  · exact .inr ⟨by omega,w,r,by omega⟩

end Conway99.Correspondence
