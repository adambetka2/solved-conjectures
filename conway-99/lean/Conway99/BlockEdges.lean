module

public import Conway99.BlockTests
public import Conway99.FaceWeights
public import Conway99.CornerSpace
public import Conway99.BalancedRestriction

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport TriangleForest CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Q W : Matrix V V ℚ} {T : Submodule ℚ (Matrix V V ℚ)} {x y z : V}

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G

lemma close_edge_row (h : G.IsSRGWith 99 14 1 2) (q : Q ∈ closeSpace G) (e : G.Adj x y)
    (f : G.Adj x z) (g : G.Adj y z) : (Q * A) y x = Q y y + Q y z := by
  rw [_root_.SimpleGraph.mul_adjMatrix_apply,← sum_pair (f := fun w => Q y w) g.ne]
  symm
  refine sum_subset ?_ fun w m n => ?_
  · intro w m
    rcases mem_insert.mp m with rfl | m
    · simpa using e
    · rw [mem_singleton.mp m]
      simpa using f
  have a : G.Adj x w := by simpa using m
  simp only [mem_insert,mem_singleton,not_or] at n
  exact q.2 (Ne.symm n.1) fun b => n.2 (Diagonal.unique h e a b f g)

lemma close_part_pair (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm) (p : P X = 0)
    (c : A * X = X * A) (w : W ∈ skewEdges G) :
    (closeProjection G X * commutator G W).trace = 0 := by
  let Q := closeProjection G X
  let B := boundary G W
  have q : Q ∈ closeSpace G := close_proj.map_mem X
  have b : Opposed G B := boundary_signs h W
  have d := boundary_close h w
  have i : (X * commutator G W).trace = 0 := by
    rw [commutator_apply,Matrix.mul_sub,trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
      trace_mul_comm (X * W),← Matrix.mul_assoc,c,sub_self]
  have j : (X * B).trace = 0 := by rw [← sign_test h b,p,Matrix.zero_mul,trace_zero]
  have k : (Q * B).trace = 0 := by
    have o : P Q = 0 := equal_projection_zero h q.1 fun i a j b' r => by
      rw [q.2 r.1 (r.missing h),q.2 r.2.1 (r.rot.missing h)]
    rw [← sign_test h b,o,Matrix.zero_mul,trace_zero]
  have l : (X * (commutator G W - B)).trace = (Q * (commutator G W - B)).trace := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases r : i = j ∨ G.Adj i j
    · rw [show Q i j = X i j from close_entry s r]
    rw [not_or] at r
    rw [d.2 (Ne.symm r.1) fun a => r.2 a.symm,mul_zero,mul_zero]
  rw [Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,i,j,k] at l
  linarith

theorem corner_balance (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm) (p : P X = 0)
    (c : A * X = X * A) (e : G.Adj x y) (f : G.Adj x z) (g : G.Adj y z) :
    X x x + X x z = X y y + X y z := by
  let Q := closeProjection G X
  have q : Q ∈ closeSpace G := close_proj.map_mem X
  have t := close_part_pair h s p c (dart_mem e)
  have r (W : Matrix V V ℚ) : (Q * commutator G W).trace = ((Q * A - A * Q) * W).trace := by
    rw [commutator_apply,Matrix.mul_sub,trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
      trace_mul_comm (Q * W),← Matrix.mul_assoc,Matrix.sub_mul,trace_sub]
  have m (i j : V) : (A * Q) i j = (Q * A) j i := by
    have a := congrFun (congrFun (transpose_mul Q A) i) j
    rw [q.1.eq,TriangleForest.adjMatrix_transpose] at a
    exact a.symm
  rw [r,dartSkew,Matrix.mul_sub,trace_sub,trace_mul_comm _ (Matrix.single x y _),
    trace_mul_comm _ (Matrix.single y x _),trace_single_mul,trace_single_mul,one_smul,one_smul,
    Matrix.sub_apply,Matrix.sub_apply,m,m,close_edge_row h q e f g,close_edge_row h q e.symm g f] at t
  have u (i j : V) (a : i = j ∨ G.Adj i j) : Q i j = X i j := close_entry s a
  rw [u y y (.inl rfl),u y z (.inr g),u x x (.inl rfl),u x z (.inr f)] at t
  linarith

lemma remainder_commutes (t : T ≤ negativeBlock G) (p : X ∈ blockRemainder G T) :
    A * X = X * A := by
  have k {Y : Matrix V V ℚ} {r : ℚ} (s : Y.IsSymm) (e : Y * A = r • Y) : A * Y = Y * A := by
    have a := congrArg transpose e
    rw [transpose_mul,TriangleForest.adjMatrix_transpose,s.eq,transpose_smul,s.eq] at a
    rw [a,e]
  obtain ⟨U,u,W,w,rfl⟩ := Submodule.mem_sup.mp p.1
  obtain ⟨a,b⟩ := positive_iff_block.mp u
  obtain ⟨c,d⟩ := negative_iff_block.mp (t w)
  rw [Matrix.mul_add,Matrix.add_mul,k a b,k c d]

theorem triangle_rows (h : G.IsSRGWith 99 14 1 2) (t : T ≤ negativeBlock G)
    (p : X ∈ blockRemainder G T) (e : G.Adj x y) (f : G.Adj x z) (g : G.Adj y z) :
    X x x + X x y + X x z = X y x + X y y + X y z := by
  have s : X.IsSymm := block_symm t p.1
  have a := corner_balance h s p.2 (remainder_commutes t p) e f g
  have b := s.apply x y
  linarith

def triangleTotals (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℚ →ₗ[ℚ] (Face G → ℚ) where
  toFun X L := ∑ i ∈ L.val, ∑ j ∈ L.val, X i j
  map_add' := by intro X Y; ext L; simp [sum_add_distrib]
  map_smul' := by intro r X; ext L; simp [mul_sum]

def zeroEdgeBlock (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Submodule ℚ (Matrix V V ℚ) :=
  farMode G 3 ⊓ LinearMap.ker (signProjection G)

theorem zero_edge_iff (h : G.IsSRGWith 99 14 1 2) :
    X ∈ zeroEdgeBlock G ↔ X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ ⦃i j⦄, G.Adj i j → X i j = 0) ∧
      X * A = (3 : ℚ) • X ∧ ∀ ⦃i a j b⦄, circuit G i a j b → X i j = X a b := by
  constructor
  · intro p
    obtain ⟨s,d,e,f⟩ := far_mode_iff.mp p.1
    exact ⟨s,d,e,f,fun _ _ _ _ => zero_projection_equal h s p.2⟩
  rintro ⟨s,d,e,f,g⟩
  exact ⟨far_mode_iff.mpr ⟨s,d,e,f⟩,equal_projection_zero h s g⟩

lemma totals_row (h : G.IsSRGWith 99 14 1 2) (t : T ≤ negativeBlock G)
    (p : X ∈ blockRemainder G T) (k : triangleTotals G X = 0) (e : G.Adj x y)
    (f : G.Adj x z) (g : G.Adj y z) : X x x + X x y + X x z = 0 := by
  have a := congrFun k ⟨{x,y,z},_root_.SimpleGraph.mem_cliqueFinset_iff.mpr
    (_root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨e,f,g⟩)⟩
  have b := triangle_rows h t p e f g
  have c := triangle_rows h t p f e g.symm
  have s : X.IsSymm := block_symm t p.1
  change ∑ i ∈ ({x,y,z} : Finset V), ∑ j ∈ ({x,y,z} : Finset V), X i j = 0 at a
  simp only [sum_insert (show x ∉ ({y,z} : Finset V) by simp [e.ne,f.ne]),
    sum_insert (show y ∉ ({z} : Finset V) by simp [g.ne]),sum_singleton] at a
  have u := s.apply x y
  have v := s.apply x z
  have w := s.apply y z
  linarith

theorem totals_zero (h : G.IsSRGWith 99 14 1 2) (p : X ∈ blockRemainder G ⊥)
    (k : triangleTotals G X = 0) : X ∈ zeroEdgeBlock G := by
  obtain ⟨s,m,q⟩ := (single_block_iff h).mp p
  have r {x y z : V} (e : G.Adj x y) (f : G.Adj x z) (g : G.Adj y z) :=
    totals_row h bot_le p k e f g
  have d (x : V) : X x x = 0 := by
    have a : ∑ y ∈ G.neighborFinset x, X x y = 3 * X x x := by
      have b := congrFun (congrFun m x) x
      rwa [_root_.SimpleGraph.mul_adjMatrix_apply] at b
    have b : ∑ y ∈ G.neighborFinset x, X x (mate h x y) = ∑ y ∈ G.neighborFinset x, X x y := by
      refine sum_nbij' (fun y => mate h x y) (fun y => mate h x y) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · exact fun y a => by simpa using (mate_adj h (by simpa using a)).1
      · exact fun y a => by simpa using (mate_adj h (by simpa using a)).1
      all_goals exact fun y a => mate_mate h (by simpa using a)
    have c : ∑ y ∈ G.neighborFinset x, (X x x + X x y + X x (mate h x y)) = 0 :=
      sum_eq_zero fun y a => by
        have e : G.Adj x y := by simpa using a
        exact r e (mate_adj h e).1 (mate_adj h e).2
    rw [sum_add_distrib,sum_add_distrib,b,a,sum_const,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,nsmul_eq_mul] at c
    norm_num at c
    linarith
  refine (zero_edge_iff h).mpr ⟨s,d,?_,m,q⟩
  intro x y e
  obtain ⟨z,f,g⟩ := Diagonal.triangle h e
  have a := r e f g
  have b := r e.symm g f
  have c := r f.symm g.symm e
  rw [d] at a b c
  have u := s.apply x y
  have v := s.apply x z
  have w := s.apply y z
  linarith

theorem single_block_edges (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (blockRemainder G ⊥) ≤ 231 + finrank ℚ (zeroEdgeBlock G) := by
  have a := restrict_rank (blockRemainder G ⊥) (triangleTotals G)
  have b := ((blockRemainder G ⊥).map (triangleTotals G)).finrank_le
  rw [finrank_pi,face_count h] at b
  have c := Submodule.finrank_mono (show blockRemainder G ⊥ ⊓ LinearMap.ker (triangleTotals G) ≤
    zeroEdgeBlock G from fun X p => totals_zero h p.1 p.2)
  omega

theorem zero_edge_bound (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) ≤ 825 + finrank ℚ (zeroEdgeBlock G) := by
  have a := single_block_bound h
  have b := single_block_edges h
  omega

end Conway99.Correspondence
