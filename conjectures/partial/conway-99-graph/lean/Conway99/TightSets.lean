module

public import Conway99.GridResidue
public import Conway99.PeriodGrids
public import Conway99.CornerSpace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport TriangleForest
open CornerForms (mate mate_adj mate_mate)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {X : Matrix V V ℚ} {a b : ℕ}

structure Tight (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (a b : ℕ) :
    Prop where
  inside : ∀ i ∈ S, (G.neighborFinset i ∩ S).card = a
  outside : ∀ i ∉ S, (G.neighborFinset i ∩ S).card = b
  closed : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → ∀ t, G.Adj i t → G.Adj j t → t ∈ S

lemma Tight.load (p : Tight G S a b) (i : V) :
    ∑ j ∈ G.neighborFinset i, marker S j = ((a : ℚ) - b) * marker S i + b := by
  have e : ∑ j ∈ G.neighborFinset i, marker S j = ((G.neighborFinset i ∩ S).card : ℚ) := by
    unfold marker
    rw [sum_boole,filter_mem_eq_inter]
  rw [e]
  by_cases m : i ∈ S
  · rw [p.inside i m]
    simp [marker,m]
  · rw [p.outside i m]
    simp [marker,m]

lemma Tight.third (p : Tight G S a b) {i j t : V} (e : G.Adj i j) (x : G.Adj i t)
    (y : G.Adj j t) : marker S i * marker S t = marker S i * marker S j := by
  by_cases mi : i ∈ S
  · have k : t ∈ S ↔ j ∈ S := ⟨fun mt => p.closed i mi t mt x j e y.symm,
      fun mj => p.closed i mi j mj e t x y⟩
    simp [marker,k]
  · simp [marker,mi]

lemma Tight.edge_sum (h : G.IsSRGWith 99 14 1 2) (q : Tight G S a b) (p : X ∈ thinEdges G) :
    (gridMatrix S * X).trace = 0 := by
  obtain ⟨m,d,_,t⟩ := thin_characterization h p
  let f (b : G.Dart) := marker S b.fst * marker S b.snd * X b.fst b.snd
  have r (b : G.Dart) : f b + f (turn h b) + f (turn h (turn h b)) = 0 := by
    have u := q.third b.adj (tip_left h b) (tip_right h b)
    have v := q.third b.adj.symm (tip_right h b) (tip_left h b)
    have w := t b.adj (tip_left h b) (tip_right h b)
    have x : f (turn h (turn h b)) = marker S (tip h b) * marker S b.fst * X (tip h b) b.fst := by
      change marker S (turn h (turn h b)).fst * marker S (turn h (turn h b)).snd *
        X (turn h (turn h b)).fst (turn h (turn h b)).snd = _
      rw [turn_twice]
      rfl
    rw [x]
    change marker S b.fst * marker S b.snd * X b.fst b.snd +
      marker S b.snd * marker S (tip h b) * X b.snd (tip h b) + _ = 0
    rw [v,mul_comm (marker S (tip h b)),u,mul_comm (marker S b.snd)]
    linear_combination marker S b.fst * marker S b.snd * w
  have s : ∑ b, f b = 0 := by
    have q := rotation_sum (rotation h) f
    have z : (∑ b, (f b + f (rotation h b) + f (rotation h (rotation h b)))) = 0 :=
      sum_eq_zero fun b _ => r b
    linarith
  rw [trace_mul_comm,grid_trace]
  change (∑ b : G.Dart, marker S b.fst * marker S b.snd * X b.fst b.snd) = 0 at s
  rw [dart_totals G (fun i j => marker S i * marker S j * X i j)] at s
  rw [← s]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  symm
  refine Eq.trans (sum_subset (subset_univ _) fun j _ n => ?_)
    (sum_congr rfl fun j _ => by ring)
  have z : X i j = 0 := by
    by_cases e : i = j
    · exact e ▸ d i
    exact m.2 e fun a => n (by simpa using a)
  rw [z,mul_zero]

lemma Tight.shift (p : Tight G S a b) : shift G (gridMatrix S) =
    (2 * ((a : ℚ) - b) + 1) • gridMatrix S + (b : ℚ) • sideMatrix S := by
  ext i j
  rw [shift_apply]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    _root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.mul_adjMatrix_apply,
    gridMatrix,sideMatrix,Matrix.of_apply]
  rw [← sum_mul,← mul_sum,p.load i,p.load j]
  ring

theorem tight_sum_shift (h : G.IsSRGWith 99 14 1 2) (q : Tight G S a b) (p : X ∈ edgeShifts G) :
    (gridMatrix S * X).trace = 0 := by
  obtain ⟨B,b,rfl⟩ := p
  have u := dual_center h b.2 (by
    obtain ⟨_,d,z,_⟩ := thin_characterization h b
    rw [close_total b.1]
    have a : B.trace = 0 := by simp [Matrix.trace,d]
    have e : (B * G.adjMatrix ℚ).trace = 0 :=
      sum_eq_zero fun i _ => by rw [diag_apply,_root_.SimpleGraph.mul_adjMatrix_apply,z i]
    rw [a,e,add_zero])
  rw [← shift_pairing,q.shift,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,trace_add,trace_smul,
    trace_smul,q.edge_sum h b,side_trace b.1.1 u,smul_zero,smul_zero,add_zero]

theorem grid_tight (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G) : Tight G S 4 1 := by
  have e (i : V) : ((G.neighborFinset i ∩ S).card : ℚ) = 3 * marker S i + 1 := by
    rw [← grid_load h gs i]
    unfold marker
    rw [sum_boole,filter_mem_eq_inter]
  refine ⟨fun i m => ?_,fun i m => ?_,fun i mi j mj e t x y => ?_⟩
  · have t := e i
    rw [marker,ite_eq_left m] at t
    exact_mod_cast t.trans (by norm_num : (3 : ℚ) * 1 + 1 = 4)
  · have t := e i
    rw [marker,ite_eq_right m] at t
    exact_mod_cast t.trans (by norm_num : (3 : ℚ) * 0 + 1 = 1)
  · have w := grid_third h gs e x y
    by_contra k
    simp [marker,mi,mj,k] at w

theorem tight_sizes (h : G.IsSRGWith 99 14 1 2) (p : Tight G S a b) (n : S.Nonempty)
    (m : S ≠ univ) :
    (a = b + 3 ∧ S.card = 9 * b) ∨ (b = a + 4 ∧ 2 * S.card = 11 * b) := by
  obtain ⟨i,mi⟩ := n
  obtain ⟨j,mj⟩ : ∃ j, j ∉ S := by
    by_contra! k
    exact m (eq_univ_iff_forall.mpr k)
  have l : G.adjMatrix ℚ *ᵥ marker S = fun x => ((a : ℚ) - b) * marker S x + b := by
    funext x
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply]
    exact p.load x
  have c (x : V) : (G.neighborFinset x).card = 14 := by
    rw [G.card_neighborFinset_eq_degree,h.regular.degree_eq]
  have q (x : V) : ((a : ℚ) - b) * (((a : ℚ) - b) * marker S x + b) + 14 * b =
      12 * marker S x + 2 * S.card - (((a : ℚ) - b) * marker S x + b) := by
    have t := congrArg (fun M => (M *ᵥ marker S) x) (adjMatrix_sq_rat h)
    simp only [← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
      Matrix.one_mulVec,l,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      _root_.SimpleGraph.adjMatrix_mulVec_apply,sum_add_distrib,← mul_sum,p.load x,sum_const,c x,
      nsmul_eq_mul] at t
    have o : (onesMatrix V *ᵥ marker S) x = S.card := by
      simp [Matrix.mulVec,dotProduct,onesMatrix,marker]
    rw [o] at t
    push_cast at t
    linear_combination t
  have u := q i
  have v := q j
  rw [marker,ite_eq_left mi] at u
  rw [marker,ite_eq_right mj] at v
  have r : ((a : ℚ) - b - 3) * ((a : ℚ) - b + 4) = 0 := by linear_combination u - v
  rcases mul_eq_zero.mp r with r | r
  · left
    have e : (a : ℚ) = b + 3 := by linarith
    refine ⟨by exact_mod_cast e,?_⟩
    rw [e] at v
    have w : (S.card : ℚ) = 9 * b := by linarith
    exact_mod_cast w
  · right
    have e : (b : ℚ) = a + 4 := by linarith
    refine ⟨by exact_mod_cast e,?_⟩
    have f : (a : ℚ) - b = -4 := by linarith
    rw [f] at v
    have w : 2 * (S.card : ℚ) = 11 * b := by linarith
    exact_mod_cast w

lemma Tight.half (h : G.IsSRGWith 99 14 1 2) (p : Tight G S a b) {i : V} (n : i ∉ S) :
    b ≤ 7 := by
  let T := G.neighborFinset i ∩ S
  have e {j : V} (m : j ∈ T) : G.Adj i j := (G.mem_neighborFinset i j).mp (mem_inter.mp m).1
  have d : Disjoint T (T.image (mate h i)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have q := mate_adj h (e hj)
    exact n (p.closed j (mem_inter.mp hj).2 _ (mem_inter.mp hx).2 q.2 i (e hj).symm (e hx).symm)
  have c : (T.image (mate h i)).card = T.card := card_image_of_injOn fun x hx y hy q => by
    have t := congrArg (mate h i) q
    rwa [mate_mate h (e hx),mate_mate h (e hy)] at t
  have u : T ∪ T.image (mate h i) ⊆ G.neighborFinset i := by
    refine union_subset inter_subset_left fun x hx => ?_
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (G.mem_neighborFinset i _).mpr (mate_adj h (e hj)).1
  have w := card_le_card u
  rw [card_union_of_disjoint d,c,G.card_neighborFinset_eq_degree,h.regular.degree_eq,
    p.outside i n] at w
  omega

lemma Tight.even (h : G.IsSRGWith 99 14 1 2) (p : Tight G S a b) {i : V} (m : i ∈ S) :
    2 ∣ a := by
  have e {j : V} (q : j ∈ G.neighborFinset i ∩ S) : G.Adj i j :=
    (G.mem_neighborFinset i j).mp (mem_inter.mp q).1
  have t : (((G.neighborFinset i ∩ S).card : ℕ) : ZMod 2) = 0 := by
    rw [card_eq_sum_ones,Nat.cast_sum]
    refine sum_involution (fun j _ => mate h i j) (fun _ _ => ?_)
      (fun j q _ k => (mate_adj h (e q)).2.ne k.symm) (fun j q => ?_)
      fun j q => mate_mate h (e q)
    · rw [Nat.cast_one]
      exact CharTwo.add_self_eq_zero _
    · have w := mate_adj h (e q)
      exact mem_inter.mpr ⟨(G.mem_neighborFinset i _).mpr w.1,
        p.closed i m j (mem_inter.mp q).2 (e q) _ w.1 w.2⟩
  rw [p.inside i m] at t
  exact (ZMod.natCast_eq_zero_iff _ 2).mp t

theorem tight_types (h : G.IsSRGWith 99 14 1 2) (p : Tight G S a b) (n : S.Nonempty)
    (m : S ≠ univ) :
    (a = 4 ∧ b = 1 ∧ S.card = 9) ∨ (a = 6 ∧ b = 3 ∧ S.card = 27) ∨
      (a = 8 ∧ b = 5 ∧ S.card = 45) ∨ (a = 10 ∧ b = 7 ∧ S.card = 63) ∨
      (a = 0 ∧ b = 4 ∧ S.card = 22) ∨ (a = 2 ∧ b = 6 ∧ S.card = 33) := by
  obtain ⟨i,mi⟩ := n
  obtain ⟨j,mj⟩ : ∃ j, j ∉ S := by
    by_contra! k
    exact m (eq_univ_iff_forall.mpr k)
  have u := p.half h mj
  have v := p.even h mi
  obtain ⟨c,rfl⟩ := v
  rcases tight_sizes h p ⟨i,mi⟩ m with ⟨x,y⟩ | ⟨x,y⟩
  · have t : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
    rcases t with rfl | rfl | rfl | rfl <;> omega
  · have t : c = 0 ∨ c = 1 := by omega
    rcases t with rfl | rfl <;> omega

def setSums (F : Finset (Finset V)) : Matrix V V ℚ →ₗ[ℚ] (F → ℚ) :=
  LinearMap.pi fun S => (traceLinearMap V ℚ ℚ).comp (LinearMap.mulLeft ℚ (gridMatrix S.val))

lemma set_sums_apply (F : Finset (Finset V)) (X : Matrix V V ℚ) (S : F) :
    setSums F X S = ∑ i ∈ S.val, ∑ j ∈ S.val, X i j := by
  change (gridMatrix S.val * X).trace = _
  rw [trace_mul_comm,grid_trace]
  have e (f : V → ℚ) : ∑ i, marker S.val i * f i = ∑ i ∈ S.val, f i := by
    simp [marker,ite_mul,sum_ite_mem]
  rw [e]
  refine sum_congr rfl fun i _ => ?_
  rw [← e]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem tight_periods (h : G.IsSRGWith 99 14 1 2) (F : Finset (Finset V))
    (t : ∀ S ∈ F, ∃ a b, Tight G S a b) :
    finrank ℚ ((squareDual G).map (setSums F)) ≤ finrank ℚ (periodSpace G) + 1 := by
  have k : edgeShifts G ≤ squareDual G ⊓ LinearMap.ker (setSums F) := by
    intro X p
    refine ⟨(edge_shifts_radical h p).1,LinearMap.mem_ker.mpr ?_⟩
    funext S
    obtain ⟨a,b,q⟩ := t S S.property
    exact tight_sum_shift h q p
  have r := restrict_rank (squareDual G) (setSums F)
  have u := Submodule.finrank_mono k
  have c := centered_dual_rank h
  have s := trace_complement_dim ((edge_shifts_radical h).trans (radical_centered_dual h))
    (show centeredDual G ≤ symSpace V from fun _ p => p.1.1)
  unfold periodSpace
  omega

theorem tight_lower (h : G.IsSRGWith 99 14 1 2) (F : Finset (Finset V))
    (t : ∀ S ∈ F, ∃ a b, Tight G S a b) :
    288 + finrank ℚ ((squareDual G).map (setSums F)) ≤ finrank ℚ (squareSpace G) := by
  have a := tight_periods h F t
  have b := period_rank h
  have c := edge_nine h
  omega

theorem tight_enough (h : G.IsSRGWith 99 14 1 2) (F : Finset (Finset V))
    (t : ∀ S ∈ F, ∃ a b, Tight G S a b)
    (r : 32 ≤ finrank ℚ ((squareDual G).map (setSums F))) :
    320 ≤ finrank ℚ (squareSpace G) := by
  have a := tight_lower h F t
  omega

end Conway99.Correspondence
