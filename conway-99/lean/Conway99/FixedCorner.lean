module

public import Conway99.DiagonalMoves

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

local notation "A" => keepEnd G
local notation "B" => flipEnd G
local notation "C" => crossEnd G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma keep_two (m : z ∈ across G x) (t : y ∈ across G x) :
    A (A (Matrix.single x y 1)) x z = ((common G y z ∩ across G x).card : ℚ) := by
  rw [keep_apply _ m]
  have e : (advances G x z).filter (fun k => G.Adj k y) = common G y z ∩ across G x := by
    ext k
    simp only [mem_filter,mem_advances,mem_inter,mem_common,G.adj_comm k y]
    tauto
  rw [sum_congr rfl fun k r => keep_single (mem_advances.mp r).2 t,sum_boole,e]

lemma keep_two_adj (h : G.IsSRGWith 99 14 1 2) (m : z ∈ across G x)
    (t : y ∈ across G x) (e : G.Adj y z) :
    A (A (Matrix.single x y 1)) x z ≤ if z ∈ free G y x then 1 else 0 := by
  rw [keep_two m t]
  split
  · have s := card_le_card (inter_subset_left (s₁ := common G y z) (s₂ := across G x))
    rw [Diagonal.one h e] at s
    exact_mod_cast s
  next v =>
    have f : z ∈ tips G y x := by
      by_contra n
      apply v
      exact mem_sdiff.mpr ⟨by simpa using e,fun p => (mem_union.mp p).elim
        (fun a => (mem_across.mp m).2 (mem_common.mp a).2) n⟩
    obtain ⟨_,u,d,r⟩ := mem_tips.mp f
    have q : common G y z ∩ across G x = ∅ := by
      rw [triangle_common h e (mem_common.mp d).1 r]
      ext i
      simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
      rintro ⟨rfl,a⟩
      exact (mem_across.mp a).2 (mem_common.mp d).2
    rw [q,card_empty,Nat.cast_zero]

lemma free_size (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    (free G x y).card = 10 := by
  have d : Disjoint (common G x y) (tips G x y) :=
    disjoint_left.mpr fun _ t u => tip_private h m u (mem_common.mp t).2
  have s : common G x y ∪ tips G x y ⊆ G.neighborFinset x := by
    intro i p
    rw [_root_.SimpleGraph.mem_neighborFinset]
    exact (mem_union.mp p).elim (fun t => (mem_common.mp t).1) (fun u => (mem_tips.mp u).1)
  rw [free,card_sdiff_of_subset s,card_union_of_disjoint d,two h m,tips_card h m,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular]

lemma fixed_diagonal (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    A (A (A (Matrix.single x y 1))) x y ≤ 10 := by
  rw [keep_apply _ m]
  have s := sum_le_sum (s := advances G x y) (fun z r =>
    keep_two_adj h (mem_advances.mp r).2 m (mem_advances.mp r).1)
  rw [sum_boole,filter_mem_eq_inter] at s
  have d := card_le_card (inter_subset_right (s₁ := advances G x y) (s₂ := free G y x))
  rw [free_size h (Diagonal.reverse m)] at d
  exact s.trans (by exact_mod_cast d)

lemma keep_cube (h : G.IsSRGWith 99 14 1 2) :
    tr (A ∘ₗ (A ∘ₗ A)) ≤ 83160 := by
  have t := trace_across_le (T := A ∘ₗ (A ∘ₗ A)) h 10
    (fun X _ _ => keep_out _) (fun _ _ => fixed_diagonal h)
  norm_num at t
  exact t

lemma flip_keep_keep :
    tr (B ∘ₗ (A ∘ₗ A)) = 0 := by
  rw [trace_across (T := B ∘ₗ A ∘ₗ A) (G := G) (fun X _ _ => flip_out _)]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y m => ?_
  have n := (mem_across.mp m).1
  exact keep_row _ (keep_row _ (keep_single_off n y)) _

lemma keep_flip_single (x y i j : V) :
    A (B (Matrix.single x y 1)) i j = if j ∈ across G i ∧ G.Adj j x ∧ x ∈ across G i
      then A (Matrix.single x y 1) x i else 0 := by
  by_cases m : j ∈ across G i
  · rw [keep_apply _ m]
    have t (k : V) : B (Matrix.single x y 1) i k = if x = k then A (Matrix.single x y 1) x i
        else 0 := by
      rw [flip_apply]
      split
      · next e => rw [e]
      next e => exact keep_single_off e y i
    simp only [t,sum_ite_eq,mem_advances,m,true_and]
  rw [keep_out _ m,ite_eq_right (not_and.mpr (fun p => (m p).elim))]

lemma flip_keep_flip :
    tr (B ∘ₗ (A ∘ₗ B)) = 0 := by
  rw [trace_across (T := B ∘ₗ A ∘ₗ B) (G := G) (fun X _ _ => flip_out _)]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y t => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,flip_apply,keep_apply _ (Diagonal.reverse t)]
  refine sum_eq_zero fun z r => ?_
  rw [keep_flip_single,keep_single t t]
  simp

lemma flip_cube :
    tr (B ∘ₗ (B ∘ₗ B)) = 0 := by
  rw [trace_across (T := B ∘ₗ B ∘ₗ B) (G := G) (fun X _ _ => flip_out _)]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y t => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,flip_apply,keep_apply _ (Diagonal.reverse t)]
  refine sum_eq_zero fun z r => ?_
  rw [flip_apply,keep_flip_single,ite_eq_right]
  exact fun p => (mem_across.mp t).2 p.2.1.symm
lemma forced_step (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (e : G.Adj y z) (f : G.Adj v z) :
    z ∈ advances G u v ∧ x ∈ across G z := by
  have p := q.2.2.2.2.1
  have a := q.2.2.2.1
  have b := q.2.2.2.2.2
  have n : u ≠ z := fun d => q.rot.missing h (d.symm ▸ f.symm)
  refine ⟨mem_advances.mpr ⟨f,mem_across.mpr ⟨n,fun r =>
    q.2.1 (Diagonal.unique h e a.symm r.symm p f.symm)⟩⟩,mem_across.mpr ⟨?_,?_⟩⟩
  · intro l
    exact q.missing h (l ▸ e.symm)
  intro r
  exact q.1 (Diagonal.unique h f b r p.symm e.symm)

lemma flip_returns (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    A (B (B (Matrix.single x y 1))) u v = 1 := by
  obtain ⟨z,e,f⟩ := Diagonal.triangle h q.2.2.2.2.1
  have s := forced_step h q e f
  have t := mem_across.mpr ⟨q.1,q.missing h⟩
  rw [keep_apply _ (mem_across.mpr ⟨q.2.1,q.rot.missing h⟩),
    sum_eq_single_of_mem z s.1,flip_apply,keep_flip_single,ite_eq_left
      ⟨Diagonal.reverse (mem_advances.mp s.1).2,q.2.2.1.symm,s.2⟩,
    keep_single (Diagonal.reverse s.2) t,ite_eq_left e.symm]
  intro k r n
  rw [flip_apply,keep_flip_single]
  split
  next p =>
    rw [keep_single (Diagonal.reverse p.2.2) t,ite_eq_right]
    exact fun g => n (Diagonal.unique h q.2.2.2.2.1 g.symm (mem_advances.mp r).1 e f)
  rfl

set_option maxHeartbeats 600000 in
lemma cross_flip_flip (h : G.IsSRGWith 99 14 1 2) :
    tr (C ∘ₗ B ∘ₗ B) = 16632 := by
  have d (i j : V) (m : j ∈ across G i) : (C ∘ₗ B ∘ₗ B) (Matrix.single i j 1) i j = 2 := by
    obtain ⟨k,l,q⟩ := circuit_of_across h m
    rw [LinearMap.comp_apply,LinearMap.comp_apply,cross_move h _ q, flip_returns h q,
      flip_returns h q.rev]
    norm_num
  rw [trace_across (G := G) (T := C ∘ₗ B ∘ₗ B) (fun X _ _ => cross_out _)]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j m => d i j m]
  simp only [sum_const,count_across h,nsmul_eq_mul,card_univ,h.card]
  norm_num

end Conway99.Correspondence
