module

public import Conway99.LinkSites

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Diagonal
local notation "A" => G.adjMatrix ℚ
local notation "N" => G.neighborFinset
local notation "Λ" => linkMatrix G
local notation "S" => linkSites G

lemma advance_size (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    (advances G x y).card = 12 := by
  have t : advances G x y = N y \ common G x y := by
    ext z
    simp only [mem_advances,mem_sdiff,mem_common,mem_across,_root_.SimpleGraph.mem_neighborFinset]
    have w : G.Adj y z → x ≠ z := fun a k => (mem_across.mp m).2 (k.symm ▸ a.symm)
    tauto
  rw [t,card_sdiff_of_subset (show common G x y ⊆ N y from inter_subset_right),
    two h m,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular]

lemma link_card (h : G.IsSRGWith 99 14 1 2) (a : G.Adj x i) (y : V) :
    (S x y i).card = ((advances G x y) ∩ N i).card := by
  have t (j : V) (m : j ∈ S x y i) : ∃ z, circuit G x i z j ∧ G.Adj y z :=
    (mem_linkSites h).mp m
  choose f b using t
  apply card_bij f
  · intro j m
    obtain ⟨q,e⟩ := b j m
    exact mem_inter.mpr ⟨mem_advances.mpr ⟨e,mem_across.mpr ⟨q.1,q.missing h⟩⟩,
      by simpa using q.2.2.2.1⟩
  · intro j m k n e
    have q := (b j m).1
    have r := (b k n).1
    rw [e] at q
    rcases common_pair h q r with t|t
    · exact t.2
    exact (q.2.1 t.1.symm).elim
  · intro z m
    obtain ⟨c,w⟩ := mem_inter.mp m
    obtain ⟨e,s⟩ := mem_advances.mp c
    have p : G.Adj i z := by simpa using w
    obtain ⟨j,l,r,n⟩ := second_common h s (mem_common.mpr ⟨a,p.symm⟩)
    have q : circuit G x i z j := ⟨(mem_across.mp s).1,n.symm,a,p,r,l.symm⟩
    have k := (mem_linkSites h).mpr (show ∃ z, circuit G x i z j ∧ G.Adj y z from ⟨z,q,e⟩)
    refine ⟨j,k,?_⟩
    rcases common_pair h (b j k).1.rot q.rot with t|t
    · exact t.1
    exact ((b j k).1.1 t.2.symm).elim

lemma common_two (h : G.IsSRGWith 99 14 1 2) (n : x ≠ y) : (common G x y).card ≤ 2 := by
  by_cases a : G.Adj x y
  · rw [Diagonal.one h a]; decide
  exact (two h (mem_across.mpr ⟨n,a⟩)).le

lemma link_degree_le (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) (i : V) :
    (S x y i).card ≤ 2 := by
  by_cases a : G.Adj x i
  · rw [link_card h a]
    exact (card_le_card (inter_subset_inter (show advances G x y ⊆ N y from inter_subset_left)
      (Subset.refl (N i)))).trans (common_two h (fun k : y = i => (mem_across.mp m).2 (k.symm ▸ a)))
  rw [link_empty a]
  simp

lemma link_parent_degree (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x)
    (a : G.Adj x i) (b : G.Adj y i) : (S x y i).card = 1 := by
  have e : advances G x y ∩ N i = common G y i := by
    ext z
    rw [mem_inter,mem_advances,_root_.SimpleGraph.mem_neighborFinset,mem_common]
    refine ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,?_⟩,t.2⟩⟩
    exact mem_across.mpr ⟨fun n => (mem_across.mp m).2 (n.symm ▸ t.1.symm),
      fun z => (mem_across.mp m).1 (Diagonal.unique h t.2 a.symm z.symm b.symm t.1.symm)⟩
  rw [link_card h a,e,Diagonal.one h b]

lemma link_tip_degree (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x)
    (p : i ∈ tips G x y) : (S x y i).card = 1 := by
  obtain ⟨a,u,r,s⟩ := mem_tips.mp p
  obtain ⟨a₁,a₂⟩ := mem_common.mp r
  have z : y ∈ across G i := mem_across.mpr ⟨fun e => (mem_across.mp m).2 (e ▸ a),
    fun t => tip_private h m p t.symm⟩
  have e : advances G x y ∩ N i = (common G i y).erase u := by
    ext j
    simp only [mem_inter,mem_advances,_root_.SimpleGraph.mem_neighborFinset,mem_across,mem_erase,
      mem_common]
    refine ⟨fun t => ⟨fun n => t.1.2.2 (n.symm ▸ a₁),t.2,t.1.1⟩,fun t => ?_⟩
    exact ⟨⟨t.2.2,fun n => (mem_across.mp m).2 (n.symm ▸ t.2.2.symm),
      fun l => t.1 (Diagonal.unique h a l t.2.1 a₁ s)⟩,t.2.1⟩
  rw [link_card h a,e,card_erase_of_mem (mem_common.mpr ⟨s,a₂⟩),two h z]

lemma link_mass (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    ∑ i ∈ N x, (S x y i).card = 24 := by
  have t (i : V) (a : i ∈ N x) : (S x y i).card =
      ∑ z ∈ advances G x y, if G.Adj z i then (1 : ℕ) else 0 := by
    rw [link_card h (show G.Adj x i by simpa using a),sum_boole,Nat.cast_id]
    congr 1
    ext z
    rw [mem_inter,mem_filter,_root_.SimpleGraph.mem_neighborFinset]
    exact and_congr_right fun _ => G.adj_comm i z
  rw [sum_congr rfl t,sum_comm]
  have r (z : V) (a : z ∈ advances G x y) :
      ∑ i ∈ N x, (if G.Adj z i then (1 : ℕ) else 0) = 2 := by
    have e : (N x).filter (G.Adj z) = common G x z := by ext; simp
    rw [sum_boole,Nat.cast_id,e,two h (mem_advances.mp a).2]
  rw [sum_congr rfl r,sum_const,advance_size h m]
  norm_num

lemma link_score (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    ∑ i ∈ N x, ((S x y i).card : ℚ)^2 ≤ 44 := by
  let R := common G x y ∪ tips G x y
  have e : R ⊆ N x := union_subset inter_subset_left (filter_subset _ _)
  have f : R.card = 4 := by
    have b : Disjoint (common G x y) (tips G x y) :=
      disjoint_left.mpr fun _ a b => tip_private h m b (mem_common.mp a).2
    rw [show R = _ from rfl,card_union_of_disjoint b,two h m,tips_card h m]
  have t (i : V) (_ : i ∈ N x) :
      ((S x y i).card : ℚ)^2 + (if i ∈ R then (1 : ℚ) else 0) ≤ 2 * (S x y i).card := by
    split
    next p =>
      have s : (S x y i).card = 1 :=
        (mem_union.mp p).elim
          (fun b => link_parent_degree h m (mem_common.mp b).1 (mem_common.mp b).2)
          (link_tip_degree h m)
      rw [s]
      norm_num
    have l : ((S x y i).card : ℚ) ≤ 2 := by exact_mod_cast link_degree_le h m i
    rw [add_zero,sq]
    exact mul_le_mul_of_nonneg_right l (by positivity)
  have a := sum_le_sum t
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr e,sum_const,
    f,← mul_sum,← Nat.cast_sum,link_mass h m] at a
  norm_num at a
  linarith

end Conway99.Correspondence
