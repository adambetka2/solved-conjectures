module

public import Conway99.SquareSyzygyMatched

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X : Matrix V V ℚ} {w c d l r : V}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G

lemma squareSyzygy_side_skew (h : G.IsSRGWith 99 14 1 2)
    (p : Opposed G X) (e : G.Adj a b) : (X * (A)) a b = - (X * (A)) b a := by
  have k := p.shift_edge h e
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj p.symm,p.edge e] at k
  linarith

lemma squareSyzygy_side_site (h : G.IsSRGWith 99 14 1 2)
    (m : y ∈ across G x) (e : G.Adj x a) (l : G.Adj a y) :
    ∃ b, circuit G x a y b := by
  obtain ⟨c,d,t,p,q,r,u,k⟩ := two_parents h (mem_across.mp m).1 (mem_across.mp m).2
  have s := k a e l.symm
  simp only [mem_insert,mem_singleton] at s
  rcases s with rfl|rfl
  · exact ⟨_,(mem_across.mp m).1,t,e,l,u,r.symm⟩
  exact ⟨_,(mem_across.mp m).1,t.symm,e,l,q,p.symm⟩

theorem squareSyzygy_local_side (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ M) (s : SquareSyzygyLocal G x X)
    (e : G.Adj x a) (f : G.Adj x b) (d : G.Adj a b)
    (m : y ∈ across G x) (l : G.Adj b y) : (X * (A)) a b = 12 * X a y := by
  have u : Opposed G X := p.1
  obtain ⟨i,q⟩ := squareSyzygy_side_site h m f l
  rw [← u.exterior_sum d.symm f.symm e.symm]
  have z : exterior G b a x = exterior G b x a := Finset.erase_right_comm ..
  rw [z]
  have r : ∀ t ∈ exterior G b x a, X a t = X a y := by
    intro t ht
    have v := side_apart h f e d.symm ht
    simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at ht
    obtain ⟨j,g⟩ := squareSyzygy_side_site h v f ht.2.2
    have w := squareSyzygy_local_constant h p s g q
    rwa [mate_eq h f e d.symm] at w
  rw [sum_congr rfl r,sum_const,twelve_side h f e d.symm,nsmul_eq_mul]
  norm_num

lemma squareSyzygy_mixed_total (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ M) (y : V) : ∑ j, X y j = 0 := by
  rw [← loads_apply,← loads_ones X y y,shift_centered h (LinearMap.mem_ker.mp p.2.2)]
  rfl

theorem squareSyzygy_local_row (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ M) (s : SquareSyzygyLocal G x X)
    (e : G.Adj x a) (f : G.Adj x b) (d : G.Adj a b) :
    (X * (A)) a x = -(X * (A)) a b := by
  have u : Opposed G X := p.1
  rw [_root_.SimpleGraph.mul_adjMatrix_apply,← u.exterior_sum d.symm f.symm e.symm,
    eq_neg_iff_add_eq_zero]
  have z : exterior G b a x = exterior G b x a := Finset.erase_right_comm ..
  rw [z]
  have l : Disjoint (G.neighborFinset x) (exterior G b x a) := by
    apply disjoint_left.mpr
    intro i p q
    exact (mem_across.mp (side_apart h f e d.symm q)).2
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp p)
  rw [← sum_union l,← squareSyzygy_mixed_total h p a]
  apply sum_subset (subset_univ _)
  intro j _ n
  by_cases t : j = x
  · rw [t,u.edge e.symm]
  have v := not_or.mp (mt mem_union.mpr n)
  have w : ¬ G.Adj x j := by simpa using v.1
  apply squareSyzygy_local_zero h u s e (mem_across.mpr ⟨Ne.symm t,w⟩)
  rw [mate_eq h e f d]
  intro g
  exact v.2 (by simp [exterior,show j ≠ a by rintro rfl; exact w e,t,g.symm])

end Conway99.Correspondence
