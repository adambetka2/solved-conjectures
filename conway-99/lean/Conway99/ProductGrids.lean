module

public import Conway99.ProductValues
public import Conway99.EdgeGap

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {f : V → ℚ} {r c : ℚ} {x y z u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V

lemma positive_total (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G 3 1 f) : ∑ x, f x = 9 := by
  have s : ∑ x, ∑ y ∈ G.neighborFinset x, f y = 14 * ∑ y, f y := by
    have k (y : V) : ∑ x, A x y = 14 := by
      have q := congrFun (congrFun (ones_adj_mul h) y) y
      simpa [Matrix.mul_apply,onesMatrix] using q
    calc
      _ = ∑ x, ∑ y, A x y * f y := by
        refine sum_congr rfl fun x _ => ?_
        simp only [_root_.SimpleGraph.adjMatrix_apply,ite_mul,one_mul,zero_mul]
        rw [← sum_filter,_root_.SimpleGraph.neighborFinset_eq_filter]
      _ = ∑ y, (∑ x, A x y) * f y := by
        rw [sum_comm]
        exact sum_congr rfl fun y _ => (sum_mul _ _ _).symm
      _ = _ := by simp only [k,mul_sum]
  simp only [p.load,sum_add_distrib,← mul_sum,sum_const,card_univ,h.card,nsmul_eq_mul] at s
  push_cast at s
  linarith

theorem product_grid (h : G.IsSRGWith 99 14 1 2) (p : ProductForm G 3 1 f)
    (t : ∀ x, f x = 1 ∨ f x = 0) : ∃ S ∈ Diagonal.grids G, f = marker S := by
  let S : Finset V := univ.filter fun x => f x = 1
  have e : f = marker S := by
    funext x
    rcases t x with i|i <;> simp [marker,S,i]
  refine ⟨S,Diagonal.mem_grids.mpr ⟨?_,fun x m => ?_⟩,e⟩
  · have s := positive_total h p
    rw [e] at s
    unfold marker at s
    rw [sum_boole,filter_mem_eq_inter,univ_inter] at s
    exact_mod_cast s
  have q := p.load x
  have i : f x = 1 := (mem_filter.mp m).2
  rw [i,e] at q
  unfold marker at q
  rw [sum_boole,filter_mem_eq_inter,inter_comm] at q
  rw [Diagonal.hit_eq]
  norm_num at q
  exact_mod_cast q

end Conway99.Correspondence
