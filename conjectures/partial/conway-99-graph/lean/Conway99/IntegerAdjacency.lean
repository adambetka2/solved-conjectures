module

public import Conway99.OrbitChart

@[expose] public section
set_option autoImplicit false

namespace Conway99

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem adjMatrix_int_sq (hG : IsConway99 G) (u v : V) :
    ∑ w, G.adjMatrix ℤ u w * G.adjMatrix ℤ w v =
      (12 : ℤ) * (if u = v then 1 else 0) + 2 - G.adjMatrix ℤ u v := by
  have h := OrbitChart.card_common_add_adj hG u v
  have h1 : ∑ w, G.adjMatrix ℤ u w * G.adjMatrix ℤ w v =
      ((G.commonNeighborFinset u v).card : ℤ) := by
    have h2 : G.commonNeighborFinset u v = Finset.univ.filter fun w => G.Adj u w ∧ G.Adj w v := by
      ext w
      simp [G.adj_comm w v]
    rw [h2, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [SimpleGraph.adjMatrix_apply]
    by_cases ha : G.Adj u w <;> by_cases hb : G.Adj w v <;> simp [ha, hb]
  rw [h1, SimpleGraph.adjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    simp only [G.not_adj_self, ↓reduceIte] at h ⊢
    omega
  · by_cases ha : G.Adj u v
    · simp only [huv, ha, ↓reduceIte] at h ⊢
      omega
    · simp only [huv, ha, ↓reduceIte] at h ⊢
      omega

end Conway99
