module

public import Conway99.RunTotal
public import Conway99.RankBarrier

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open TriangleForest

def dimensionData (K m k p r s b : ℕ) : Prop :=
  k ≤ K ∧ K ≤ 9 ∧ s ≤ k ∧ r ≤ p ∧ p + 298 = m + k ∧
  b + 2*k = 67 + p + r + s ∧ b ≤ 848 + s ∧ m ≤ 723 ∧ p ≤ 434

def passesScores (m : ℕ) : Prop :=
  ∀ P M D J C L f g l a u z : ℚ, 0 ≤ P → P ≤ 849 → -12474 ≤ J → 0 ≤ f → 0 ≤ g →
    ((0 ≤ M ∧ M ≤ 6237 ∧ 228690+3*P ≤ D ∧ C = 31584-116/99*P+101/594*M ∧
      L = 46984-76/297*P-4/81*M) ∨
    (222453+3*P ≤ D ∧ 0 ≤ C ∧ (3976-4/99*P)^2 ≤ 364*L ∧ 0 ≤ u)) →
    rankScore P D J C L f g l a u z ≤ z^2 * (2079 - (m : ℚ))

theorem graph_dimension_data {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2) :
    dimensionData 9 (Module.finrank ℚ (squareSpace G)) (Module.finrank ℚ (edgeKernel G))
      (Module.finrank ℚ (periodSpace G)) (Module.finrank ℚ (periodRadical G))
      (Module.finrank ℚ (silent G)) (Module.finrank ℚ (balancedSpace G)) :=
  ⟨edge_nine h, le_rfl, boundary_kernel h, Submodule.finrank_mono (period_radical_le h),
    period_rank h, balanced_periods h, (distant_upper h).1, gap_ceiling h, period_ceiling h⟩

theorem scores_through_450 {m : ℕ} (hm : m ≤ 450) : passesScores m := by
  intro P M D J C L f g l a u z hp hp' hj hf hg h
  have n : (m : ℚ) ≤ 450 := by exact_mod_cast hm
  have t : 1629*z^2 ≤ z^2 * (2079 - (m : ℚ)) := by
    rw [mul_comm (1629 : ℚ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg z)
  refine le_trans ?_ t
  rcases h with ⟨c,d,e,i,j⟩ | ⟨e,c,r,w⟩
  · exact le_trans (ring_limit hp hp' c d e hj i j hf hg)
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg z))
  · exact core_limit hp hp' e hj c r hf hg w

theorem kernel_endpoint {K k s : ℕ} (h : K ≤ 9) (j : k ≤ K) (i : s ≤ k) :
    dimensionData K (298-k) k 0 0 s (67+s-2*k) ∧ passesScores (298-k) := by
  exact ⟨by unfold dimensionData; omega, scores_through_450 (by omega)⟩

theorem kernel_floor_iff {K N : ℕ} (h : K ≤ 9) :
    (∀ m k p r s b : ℕ, dimensionData K m k p r s b → passesScores m → N ≤ m) ↔
      N ≤ 298-K := by
  constructor
  · intro a
    obtain ⟨d,t⟩ := kernel_endpoint h le_rfl (Nat.zero_le K)
    exact a _ _ _ _ _ _ d t
  · intro a m k p r s b d _
    unfold dimensionData at d
    omega

end Conway99.Correspondence

#print axioms Conway99.Correspondence.graph_dimension_data
#print axioms Conway99.Correspondence.scores_through_450
#print axioms Conway99.Correspondence.kernel_endpoint
#print axioms Conway99.Correspondence.kernel_floor_iff
