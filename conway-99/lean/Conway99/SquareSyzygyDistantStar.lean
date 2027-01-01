module

public import Conway99.SquareSyzygyChartInjection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {B : _root_.SimpleGraph W} [DecidableRel B.Adj]
  {i j k x y z u v a b : W} {S T : Finset W}

local notation "N₀" => B.neighborFinset

open Diagonal Rigidity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : W → V} {f : W → W → V}

variable (r : SquareSyzygyChart B G c f)
local notation "L₀" => squareSyzygyLayer B
local notation "d₀" => squareSyzygyCountAt B
variable {d e l w m n p q j' a' u' b' v' : W} {y₀ : V}
variable (h : G.IsSRGWith 99 14 1 2)
  (p₀ : ∀ ⦃i j⦄, B.Adj i j → c i ≠ f i j)

local notation "C₀" => univ.image c
local notation "Y₀" => squareSyzygyChartLabels B f

variable (n₁ : Fintype.card W < 18)
local notation "D₀" => squareSyzygyDistant B

variable (e₀ : G.Adj (c x) (c z)) (l₀ : ¬ B.Adj x z)

include r h p₀ n₁ e₀ l₀ in
theorem SquareSyzygyChart.distant_star : insert z ((N₀) z) ⊆ (D₀) x := by
  intro i e
  rw [mem_insert,_root_.SimpleGraph.mem_neighborFinset] at e
  rcases e with rfl|e
  · exact r.distant_neighbor e₀ l₀
  refine squareSyzygy_mem_distant.mpr ⟨fun g => l₀ (by rw [← g]; exact e.symm),
    fun l => (mem_across.mp (r.corner l e.symm (fun g => e₀.ne (congrArg c g)))).2 e₀,?_⟩
  intro v
  obtain ⟨a,m,u,t⟩ := squareSyzygy_mem_layer.mp v
  have b : a ≠ z := fun g => l₀ (g ▸ m)
  exact r.no_shortcut h p₀ (r.injective h p₀ n₁) m u t e.symm b e₀

include r h p₀ n₁ e₀ l₀ in
theorem SquareSyzygyChart.distant_pair (m : G.Adj (c x) (c a)) (s : ¬ B.Adj x a)
    (u : a ≠ z) : B.Adj a z := by
  by_contra v
  let S := insert z ((N₀) z)
  let T := insert a ((N₀) a)
  have w : (S ∩ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro i l j k
    simp only [S,T,mem_inter,mem_insert,_root_.SimpleGraph.mem_neighborFinset] at l k
    have d (i : W) (p : (i = z ∨ B.Adj z i) ∧ (i = a ∨ B.Adj a i)) :
        B.Adj z i ∧ B.Adj a i := by
      rcases p with ⟨rfl|m₁,rfl|m₂⟩
      · exact (u rfl).elim
      · exact (v m₂).elim
      · exact (v m₁.symm).elim
      · exact ⟨m₁,m₂⟩
    exact r.branch_small h p₀ n₁ (d i l).2 (d i l).1.symm u (d j k).2 (d j k).1.symm
  have y : S ∪ T ⊆ (D₀) x := union_subset
    (r.distant_star h p₀ n₁ e₀ l₀) (r.distant_star h p₀ n₁ m s)
  have j := card_le_card y
  have b := card_union_add_card_inter S T
  have a₁ : S.card = 4 := by unfold S; rw [card_insert_of_notMem (by simp),r.degree]
  have a₂ : T.card = 4 := by unfold T; rw [card_insert_of_notMem (by simp),r.degree]
  have l := r.distant_count h p₀ n₁ x
  have g := B.sum_degrees_eq_twice_card_edges
  have f₁ : ∀ i, B.degree i = 3 := fun i => by simpa using r.degree i
  simp only [f₁,sum_const,card_univ,smul_eq_mul] at g
  omega

end Conway99.Correspondence
