module

public import Conway99.SquareSyzygySetEstimates

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

open Diagonal Rigidity TriangleForest
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V}
local notation "F₀" => projF G
local notation "χ₀" => marker
local notation "v₀" S => (F₀) *ᵥ (χ₀) S
variable (h : G.IsSRGWith 99 14 1 2)

variable {U : Finset V}

include h in
theorem squareSyzygy_two_fives (v : S.card = 16) (a : ∀ i ∈ S, 3 ≤ hit G S i)
    (w : T.card = 5) (b : ∀ i ∈ T, 6 ≤ hit G S i)
    (z : U.card = 5) (e : ∀ i ∈ U, 4 ≤ hit G S i)
    (d : Disjoint S T) (j : Disjoint S U) (l : Disjoint T U) : False := by
  have t := squareSyzygy_projected_dense h a
  have u := squareSyzygy_projected_weak h T
  have g := squareSyzygy_projected_weak h U
  have p := sum_le_sum (s:=T) b
  rw [sum_const,nsmul_eq_mul] at p
  have q := sum_le_sum (s:=U) e
  rw [sum_const,nsmul_eq_mul] at q
  have m := squareSyzygy_projected_bridge h d p
  have n := squareSyzygy_projected_bridge h j q
  have k := squareSyzygy_projected_bridge h l (show (0:ℤ) ≤ ∑ i ∈ U, hit G T i from
    sum_nonneg fun _ _ => hit_nonneg _ _)
  have f := TriangleForest.dotProduct_self_nonneg
    ((9:ℚ) • (v₀ S) + (10:ℚ) • (v₀ T) + (4:ℚ) • (v₀ U))
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm (v₀ T) (v₀ S),dotProduct_comm (v₀ U) (v₀ T),
    dotProduct_comm (v₀ U) (v₀ S)] at f
  norm_num [v,w,z] at t u g m n k
  linarith only [f,t,u,g,m,n,k]

include h in
theorem squareSyzygy_five_labels (v : S.card = 16) (a : ∀ i ∈ S, 3 ≤ hit G S i)
    (e : ∀ i ∈ U, 4 ≤ hit G S i) (j : Disjoint S U)
    (m : T ⊆ U) (w : T.card = 5) (b : ∀ i ∈ T, 6 ≤ hit G S i) :
    U.card < 10 := by
  by_contra! p
  have t : 5 ≤ (U \ T).card := by rw [card_sdiff_of_subset m]; omega
  obtain ⟨R,k,q⟩ := exists_subset_card_eq t
  have r : R ⊆ U := k.trans sdiff_subset
  have l : Disjoint T R := disjoint_left.mpr fun _ u f => (mem_sdiff.mp (k f)).2 u
  exact squareSyzygy_two_fives h v a w b q (fun i x => e i (r x))
    (j.mono_right m) (j.mono_right r) l

end Conway99.Correspondence
