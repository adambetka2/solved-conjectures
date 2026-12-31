module

public import Conway99.SquareSyzygyBucket

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}
local notation "L₀" => SquareSyzygyLevel G g t
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
variable {l w : V}
local notation "R₀" => squareSyzygyRootPairs G g t

local notation "r₀" => squareSyzygyRepeat G g t
local notation "d₀" => squareSyzygyShortfall G g t

open TriangleForest
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "p₀" => (Finset.card (squareSyzygyLabels G g t) : ℤ)
local notation "δ₀" => squareSyzygyExtend G

lemma squareSyzygy_root_bucket_count (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (i : V) :
    (squareSyzygyRootPairs G g t i).card ≤
      ∑ s ∈ squareSyzygyBucket h g t, if i ∈ s then 2 else 0 := by
  let f (z : V × V) : Finset V := {i,z.1,z.2}
  have v := sum_card_fiberwise_eq_card_filter
    (squareSyzygyRootPairs G g t i) (squareSyzygyBucket h g t) f
  rw [filter_true_of_mem (by
    rintro ⟨j,k⟩ m
    exact (squareSyzygy_root_pair.mp m).in_bucket h)] at v
  rw [← v]
  exact sum_le_sum fun _ m => squareSyzygy_bucket_fiber h m i

theorem squareSyzygy_ordered_free (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :
    squareSyzygyOrderedSize G g t ≤ 6 * squareSyzygyFreeSize h g t := by
  have a := sum_le_sum (s:=univ) fun i _ => squareSyzygy_root_bucket_count h g t i
  have b (s : Finset V) (m : s ∈ squareSyzygyBucket h g t) :
      ∑ i, (if i ∈ s then (2:ℕ) else 0) = 6 := by
    rw [sum_ite_mem univ s (fun _ => 2),univ_inter,sum_const,
      squareSyzygy_bucket_three h m]
    rfl
  rw [sum_comm,sum_congr rfl b,sum_const,smul_eq_mul,mul_comm] at a
  rw [squareSyzygyOrderedSize,squareSyzygy_bucket_count]
  exact_mod_cast a

theorem squareSyzygy_label_nonempty (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) :
    (P₀).Nonempty ↔ 0 < o₀ := by
  constructor
  · intro l
    have d := squareSyzygy_label_size h p l
    have v := squareSyzygy_support_order h p t
    omega
  contrapose!
  intro n
  have a (i : V) : i ∉ (P₀) := by simp [n]
  simp [squareSyzygyOrderedSize,squareSyzygy_empty_root (a _)]

end Conway99.Correspondence
