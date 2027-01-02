module

public import Conway99.SquareSyzygyOrbitPentagon

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}

variable {S : Finset V} {w c d l r : V}
local notation "δ₀" => squareSyzygyExtend G

local notation "L₀" => SquareSyzygyLevel G g t
local notation "R₀" => squareSyzygyRootPairs G g t
local notation "o₀" => squareSyzygyOrderedSize G g t
variable {T U : Finset V}

noncomputable def squareSyzygyOuterNodes (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) : Finset (Finset V) := by
  classical
  exact univ.filter fun S => ∃ i j k, SquareSyzygyLevel G g t i j k ∧ S = {i,j,k}

local notation "W₀" => squareSyzygyOuterNodes G g t

lemma squareSyzygy_mem_outer : S ∈ (W₀) ↔ ∃ i j k, (L₀) i j k ∧ S = {i,j,k} := by
  classical
  simp [squareSyzygyOuterNodes]

lemma squareSyzygy_outer_root (m : S ∈ (W₀)) (q : i ∈ S) :
    ∃ j k, (L₀) i j k ∧ S = {i,j,k} := by
  obtain ⟨a,b,c,p,rfl⟩ := squareSyzygy_mem_outer.mp m
  simp only [mem_insert,mem_singleton] at q
  rcases q with rfl|rfl|rfl
  · exact ⟨_,_,p,rfl⟩
  · exact ⟨_,_,p.flip,by rw [insert_comm]⟩
  exact ⟨_,_,p.swap.flip,by rw [pair_comm,insert_comm]⟩

lemma squareSyzygy_outer_size (m : S ∈ (W₀)) : S.card = 3 := by
  obtain ⟨a,b,c,p,rfl⟩ := squareSyzygy_mem_outer.mp m
  exact card_eq_three.mpr ⟨_,_,_,(mem_across.mp p.1).1,
    (mem_across.mp p.swap.1).1,(mem_across.mp p.flip.swap.1).1,rfl⟩

lemma squareSyzygy_outer_apart (m : S ∈ (W₀)) (q : i ∈ S) (v : j ∈ S) (u : i ≠ j) :
    j ∈ across G i := by
  obtain ⟨a,b,p,rfl⟩ := squareSyzygy_outer_root m q
  simp only [mem_insert,mem_singleton] at v
  rcases v.resolve_left u.symm with rfl|rfl
  · exact p.1
  exact p.swap.1

lemma squareSyzygy_outer_fiber (h : G.IsSRGWith 99 14 1 2)
    (m : S ∈ (W₀)) (i : V) :
    (((R₀) i).filter (fun z => ({i,z.1,z.2} : Finset V) = S)).card =
    if i ∈ S then 2 else 0 := by
  have b : S ∈ squareSyzygyBucket h g t := by
    obtain ⟨_,_,_,p,rfl⟩ := squareSyzygy_mem_outer.mp m
    exact p.in_bucket h
  refine le_antisymm (squareSyzygy_bucket_fiber h b i) ?_
  split
  next v =>
    obtain ⟨j,k,p,rfl⟩ := squareSyzygy_outer_root m v
    have d : ({(j,k),(k,j)} : Finset (V × V)) ⊆
        ((R₀) i).filter (fun z => ({i,z.1,z.2} : Finset V) = {i,j,k}) := by
      intro z e
      rw [mem_insert,mem_singleton] at e
      rcases e with rfl|rfl
      · exact mem_filter.mpr ⟨squareSyzygy_root_pair.mpr p,rfl⟩
      exact mem_filter.mpr ⟨squareSyzygy_root_pair.mpr p.swap,by simp [pair_comm k j]⟩
    have n : (j,k) ≠ (k,j) := fun q =>
      (mem_across.mp p.flip.swap.1).1 (congrArg Prod.fst q)
    exact (card_pair n).ge.trans (card_le_card d)
  exact Nat.zero_le _

theorem squareSyzygy_outer_order (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :
    squareSyzygyOrderedSize G g t = 6 * ((squareSyzygyOuterNodes G g t).card : ℤ) := by
  have d (i : V) : (squareSyzygyRootPairs G g t i).card =
      ∑ S ∈ squareSyzygyOuterNodes G g t, if i ∈ S then 2 else 0 := by
    have v := sum_card_fiberwise_eq_card_filter
      (squareSyzygyRootPairs G g t i) (squareSyzygyOuterNodes G g t)
      (fun z => ({i,z.1,z.2} : Finset V))
    rw [filter_true_of_mem (by
      rintro ⟨j,k⟩ m
      exact squareSyzygy_mem_outer.mpr ⟨i,j,k,squareSyzygy_root_pair.mp m,rfl⟩)] at v
    rw [← v]
    exact sum_congr rfl fun _ m => squareSyzygy_outer_fiber h m i
  have b (s : Finset V) (m : s ∈ squareSyzygyOuterNodes G g t) :
      ∑ i, (if i ∈ s then (2:ℕ) else 0) = 6 := by
    rw [sum_ite_mem univ s (fun _ => 2),univ_inter,sum_const,
      squareSyzygy_outer_size m]
    rfl
  rw [squareSyzygyOrderedSize,← Nat.cast_sum,sum_congr rfl (fun i _ => d i),sum_comm,
    sum_congr rfl b,sum_const,smul_eq_mul,mul_comm]
  norm_cast

end Conway99.Correspondence
