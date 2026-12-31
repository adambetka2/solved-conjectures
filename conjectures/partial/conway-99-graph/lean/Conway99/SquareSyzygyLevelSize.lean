module

public import Conway99.SquareSyzygyFlatValues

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

noncomputable def squareSyzygyFreeSize (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) : ℤ :=
  ∑ s : ↥(squareSyzygyFree h), if squareSyzygyKeep h g s = t then 1 else 0

lemma squareSyzygy_free_size_sum (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) :
    ∑ t ∈ squareSyzygyValues h g, squareSyzygyFreeSize h g t = 139986 := by
  unfold squareSyzygyFreeSize
  rw [sum_comm]
  have e (s : ↥(squareSyzygyFree h)) :
      ∑ t ∈ squareSyzygyValues h g, (if squareSyzygyKeep h g s = t then (1:ℤ) else 0) = 1 := by
    have m : squareSyzygyKeep h g s ∈ squareSyzygyValues h g :=
      mem_image_of_mem _ (mem_univ s)
    simp [m]
  simp only [e,sum_const,card_univ,Fintype.card_coe,squareSyzygy_free_count h]
  norm_num

lemma squareSyzygy_value_at (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) (m : j ∈ across G i) (n : k ∈ far G i j) :
    (δ₀) g {i,j,k} ∈ squareSyzygyValues h g := by
  obtain ⟨a,b,_⟩ := mem_far.mp n
  have v : ({i,j,k} : Finset V) ∈ squareSyzygyTriples G := by
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      card_eq_three.mpr ⟨i,j,k,(mem_across.mp m).1,(mem_across.mp a).1,
        (mem_across.mp b).1,rfl⟩⟩,fun l => ?_⟩
    exact (mem_across.mp m).2
      (_root_.SimpleGraph.is3Clique_triple_iff.mp
        (_root_.SimpleGraph.mem_cliqueFinset_iff.mp l)).1
  let s : ↥(squareSyzygyFree h) :=
    ⟨{i,j,k},mem_sdiff.mpr ⟨v,squareSyzygy_free_before h m a b⟩⟩
  apply mem_image.mpr
  refine ⟨s,mem_univ _,?_⟩
  simp [s,squareSyzygyExtend,v,squareSyzygyKeep]

theorem squareSyzygy_ordered_sum (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :
    squareSyzygyOrderedSize G g t =
      ∑ i, ∑ j ∈ across G i, ∑ k ∈ far G i j,
        if (δ₀) g {i,j,k} = t then (1:ℤ) else 0 := by
  classical
  unfold squareSyzygyOrderedSize
  apply sum_congr rfl
  intro i _
  simp only [squareSyzygyRootPairs,card_filter,Fintype.sum_prod_type,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [← sum_subset (subset_univ (across G i)) (f:=fun j => ∑ k,
    if SquareSyzygyLevel G g t i j k then (1:ℤ) else 0) (by
      intro j _ m
      exact sum_eq_zero fun _ _ => ite_eq_right fun l => m l.1)]
  refine sum_congr rfl fun j m => ?_
  rw [← sum_subset (subset_univ (far G i j)) (f:=fun k =>
    if SquareSyzygyLevel G g t i j k then (1:ℤ) else 0) (by
      intro k _ n
      exact ite_eq_right fun l => n l.2.1)]
  exact sum_congr rfl fun k n => by simp only [SquareSyzygyLevel,m,n,true_and]

end Conway99.Correspondence
