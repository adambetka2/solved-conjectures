module

public import Conway99.SquareSyzygyLevelWeight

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

noncomputable def squareSyzygyBucket (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :=
  (squareSyzygyFree h).filter (fun s => squareSyzygyExtend G g s = t)

lemma squareSyzygy_bucket_count (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :
    squareSyzygyFreeSize h g t = ((squareSyzygyBucket h g t).card : ℤ) := by
  let f (s : Finset V) := if (δ₀) g s = t then (1:ℤ) else 0
  trans ∑ s : ↥(squareSyzygyFree h), f s.val
  · refine sum_congr rfl fun s _ => ?_
    have a := (mem_sdiff.mp s.property).1
    simp [f,squareSyzygyKeep,squareSyzygyExtend,a]
    rfl
  rw [sum_coe_sort (squareSyzygyFree h) f]
  simp [f,sum_boole,squareSyzygyBucket]

lemma SquareSyzygyLevel.in_bucket (h : G.IsSRGWith 99 14 1 2) (s : (L₀) i j k) :
    ({i,j,k} : Finset V) ∈ squareSyzygyBucket h g t := by
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨?_,squareSyzygy_free_before h s.1 s.swap.1
    s.flip.swap.1⟩,s.2.2⟩
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
    card_eq_three.mpr ⟨i,j,k,(mem_across.mp s.1).1,(mem_across.mp s.swap.1).1,
      (mem_across.mp s.flip.swap.1).1,rfl⟩⟩,fun l => ?_⟩
  exact (mem_across.mp s.1).2
    (_root_.SimpleGraph.is3Clique_triple_iff.mp
      (_root_.SimpleGraph.mem_cliqueFinset_iff.mp l)).1

lemma squareSyzygy_bucket_three (h : G.IsSRGWith 99 14 1 2)
    {s : Finset V} (m : s ∈ squareSyzygyBucket h g t) : s.card = 3 :=
  (mem_powersetCard.mp (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp m).1).1).1).2

lemma squareSyzygy_bucket_fiber (h : G.IsSRGWith 99 14 1 2)
    {s : Finset V} (m : s ∈ squareSyzygyBucket h g t) (i : V) :
    (((R₀) i).filter (fun z => ({i,z.1,z.2} : Finset V) = s)).card ≤
    if i ∈ s then 2 else 0 := by
  split
  next l =>
    have a : (s.erase i).card = 2 := by
      rw [card_erase_of_mem l,squareSyzygy_bucket_three h m]
    rw [← a]
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨j,k⟩ u
      obtain ⟨p,q⟩ := mem_filter.mp u
      have d := squareSyzygy_root_pair.mp p
      exact mem_erase.mpr ⟨(mem_across.mp d.1).1.symm,by rw [← q]; simp⟩
    rintro ⟨j,k⟩ u ⟨x,y⟩ v e
    change j = x at e
    subst x
    obtain ⟨p,q⟩ := mem_filter.mp u
    obtain ⟨_,r⟩ := mem_filter.mp v
    have d := squareSyzygy_root_pair.mp p
    have w : k ∈ ({i,j,y} : Finset V) := by
      rw [show ({i,j,y} : Finset V) = s from r,← q]
      simp
    simp only [mem_insert,mem_singleton] at w
    have n := (mem_across.mp d.swap.1).1.symm
    have b := (mem_across.mp d.flip.swap.1).1.symm
    rw [(w.resolve_left n).resolve_left b]
  next l =>
    apply Nat.le_zero.mpr
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro z u
    exact l (by rw [← (mem_filter.mp u).2]; simp)

end Conway99.Correspondence
