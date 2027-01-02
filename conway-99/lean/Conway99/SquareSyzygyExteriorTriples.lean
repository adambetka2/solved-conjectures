module

public import Conway99.SquareSyzygyMinimalReconstruction

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
open scoped Classical
local notation "W₀" => squareSyzygyOuterNodes G 0 0
local notation "R₀" => squareSyzygyRootPairs G 0 0
local notation "L₀" => SquareSyzygyLevel G 0 0
local notation "φ₀" => fun z : V × V => squareSyzygySignature G (Prod.fst z) (Prod.snd z)

lemma squareSyzygy_exterior_level : (L₀) i j k ↔ j ∈ across G i ∧ k ∈ far G i j := by
  simp [SquareSyzygyLevel]

theorem squareSyzygy_exterior_pairs (h : G.IsSRGWith 99 14 1 2) (i : V) :
    ((R₀) i).card = 4284 := by
  have b : ((R₀) i).card = ∑ j ∈ across G i, (far G i j).card := by
    have d := sum_card_fiberwise_eq_card_filter ((R₀) i) (across G i) Prod.fst
    rw [filter_true_of_mem (by
      rintro ⟨j,k⟩ m
      exact (squareSyzygy_root_pair.mp m).1)] at d
    rw [← d]
    refine sum_congr rfl fun j m => ?_
    have e : ((R₀) i).filter (fun z => z.1 = j) = ({j} : Finset V) ×ˢ far G i j := by
      ext ⟨a,b⟩
      simp only [mem_filter,squareSyzygy_root_pair,squareSyzygy_exterior_level,
        mem_product,mem_singleton]
      grind
    rw [e,card_product,card_singleton,one_mul]
  rw [b,sum_congr rfl (fun j m => Diagonal.far_size h m)]
  simp [Diagonal.count_across h]

theorem squareSyzygy_exterior_triples (h : G.IsSRGWith 99 14 1 2) :
    (W₀).card = 70686 := by
  have a := squareSyzygy_outer_order h 0 0
  simp [squareSyzygyOrderedSize,squareSyzygy_exterior_pairs h,h.card] at a
  omega

noncomputable def squareSyzygyExteriorSquares (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (i : V) : Finset (Finset (Finset V)) :=
  (squareSyzygyRootPairs G 0 0 i).image fun z => squareSyzygySignature G z.1 z.2

theorem squareSyzygy_exterior_squares (h : G.IsSRGWith 99 14 1 2) (i : V) :
    (squareSyzygyExteriorSquares G i).card = 1071 := by
  have d := sum_card_fiberwise_eq_card_filter ((R₀) i) (squareSyzygyExteriorSquares G i) (φ₀)
  rw [filter_true_of_mem (by intro z m; exact mem_image_of_mem _ m),
    squareSyzygy_exterior_pairs h i] at d
  have b (S) (l : S ∈ squareSyzygyExteriorSquares G i) :
      (((R₀) i).filter (fun z => (φ₀) z = S)).card = 4 := by
    obtain ⟨⟨j,k⟩,m,rfl⟩ := mem_image.mp l
    have s := squareSyzygy_root_pair.mp m
    obtain ⟨a,b,c⟩ := circuit_of_across h s.flip.swap.1
    rw [squareSyzygy_square_fiber h (Submodule.zero_mem _) s c,squareSyzygy_four_count c]
  rw [sum_congr rfl b,sum_const,smul_eq_mul] at d
  omega

end Conway99.Correspondence
