module

public import Conway99.SquareSyzygyStarBasis

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X : Matrix V V ℚ} {w c d l r : V}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G

local notation "R" => Cells.Root G x false
variable {W : Matrix V V ℚ}

local notation "K" => squareSyzygyStar G x

local notation "Q₀" => signs G ⊓ LinearMap.ker (squareSyzygyBlock G x)

abbrev SquareSyzygySite (r : R) :=
  ↥(across G x) ⊕ (Σ i : Fin 7, ↥(exterior G (r.pt i true) x (r.pt i false)))

def squareSyzygyLabel (r : R) : SquareSyzygySite r → V
  | .inl _ => x
  | .inr p => r.pt p.1 false

def squareSyzygyEnd (r : R) : SquareSyzygySite r → V
  | .inl y => y.val
  | .inr p => p.2.val

def squareSyzygyRead (r : R) : Matrix V V ℚ →ₗ[ℚ] (SquareSyzygySite r → ℚ) where
  toFun X i := X (squareSyzygyLabel r i) (squareSyzygyEnd r i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem squareSyzygy_site_count (r : R) : Fintype.card (SquareSyzygySite r) = 168 := by
  rw [Fintype.card_sum,Fintype.card_coe,count_across r.h,Fintype.card_sigma]
  have z (i : Fin 7) := twelve_side r.h (r.touch i true) (r.touch i false) (r.flip i true)
  simp only [Fintype.card_coe,z,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

lemma squareSyzygy_label_ne (r : R) (p : SquareSyzygySite r) {i : V}
    (m : i ∈ across G x) : squareSyzygyLabel r p ≠ i := by
  rcases p with _|⟨j,y⟩
  · exact (mem_across.mp m).1
  change r.pt j false ≠ i
  exact fun l => (mem_across.mp m).2 (l ▸ r.touch j false)

lemma squareSyzygy_end_far (r : R) (p : SquareSyzygySite r) :
    squareSyzygyEnd r p ∈ across G x := by
  rcases p with y|⟨j,y⟩
  · exact y.2
  exact side_apart r.h (r.touch j true) (r.touch j false) (r.flip j true) y.2

lemma squareSyzygy_label_true (r : R) (p : SquareSyzygySite r) (i : Fin 7) :
    r.pt i true ≠ squareSyzygyLabel r p := by
  rcases p with _|⟨j,y⟩
  · exact (r.touch i true).ne.symm
  exact fun e => Bool.noConfusion (r.inj e).2

lemma squareSyzygy_site_inj (r : R) {p q : SquareSyzygySite r}
    (e : squareSyzygyLabel r p = squareSyzygyLabel r q)
    (d : squareSyzygyEnd r p = squareSyzygyEnd r q) : p = q := by
  rcases p with y|⟨i,y⟩ <;> rcases q with z|⟨j,z⟩
  · exact congrArg Sum.inl (Subtype.ext d)
  · exact ((r.touch j false).ne e).elim
  · exact ((r.touch i false).ne e.symm).elim
  have t : i = j := (r.inj e).1
  subst j
  have u : y = z := Subtype.ext d
  rw [u]

end Conway99.Correspondence
