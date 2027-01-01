module

public import Conway99.CommutingStrips

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2


lemma commuting_empty (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) (n : ℕ) :
    ∃ X Y : Matrix V V (ZMod (2*n)), RootPair G x X Y ∧
      (X + Y).map (diagonalLiftReduce n) = 0 := by
  refine ⟨0,0,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · constructor <;> simp
  · constructor <;> simp
  all_goals simp

def rootResidues (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) (n : ℕ) :
    Submodule 𝔽 (Matrix V V 𝔽) where
  carrier := {Z | ∃ X Y : Matrix V V (ZMod (2*n)), RootPair G x X Y ∧
    (X + Y).map (diagonalLiftReduce n) = Z}
  zero_mem' := commuting_empty G x n
  add_mem' := by
    rintro _ _ ⟨X,Y,p,rfl⟩ ⟨U,B,q,rfl⟩
    refine ⟨_,_,p.add q,?_⟩
    rw [add_add_add_comm]
    ext i j
    simp only [Matrix.map_apply,Matrix.add_apply,map_add]
  smul_mem' := by
    rintro a Z m
    rcases (show ∀ z : 𝔽, z = 0 ∨ z = 1 from by decide) a with rfl|rfl
    · rw [zero_smul]
      exact commuting_empty G x n
    rwa [one_smul]

def binaryFlat (V : Type*) : Matrix V V 𝔽 ≃ₗ[𝔽] (V × V → 𝔽) where
  toFun X i := X i.1 i.2
  invFun f := Matrix.of fun i j => f (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem commuting_reduction (h : G.IsSRGWith 99 14 1 2) (x : V) (n : ℕ) :
    finrank ℚ (commutingPairs G x) ≤ finrank 𝔽 (rootResidues G x n) := by
  rw [← LinearEquiv.finrank_map_eq (residueFlat V) (commutingPairs G x),
    ← LinearEquiv.finrank_map_eq (binaryFlat V) (rootResidues G x n)]
  refine reduction_dimension 2 _ _ ?_
  rintro z ⟨W,m,u⟩
  let w := Matrix.of fun i j => z (i,j)
  have f : W = diagonalLiftCast w := by ext i j; exact congrFun u (i,j)
  rw [f] at m
  obtain ⟨X,Y,l,r⟩ := commuting_integral h m
  let g := Int.castRingHom (ZMod (2*n))
  refine ⟨_,⟨_,_,l.map g,rfl⟩,?_⟩
  funext ⟨i,j⟩
  change diagonalLiftReduce n (g (X i j) + g (Y i j)) = (w i j : 𝔽)
  rw [← r,Matrix.add_apply,← map_add]
  exact map_intCast (diagonalLiftReduce n) _

theorem commuting_decreasing {m n : ℕ} (e : m ∣ n) :
    rootResidues G x n ≤ rootResidues G x m := by
  rintro _ ⟨X,Y,p,rfl⟩
  let f := ZMod.castHom (Nat.mul_dvd_mul_left 2 e) (ZMod (2*m))
  refine ⟨_,_,p.map f,?_⟩
  ext i j
  simp only [Matrix.map_apply,Matrix.add_apply,← map_add]
  exact diagonalLift_reduce_comp e _

variable {Z : Matrix V V 𝔽}

lemma commuting_binary {n : ℕ} (e : Z ∈ rootResidues G x n) :
    Z ∈ evenSpace G ∧ RootPair G x (bracket G Z) (Z + bracket G Z) := by
  obtain ⟨X,Y,p,rfl⟩ := e
  have t := p.map (diagonalLiftReduce n)
  rw [show (X + Y).map (diagonalLiftReduce n) =
    X.map (diagonalLiftReduce n) + Y.map (diagonalLiftReduce n) by
      ext i j; simp only [Matrix.map_apply,Matrix.add_apply,map_add]]
  obtain ⟨a,b⟩ := t.signed.binary
  obtain ⟨c,d⟩ := t.other.binary
  rw [map_add,b,d,add_zero,add_right_comm,matrix_same,zero_add]
  exact ⟨(evenSpace G).add_mem a c,t⟩

end Conway99.Correspondence
