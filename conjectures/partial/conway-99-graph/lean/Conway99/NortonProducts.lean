module

public import Conway99.NortonBlock

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l u v : V} {X Y W : Matrix V V ℚ} {a b c d : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "R" => pairCutFrame G
local notation "δ" => (fun i : V => (Pi.single i (1 : ℚ) : V → ℚ))
local notation "F" => pairCutForm
local notation "E₀" => extendedSquares G ⊓ mixed G
local notation "C₀" => commutator G
local notation "H" => pairCutPair
local notation "Z₀" => pairCutProbe G

local notation "B" => nortonBlock G

def nortonSeed (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (t : ℚ) (i : V) : V → ℚ :=
  (G.adjMatrix ℚ).col i + t • Pi.single i 1

def nortonProduct (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (t : ℚ) (i j : V) : V → ℚ :=
  nortonSeed G t i * nortonSeed G t j

local notation "U" => nortonProduct G

def nortonJoint (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℚ →ₗ[ℚ] Matrix V V ℚ where
  toFun X := Matrix.of fun i j =>
    F (nortonBlock G X) (δ i + δ j) (δ i + δ j) +
    F (nortonBlock G X) (nortonProduct G 4 i j) (nortonProduct G (-3) i j)
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply,map_add,pairCutForm,Matrix.add_mulVec,dotProduct_add,
      Matrix.add_apply]
    abel
  map_smul' t X := by
    ext i j
    simp only [Matrix.of_apply,map_smul,pairCutForm,Matrix.smul_mulVec,dotProduct_smul,
      Matrix.smul_apply,RingHom.id_apply,smul_add]

lemma norton_joint (X : Matrix V V ℚ) (i j : V) :
    nortonJoint G X i j =
      F (B X) (δ i + δ j) (δ i + δ j) + F (B X) (U 4 i j) (U (-3) i j) := rfl

omit [Fintype V] in
lemma norton_product_self (t : ℚ) (i : V) :
    U t i i = (A).col i + t ^ 2 • δ i := by
  ext x
  by_cases e : x = i
  · subst x
    simp [nortonProduct,nortonSeed,_root_.SimpleGraph.adjMatrix_apply,pow_two]
  by_cases g : G.Adj x i <;>
    simp [nortonProduct,nortonSeed,e,_root_.SimpleGraph.adjMatrix_apply,g]

lemma norton_product (t : ℚ) (n : i ≠ j) (x : V) :
    U t i j x = (if G.Adj i j then t * (δ i x + δ j x) else 0) +
      (if x ∈ Diagonal.common G i j then 1 else 0) := by
  by_cases a : x = i
  · subst x
    by_cases e : G.Adj i j <;>
      simp [nortonProduct,nortonSeed,n,Diagonal.mem_common,
        _root_.SimpleGraph.adjMatrix_apply,e]
  by_cases b : x = j
  · subst x
    by_cases e : G.Adj i j <;>
      simp [nortonProduct,nortonSeed,n.symm,Diagonal.mem_common,
        _root_.SimpleGraph.adjMatrix_apply,e,G.adj_comm j i]
  by_cases e : G.Adj i x <;> by_cases f : G.Adj j x <;>
    simp [nortonProduct,nortonSeed,Diagonal.mem_common,
      _root_.SimpleGraph.adjMatrix_apply,a,b,e,f,G.adj_comm x i,G.adj_comm x j]

lemma norton_product_far (h : G.IsSRGWith 99 14 1 2) (t : ℚ) (q : circuit G i u j v) :
    U t i j = δ u + δ v := by
  ext x
  rw [norton_product t q.1,ite_eq_right (q.missing h),zero_add,q.parents h]
  by_cases a : x = u
  · subst x
    simp [q.2.1]
  by_cases b : x = v <;> simp [a,b,q.2.1.symm]

lemma norton_product_edge (h : G.IsSRGWith 99 14 1 2) (t : ℚ) (e : G.Adj i j)
    (a : G.Adj i k) (b : G.Adj j k) : U t i j = t • (δ i + δ j) + δ k := by
  ext x
  rw [norton_product t e.ne,ite_eq_left e,triangle_common h e a b]
  simp [Pi.single_apply,mul_add]

end Conway99.Correspondence
