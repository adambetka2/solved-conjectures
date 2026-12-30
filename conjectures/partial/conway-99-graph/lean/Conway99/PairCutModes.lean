module

public import Conway99.PairCutPoints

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
local notation "Γ" => pairCutOperator G
local notation "H" => pairCutPair
local notation "E₀" => extendedSquares G ⊓ mixed G
local notation "C₀" => commutator G
local notation "L₊" => pairCutFiber G 33
local notation "O" => Diagonal.across G
local notation "N" => G.neighborFinset
local notation "U" => advances G

variable {B D S T : Finset V} {x y z a₁ a₂ b₁ b₂ : V}
local notation "P" => pairCutPinned G
local notation "d₊" => fun S : Finset V => finrank ℚ (pairCutPinned G S)

local notation "C₊" => fun S : Finset V => fun x : V => eigenColumns G (P S) x 3
local notation "C₋" => fun S : Finset V => fun x : V => eigenColumns G (P S) x (-4)

lemma pairCut_pin_shift (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P S) (m : k ∈ S)
    (x : V) (r : ℚ) : columnShift G x r X k = 0 := by
  have t : PairCutLocal G X := p.1.1
  change (A * X - r • X) k x = 0
  rw [Matrix.sub_apply,Matrix.smul_apply,p.2 k m,smul_zero,sub_zero,
    symm_adj t.symm x k,_root_.SimpleGraph.mul_adjMatrix_apply,pairCut_pin_sum h p m]

lemma pairCut_near_shift (p : PairCutLocal G X) (e : i = j ∨ G.Adj i j)
    (r : ℚ) : columnShift G i r X j = (-(1/2)-r) * X i j := by
  have t := p.near e
  unfold pairCutFrame at t
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul] at t
  change (A * X - r • X) j i = _
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,symm_adj p.symm i j,p.symm.apply i j]
  linarith

lemma pairCut_mate_shift (p : X ∈ P S) (m : j ∈ S) (e : G.Adj i j) (a : G.Adj i k)
    (b : G.Adj j k) (r : ℚ) : columnShift G i r X k = 0 := by
  have t : PairCutLocal G X := p.1.1
  have c := t.triangle e a b
  rw [t.symm.apply j i,p.2 j m,p.2 j m,t.symm.apply i k] at c
  rw [pairCut_near_shift t (.inr a),show X i k = 0 by linarith,mul_zero]

lemma pairCut_mode_pin (h : G.IsSRGWith 99 14 1 2) (t : B.card ≤ 7)
    {r s : ℚ} (l : r + s = -1) (k : r * s = -12)
    (f : ∀ X ∈ P S, ∀ j ∈ B, columnShift G x r X j = 0) :
    B.card + finrank ℚ (P S) ≤
      finrank ℚ (Module.End.eigenspace (A).mulVecLin s) + finrank ℚ (eigenColumns G (P S) x r) := by
  let W := Module.End.eigenspace (A).mulVecLin s
  have e : W.map (pairCutPointEval B) = ⊤ := pairCut_point_modes h t l k
  have d := restrict_rank W (pairCutPointEval B)
  rw [e,finrank_top,finrank_pi,Fintype.card_coe] at d
  have c : (P S).map (columnShift G x r) ≤ W ⊓ LinearMap.ker (pairCutPointEval B) := by
    rintro _ ⟨X,p,rfl⟩
    have q : PairCutLocal G X := p.1.1
    exact ⟨column_mode h q.left x l k,LinearMap.mem_ker.mpr (funext fun j => f X p j j.property)⟩
  have a := Submodule.finrank_mono c
  have b := restrict_rank (P S) (columnShift G x r)
  change _ ≤ finrank ℚ W + finrank ℚ ↥(P S ⊓ LinearMap.ker (columnShift G x r))
  omega

lemma pairCut_modes_at (h : G.IsSRGWith 99 14 1 2) (t : (insert x S).card ≤ 7) :
    (insert x S).card + d₊ S ≤ 44 + finrank ℚ (C₊ S x) ∧
    (insert x S).card + d₊ S ≤ 54 + finrank ℚ (C₋ S x) := by
  have f (r : ℚ) (X : Matrix V V ℚ) (p : X ∈ P S) (j : V) (m : j ∈ insert x S) :
      columnShift G x r X j = 0 := by
    rcases mem_insert.mp m with rfl|u
    · have a : PairCutLocal G X := p.1.1
      rw [pairCut_near_shift a (.inl rfl),a.diag,mul_zero]
    exact pairCut_pin_shift h p u _ _
  have a := pairCut_mode_pin h t (s := -4) (by norm_num) (by norm_num) (f 3)
  have b := pairCut_mode_pin h t (s := 3) (by norm_num) (by norm_num) (f (-4))
  rw [show Module.End.eigenspace (A).mulVecLin (-4) = eigenspaceF G from rfl,finrank_eigenspaceF h] at a
  rw [show Module.End.eigenspace (A).mulVecLin 3 = eigenspaceE G from rfl,finrank_eigenspaceE h] at b
  exact ⟨a,b⟩

end Conway99.Correspondence
