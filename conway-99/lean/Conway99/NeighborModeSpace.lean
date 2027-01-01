module

public import Conway99.PairCutTips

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
variable {r s : ℚ}

def neighborMode (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) (r : ℚ) :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | X ∈ extendedSquares G ⊓ mixed G ∧
    ∀ i ∈ G.neighborFinset x, columnShift G i r X = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun i _ => map_zero (columnShift G i r)⟩
  add_mem' := fun p q => ⟨Submodule.add_mem _ p.1 q.1,fun i m =>
    by rw [map_add,p.2 i m,q.2 i m,add_zero]⟩
  smul_mem' := fun a _ p => ⟨Submodule.smul_mem _ a p.1,fun i m =>
    by rw [map_smul,p.2 i m,smul_zero]⟩

def NeighborModeBounds : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj], G.IsSRGWith 99 14 1 2 → ∀ x : V,
    finrank ℚ (squareSpace G) ≤ 200 + finrank ℚ (neighborMode G x 3) ∧
    finrank ℚ (squareSpace G) ≤ 330 + finrank ℚ (neighborMode G x (-4))

def neighborModeRoot (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (extendedSquares G ⊓ mixed G) ⊓ LinearMap.ker (pairCutColumn x)

theorem neighborMode_iff : X ∈ neighborMode G x r ↔ X ∈ E₀ ∧
    ∀ i, G.Adj x i → ∀ j, (A * X) j i = r * X j i := by
  change (_ ∧ ∀ i ∈ N x, columnShift G i r X = 0) ↔ _
  simp only [funext_iff,columnShift,LinearMap.coe_mk,AddHom.coe_mk,Matrix.col_apply,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Pi.zero_apply,sub_eq_zero,
    _root_.SimpleGraph.mem_neighborFinset]

lemma neighborMode_extended (h : G.IsSRGWith 99 14 1 2) (p : X ∈ E₀) :
    X.IsSymm ∧ (∀ i, X i i = 0) ∧ shift G X = 0 ∧
    ∀ ⦃i j k l⦄, circuit G i j k l → X i k = -X j l :=
  residue_extension_law h (by rw [pairCut_extension_eq h]; exact p)

lemma neighborMode_extended_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ ↥(E₀) = finrank ℚ (squareSpace G) + 364 := by
  rw [← pairCut_extension_eq h,LinearMap.finrank_range_of_inj (residue_extension_injective h),
    finrank_prod,thin_rank h]

lemma neighborMode_mixed (p : X ∈ E₀) (i j : V) :
    (A * X) i j + (A * X) j i + X i j = 0 := by
  have t : X ∈ mixed G := p.2
  have b := congrArg (fun M => M i j) t.2
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,Matrix.zero_apply] at b
  rw [symm_adj t.1 i j]
  exact b

lemma neighborMode_adjacent_total (h : G.IsSRGWith 99 14 1 2) (p : X ∈ E₀)
    (x : V) : ∑ i ∈ N x, X i x = 0 := by
  have a := neighborMode_mixed p x x
  rw [_root_.SimpleGraph.adjMatrix_mul_apply,(neighborMode_extended h p).2.1] at a
  linarith

lemma neighborMode_far_total (h : G.IsSRGWith 99 14 1 2) (p : X ∈ E₀) (x : V) :
    ∑ i ∈ O x, X i x = 0 := by
  obtain ⟨y,d,z,_⟩ := neighborMode_extended h p
  have a := congrArg Matrix.transpose (shift_centered h z)
  rw [Matrix.transpose_mul,y.eq,Matrix.transpose_zero] at a
  have t : ∑ i, X i x = 0 := by
    simpa [Matrix.mul_apply,TriangleForest.onesMatrix] using congrArg (fun M => M x x) a
  have b : O x = (univ \ N x).erase x := by ext i; simp [ne_comm]
  have c := sum_sdiff (f := fun i => X i x) (subset_univ (N x))
  rw [← add_sum_erase _ _ (show x ∈ univ \ N x by simp),d,zero_add,
    neighborMode_adjacent_total h p,add_zero,t] at c
  rw [b]
  exact c

end Conway99.Correspondence
