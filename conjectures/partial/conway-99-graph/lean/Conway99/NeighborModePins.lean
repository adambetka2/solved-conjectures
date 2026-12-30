module

public import Conway99.NeighborModeValues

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
local notation "M₀" => neighborModeRoot G
local notation "D₀" => neighborMode G
local notation "T₀" => neighborModeSites G

def neighborModePinned (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (r : ℚ) (S : Finset V) : Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | X ∈ neighborMode G x r ∧ ∀ i ∈ S, ∀ j, X j i = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ _ => rfl⟩
  add_mem' := fun p q => ⟨Submodule.add_mem _ p.1 q.1,fun i m j => by
    rw [Matrix.add_apply,p.2 i m j,q.2 i m j,add_zero]⟩
  smul_mem' := fun a _ p => ⟨Submodule.smul_mem _ a p.1,fun i m j => by
    rw [Matrix.smul_apply,p.2 i m j,smul_zero]⟩

local notation "D₁" => neighborModePinned G

lemma neighborMode_pin_empty (x : V) (r : ℚ) : D₁ x r ∅ = D₀ x r := by
  ext X
  change (_ ∧ ∀ i ∈ (∅ : Finset V), ∀ j, _) ↔ _
  simp

lemma neighborMode_split (x : V) (r : ℚ) (S : Finset V) (i : V) :
    finrank ℚ ((D₁ x r S).map (pairCutColumn i)) + finrank ℚ (D₁ x r (insert i S)) =
    finrank ℚ (D₁ x r S) := by
  have d : D₁ x r S ⊓ LinearMap.ker (pairCutColumn i) = D₁ x r (insert i S) := by
    refine le_antisymm ?_ ?_
    · intro X p
      refine ⟨p.1.1,fun j m k => ?_⟩
      rcases mem_insert.mp m with rfl|b
      · exact congrFun (show pairCutColumn j X = 0 from p.2) k
      exact p.1.2 _ b k
    intro X p
    exact ⟨⟨p.1,fun j m => p.2 _ (mem_insert_of_mem m)⟩,
      LinearMap.mem_ker.mpr (funext (p.2 _ (mem_insert_self _ _)))⟩
  have t := restrict_rank (D₁ x r S) (pairCutColumn i)
  rwa [d] at t

lemma neighborMode_column (h : G.IsSRGWith 99 14 1 2) (t : r = 3 ∨ r = -4)
    (p : X ∈ D₀ x r) (e : G.Adj x i) : X.col i ∈ localModes G r x := by
  have d : X ∈ M₀ x := neighborMode_root h (by rcases t with rfl|rfl <;> norm_num)
    (by rcases t with rfl|rfl <;> norm_num) x p
  refine ⟨Module.End.mem_eigenspace_iff.mpr (funext ((neighborMode_iff.mp p).2 i e)),
    LinearMap.mem_ker.mpr (funext fun j => ?_)⟩
  exact neighborMode_zero_block h d j.property ((G.mem_neighborFinset _ _).mpr e)

lemma neighborMode_two_rows (h : G.IsSRGWith 99 14 1 2) (t : r = 3 ∨ r = -4)
    (f : G.Adj x z) (g : G.Adj y z)
    (p : X ∈ D₁ x r S) (m : y ∈ S) :
    X.col z ∈ Module.End.eigenspace (A).mulVecLin r ⊓
      LinearMap.ker (pairCutPointEval (T₀ x y)) := by
  have a := neighborMode_column h t p.1 f
  have d : X ∈ M₀ y := ⟨p.1.1,LinearMap.mem_ker.mpr (funext (p.2 y m))⟩
  refine ⟨a.1,LinearMap.mem_ker.mpr (funext fun j => ?_)⟩
  rcases (neighborMode_mem_sites.mp j.property).1 with u|u
  · exact congrFun (show atNeighbors G x (X.col z) = 0 from a.2)
      ⟨j.val,(G.mem_neighborFinset _ _).mpr u⟩
  exact neighborMode_zero_block h d ((G.mem_neighborFinset _ _).mpr u) ((G.mem_neighborFinset _ _).mpr g)

lemma neighborMode_pair_cost (h : G.IsSRGWith 99 14 1 2) (t : r = 3 ∨ r = -4)
    (e : G.Adj x y) (f : G.Adj x z) (g : G.Adj y z) (S : Finset V) :
    finrank ℚ (D₁ x r S) ≤ (if r = 3 then 69 else 49) +
      finrank ℚ (D₁ x r (insert z (insert y S))) := by
  have a : (D₁ x r S).map (pairCutColumn y) ≤ localModes G r x := by
    rintro _ ⟨X,p,rfl⟩
    exact neighborMode_column h t p.1 e
  have b : (D₁ x r (insert y S)).map (pairCutColumn z) ≤
      Module.End.eigenspace (A).mulVecLin r ⊓ LinearMap.ker (pairCutPointEval (T₀ x y)) := by
    rintro _ ⟨X,p,rfl⟩
    exact neighborMode_two_rows h t f g p (mem_insert_self _ _)
  have c := Submodule.finrank_mono a
  have d := Submodule.finrank_mono b
  have v := neighborMode_split (G := G) x r S y
  have w := neighborMode_split (G := G) x r (insert y S) z
  rcases t with rfl|rfl
  · rw [show finrank ℚ (localModes G 3 x) = 40 from (local_dimensions h x).1] at c
    rw [show Module.End.eigenspace (A).mulVecLin 3 = eigenspaceE G from rfl,
      (neighborMode_site_kernel h e).1] at d
    rw [ite_eq_left rfl]
    omega
  rw [show finrank ℚ (localModes G (-4) x) = 30 from (local_dimensions h x).2] at c
  rw [show Module.End.eigenspace (A).mulVecLin (-4) = eigenspaceF G from rfl,
    (neighborMode_site_kernel h e).2] at d
  rw [ite_eq_right (by norm_num : (-4 : ℚ) ≠ 3)]
  omega

end Conway99.Correspondence
