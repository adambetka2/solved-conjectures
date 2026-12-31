module

public import Conway99.PairCutFifth
public import Conway99.OuterModes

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

def pairCutColumn (x : V) : Matrix V V ℚ →ₗ[ℚ] (V → ℚ) where
  toFun X := X.col x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pairCut_pure_at {r : ℚ} (p : X ∈ eigenColumns G (P S) x r)
    (n : r ≠ -(1/2)) :
    X.col x ∈ Module.End.eigenspace (A).mulVecLin r ∧
    ∀ y, x = y ∨ G.Adj x y → X y x = 0 := by
  obtain ⟨q,d⟩ := (eigenColumns_iff _ _ _).mp p
  have t : PairCutLocal G X := q.1.1
  refine ⟨Module.End.mem_eigenspace_iff.mpr (funext fun y => d y),fun y e => ?_⟩
  have a : columnShift G x r X = 0 := p.2
  have b := congrFun a y
  rw [pairCut_near_shift t e,Pi.zero_apply] at b
  rw [t.symm.apply x y]
  exact (mul_eq_zero.mp b).resolve_left (sub_ne_zero.mpr n.symm)

lemma pairCut_pure_fringe (h : G.IsSRGWith 99 14 1 2) {r : ℚ}
    (p : X ∈ eigenColumns G (P S) x r) (n : r ≠ -(1/2))
    (e : G.Adj x i) (m : i ∈ S) (f : G.Adj y i) : X y x = 0 := by
  have q := (pairCut_pure_at p n).2 y
  have t : PairCutLocal G X := p.1.1.1
  by_cases d : x = y ∨ G.Adj x y
  · exact q d
  rw [t.symm.apply x y]
  exact pairCut_pin_advances h p.1 e m
    (mem_advances.mpr ⟨f.symm,Diagonal.mem_across.mpr (not_or.mp d)⟩)

lemma pairCut_pure_support (h : G.IsSRGWith 99 14 1 2) {r : ℚ}
    (p : X ∈ eigenColumns G (P S) x r) (n : r ≠ -(1/2))
    (e : G.Adj x i) (m : i ∈ S) (f : G.Adj x u) (l : u ∈ S) :
    X.col x ∈ siteModes (Module.End.eigenspace (A).mulVecLin r) (outerPoints G {x,i,u}) := by
  obtain ⟨q,b⟩ := pairCut_pure_at p n
  refine ⟨q,fun y w => ?_⟩
  change X y x = 0
  by_contra v
  apply w
  rw [outer_mem]
  constructor
  · simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact v (b _ (.inl rfl))
    · exact v (b _ (.inr e))
    · exact v (b _ (.inr f))
  simp only [mem_insert,mem_singleton]
  rintro z (rfl|rfl|rfl) j
  · exact v (b _ (.inr j.symm))
  · exact v (pairCut_pure_fringe h p n e m j)
  exact v (pairCut_pure_fringe h p n f l j)

theorem pairCut_tip_rank (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x i) (m : i ∈ S) (f : G.Adj x u) (l : u ∈ S) (a : G.Adj i u) :
    finrank ℚ ((eigenColumns G (P S) x 3).map (pairCutColumn x)) ≤ 18 := by
  have t : G.IsNClique 3 {x,i,u} :=
    _root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨e,f,a⟩
  have d : (eigenColumns G (P S) x 3).map (pairCutColumn x) ≤
      siteModes (eigenspaceE G) (outerPoints G {x,i,u}) := by
    rintro _ ⟨Y,p,rfl⟩
    exact pairCut_pure_support h p (by norm_num) e m f l
  exact (Submodule.finrank_mono d).trans_eq (outer_mode_ranks h _ t).2.1

theorem pairCut_pure_split (x : V) (S : Finset V) (r : ℚ) :
    finrank ℚ ((eigenColumns G (P S) x r).map (pairCutColumn x)) + d₊ (insert x S) =
      finrank ℚ (eigenColumns G (P S) x r) := by
  have u : eigenColumns G (P S) x r ⊓ LinearMap.ker (pairCutColumn x) = P (insert x S) := by
    refine le_antisymm ?_ ?_
    · intro X p
      have t : PairCutLocal G X := p.1.1.1.1
      refine ⟨p.1.1.1,fun j m y => ?_⟩
      rcases mem_insert.mp m with rfl|b
      · rw [t.symm.apply y j]
        exact congrFun (show pairCutColumn j X = 0 from p.2) y
      exact p.1.1.2 j b y
    intro X p
    have d : X ∈ P S := ⟨p.1,fun i n => p.2 i (mem_insert_of_mem n)⟩
    have t : PairCutLocal G X := p.1.1
    have b (y : V) : X y x = 0 := by rw [t.symm.apply x y,p.2 x (mem_insert_self _ _)]
    refine ⟨(eigenColumns_iff _ _ _).mpr ⟨d,fun y => ?_⟩,
      LinearMap.mem_ker.mpr (funext b)⟩
    rw [b,mul_zero,_root_.SimpleGraph.adjMatrix_mul_apply]
    exact sum_eq_zero fun j _ => b j
  have z := restrict_rank (eigenColumns G (P S) x r) (pairCutColumn x)
  rw [u] at z
  exact z

theorem pairCut_tip_test (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v)
    (e : G.Adj x i) (f : G.Adj x u) :
    finrank ℚ (squareSpace G) ≤ 567 + finrank ℚ (P {x,v,j,u,i}) := by
  have n : x ∉ ({v,j,u,i} : Finset V) := by
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl)
    · exact q.rot.missing h f.symm
    · exact q.missing h e.symm
    · exact f.ne rfl
    exact e.ne rfl
  have a := pairCut_fifth_cost h q n
  have b := pairCut_tip_rank h (S := {v,j,u,i}) e (by simp) f (by simp) q.2.2.1
  have d := pairCut_pure_split (G := G) x {v,j,u,i} 3
  dsimp only at d
  omega

theorem pairCut_tip_witnesses (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v)
    (e : G.Adj x i) (f : G.Adj x u) (b : 551 ≤ finrank ℚ (squareSpace G))
    (t : P {x,v,j,u,i} = ⊥) :
    2 ≤ finrank ℚ ((eigenColumns G (P {v,j,u,i}) x 3).map (pairCutColumn x)) ∧
    finrank ℚ ((eigenColumns G (P {v,j,u,i}) x 3).map (pairCutColumn x)) ≤ 18 := by
  have d := pairCut_pure_split (G := G) x {v,j,u,i} 3
  dsimp only at d
  rw [t,finrank_bot,add_zero] at d
  exact ⟨d.symm ▸ pairCut_fifth_witnesses h q b x,
    pairCut_tip_rank h e (by simp) f (by simp) q.2.2.1⟩

end Conway99.Correspondence
