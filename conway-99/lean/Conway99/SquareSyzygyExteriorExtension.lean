module

public import Conway99.SquareSyzygyExteriorBalance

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

local notation "Σ₀" => squareSyzygyExteriorSquares G
local notation "Ω" => (↥(W₀) → ℚ)
local notation "𝓜" => squareSpace G

local notation "δ₀" => squareSyzygyExteriorPad G
local notation "P₀" => squareSyzygyExteriorRead G
local notation "T₀" => squareSyzygyExteriorMove G

local notation "m₀" => finrank ℚ (squareSpace G)
local notation "𝓟" => LinearMap.piMap (squareSyzygyExteriorRead G)

variable {S : Finset V}
local notation "G₀" => squareSyzygyGradient G
local notation "F₀" => squareSyzygyExteriorFlat G
local notation "E₀" => squareSyzygyExteriorLocal G
local notation "C₀" => squareSyzygyExteriorChange G
local notation "B₀" => squareSyzygyExteriorLoss G

lemma squareSyzygy_exterior_root : ({i,j,k} : Finset V) ∈ (W₀) ↔ (L₀) i j k := by
  refine ⟨fun m => ?_,fun l => squareSyzygy_mem_outer.mpr ⟨i,j,k,l,rfl⟩⟩
  obtain ⟨a,b,l,e⟩ := squareSyzygy_outer_root m (mem_insert_self i _)
  have p : a ∈ ({i,j,k} : Finset V) := by rw [e]; simp
  have q : b ∈ ({i,j,k} : Finset V) := by rw [e]; simp
  have u := (mem_across.mp l.1).1
  have v := (mem_across.mp l.swap.1).1
  have w := (mem_across.mp l.flip.swap.1).1
  simp only [mem_insert,mem_singleton] at p q
  have s := l.swap
  grind

lemma squareSyzygy_exterior_free (h : G.IsSRGWith 99 14 1 2) (m : S ∈ (W₀)) :
    S ∈ squareSyzygyFree h := by
  obtain ⟨i,j,k,l,rfl⟩ := squareSyzygy_mem_outer.mp m
  exact (mem_filter.mp (l.in_bucket h)).1

noncomputable def squareSyzygyExteriorExtend (f : Ω) (S : ↥(squareSyzygyTriples G)) : ℚ :=
  (δ₀) f S.val

theorem squareSyzygy_exterior_extend (h : G.IsSRGWith 99 14 1 2) (f : Ω) (S : Finset V) :
    squareSyzygyExtend G (squareSyzygyExteriorExtend f) S = (δ₀) f S := by
  by_cases m : S ∈ squareSyzygyTriples G
  · simp [squareSyzygyExtend,m,squareSyzygyExteriorExtend]
  have n : S ∉ (W₀) := fun r => m (mem_sdiff.mp (squareSyzygy_exterior_free h r)).1
  simp [squareSyzygyExtend,m,squareSyzygyExteriorPad,n]

theorem squareSyzygy_exterior_flat (h : G.IsSRGWith 99 14 1 2) {f : Ω} (a : f ∈ LinearMap.ker (T₀)) :
    squareSyzygyExteriorExtend f ∈ LinearMap.ker (G₀) := by
  apply (squareSyzygy_flat_iff h).mpr
  intro i j u k v q
  rw [squareSyzygy_exterior_extend h,squareSyzygy_exterior_extend h]
  by_cases b : (L₀) i j k
  · have c : (P₀) i 0 = (T₀) f i := by rw [map_zero,LinearMap.mem_ker.mp a]; rfl
    have d := (squareSyzygy_exterior_circuit h 0 f i).mp c _ _ _ _ b q
    exact sub_eq_zero.mp d.symm
  have d : ¬ (L₀) i u v := fun l =>
    b (l.diagonal h (Submodule.zero_mem _) q.rot).swap
  simp [squareSyzygyExteriorPad,squareSyzygy_exterior_root,b,d]

end Conway99.Correspondence
