module

public import Conway99.SquareSyzygyMinimalSpectrum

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
local notation "R₀" => squareSyzygyRootPairs G g t
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
local notation "Z₀" => squareSyzygySignature G
variable {r : SquareSyzygyAxis G i a b} {c d e f : ↥(exterior G i a b)}

local notation "τ₀" => Diagonal.turn G
local notation "F₀" => SquareSyzygyOffGrids G g t

local notation "n₀" => squareSyzygyLoad G g t
local notation "K₀" => squareSyzygyLinks G

open TriangleForest
local notation "π₀" => projF G
local notation "m₀" => squareSyzygyTurnCost G g t
local notation "W₀" => squareSyzygyOuterNodes G g t
variable {S T : Finset V}
open scoped Classical
local notation "M₀" => squareSyzygyMates G g t
local notation "B₁" => squareSyzygyMateMap G g t
local notation "A" => G.adjMatrix ℚ
local notation "J₁" => squareSyzygyMinimalTest G g t
local notation "N₁" => LinearMap.ker (J₁)
local notation "D₁" => squareSyzygyOutsideMap G
local notation "B₀" => squareSyzygyOuterGraph G g t
lemma squareSyzygy_minimal_fiber (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (s : (L₀) i j k) (d : circuit G j u k v) :
    (W₀).filter (fun T => i ∈ T) = {{i,j,k},{i,u,v}} := by
  ext T
  simp only [mem_filter,mem_insert,mem_singleton]
  constructor
  · intro l
    obtain ⟨x,y,b,rfl⟩ := squareSyzygy_outer_root l.1 l.2
    rcases squareSyzygy_minimal_pair h p q e s x y b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|a
    · exact Or.inl rfl
    · exact Or.inl (by rw [pair_comm x y])
    exact Or.inr (by rw [← a.parents h,d.parents h])
  rintro (rfl|rfl)
  · exact ⟨squareSyzygy_mem_outer.mpr ⟨i,j,k,s,rfl⟩,by simp⟩
  exact ⟨squareSyzygy_mem_outer.mpr ⟨i,u,v,s.diagonal h p d,rfl⟩,by simp⟩

lemma squareSyzygy_minimal_distinct (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k)
    (d : circuit G j u k v) : ({i,j,k} : Finset V) ≠ {i,u,v} := by
  intro m
  have b := s.diagonal h p d
  have z : j ∈ ({i,u,v} : Finset V) := by rw [← m]; simp
  have y := squareSyzygy_outer_apart (squareSyzygy_mem_outer.mpr ⟨i,u,v,b,rfl⟩)
    z (show u ∈ ({i,u,v} : Finset V) by simp) d.2.2.1.ne
  exact (mem_across.mp y).2 d.2.2.1

lemma squareSyzygy_level_sum (s : (L₀) i j k) (w : V → ℚ) :
    (∑ x ∈ ({i,j,k} : Finset V), w x) = w i + (w j + w k) := by
  rw [sum_insert (by simp [(mem_across.mp s.1).1,(mem_across.mp s.swap.1).1]),
    sum_pair (mem_across.mp s.flip.swap.1).1]

theorem squareSyzygy_minimal_incidence (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {w : V → ℚ} (a : ∀ i, i ∉ (P₀) → w i = 0) (i : V) :
    ∑ S ∈ (W₀) with i ∈ S, ∑ j ∈ S, w j = (B₁) w i + 2 * w i := by
  by_cases m : i ∈ (P₀)
  · obtain ⟨j,k,s⟩ := squareSyzygy_label.mp m
    obtain ⟨u,v,d⟩ := circuit_of_across h s.flip.swap.1
    rw [squareSyzygy_minimal_fiber h p q e s d,sum_pair (squareSyzygy_minimal_distinct h p s d),
      squareSyzygy_level_sum s,squareSyzygy_level_sum (s.diagonal h p d),
      squareSyzygy_mates_sum h p q e s d]
    ring
  have b : (W₀).filter (fun S => i ∈ S) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro T l
    obtain ⟨j,k,s,_⟩ := squareSyzygy_outer_root (mem_filter.mp l).1 (mem_filter.mp l).2
    exact m (squareSyzygy_label.mpr ⟨j,k,s⟩)
  have z : (B₁) w i = 0 := by
    change (∑ j ∈ (M₀) i, w j) = 0
    rw [squareSyzygy_mates_empty m,sum_empty]
  rw [b,sum_empty,a i m,z,mul_zero,add_zero]

end Conway99.Correspondence
