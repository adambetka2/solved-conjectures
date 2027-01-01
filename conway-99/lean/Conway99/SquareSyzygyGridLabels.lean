module

public import Conway99.SquareSyzygyOrderedFree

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
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
variable {l w : V}
local notation "R₀" => squareSyzygyRootPairs G g t

local notation "r₀" => squareSyzygyRepeat G g t
local notation "d₀" => squareSyzygyShortfall G g t

open TriangleForest
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "p₀" => (Finset.card (squareSyzygyLabels G g t) : ℤ)
local notation "δ₀" => squareSyzygyExtend G

variable {S : Finset V}

lemma SquareSyzygyLevel.grid_tip (h : G.IsSRGWith 99 14 1 2)
    (s : (L₀) i j k) (m : S ∈ Diagonal.grids G) (a : i ∈ S) (b : j ∈ S) (c : k ∈ S) :
    common G i k = tips G i j := by
  apply eq_of_subset_of_card_le
  · have l := Diagonal.grid_closure h m a c (mem_across.mp s.swap.1).1
    intro w v
    have e : w ∈ S ∩ G.neighborFinset i := mem_inter.mpr ⟨l v,(mem_inter.mp v).1⟩
    rw [Diagonal.grid_neighbors h m a b s.1] at e
    exact (mem_union.mp e).resolve_left fun d => disjoint_left.mp (far_disjoint s.2.1) d v
  rw [tips_card h s.1,two h s.swap.1]

theorem SquareSyzygyLevel.in_grid (h : G.IsSRGWith 99 14 1 2)
    (s : (L₀) i j k) (m : S ∈ Diagonal.grids G) (a : i ∈ S) (b : j ∈ S) (c : k ∈ S) :
    squareSyzygyClosed G i j k = 1 := by
  have x := (Diagonal.full_turn h s.1 s.swap.1).mpr (s.grid_tip h m a b c)
  have y := (Diagonal.full_turn h s.flip.1 s.flip.swap.1).mpr (s.flip.grid_tip h m b a c)
  have z := s.swap.flip
  have w := (Diagonal.full_turn h z.1 z.swap.1).mpr (z.grid_tip h m c a b)
  simp [squareSyzygyClosed,Diagonal.closed,x,y,w]

def SquareSyzygySeen (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (S : Finset V) (x : V) :=
  ∃ j ∈ S, ∃ k ∈ S, SquareSyzygyLevel G g t x j k

lemma SquareSyzygyLevel.seen_neighbor (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k) (m : S ∈ Diagonal.grids G)
    (a : i ∈ S) (b : j ∈ S) (c : k ∈ S) (d : x ∈ common G i j) :
    SquareSyzygySeen G g t S x := by
  obtain ⟨u,v,q⟩ := circuit_of_across h s.1
  have z := s.swap.flip.diagonal h p q
  have l := Diagonal.grid_closure h m a b q.1
  rw [q.parents h] at d l
  simp only [mem_insert,mem_singleton] at d
  rcases d with d|d
  · subst x
    exact ⟨k,c,v,l (by simp),z.flip⟩
  subst x
  exact ⟨k,c,u,l (by simp),z.swap.flip⟩

theorem SquareSyzygyLevel.seen_grid (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k)
    (m : Diagonal.frame G i j k ∈ Diagonal.grids G) (d : x ∈ Diagonal.frame G i j k) :
    SquareSyzygySeen G g t (Diagonal.frame G i j k) x := by
  have a : i ∈ Diagonal.frame G i j k := by simp [Diagonal.frame]
  have b : j ∈ Diagonal.frame G i j k := by simp [Diagonal.frame]
  have c : k ∈ Diagonal.frame G i j k := by simp [Diagonal.frame]
  rw [Diagonal.mem_frame,← s.grid_tip h m a b c,← s.flip.grid_tip h m b a c] at d
  rcases d with d|d|d|d|d|d
  · exact d.symm ▸ (show SquareSyzygySeen G g t (Diagonal.frame G i j k) i from ⟨j,b,k,c,s⟩)
  · exact d.symm ▸ (show SquareSyzygySeen G g t (Diagonal.frame G i j k) j from ⟨i,a,k,c,s.flip⟩)
  · exact d.symm ▸ (show SquareSyzygySeen G g t (Diagonal.frame G i j k) k from ⟨i,a,j,b,s.swap.flip⟩)
  · exact s.seen_neighbor h p m a b c d
  · exact s.swap.seen_neighbor h p m a c b d
  exact s.flip.swap.seen_neighbor h p m b c a d

end Conway99.Correspondence
