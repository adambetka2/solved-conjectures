module

public import Conway99.SquareSyzygyOuterGraph

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}

variable {S : Finset V} {w c d l r : V}
local notation "δ₀" => squareSyzygyExtend G

local notation "L₀" => SquareSyzygyLevel G g t
local notation "R₀" => squareSyzygyRootPairs G g t
local notation "o₀" => squareSyzygyOrderedSize G g t
variable {T U : Finset V}

local notation "W₀" => squareSyzygyOuterNodes G g t
local notation "P₀" => squareSyzygyLabels G g t

local notation "T₁" => SquareSyzygyTransition G

open scoped Classical
local notation "B₀" => squareSyzygyOuterGraph G g t
local notation "f₀" => @squareSyzygyOuterTag V _ _ G _ g t
variable {X Y Z D : ↥(squareSyzygyOuterNodes G g t)}

theorem squareSyzygy_outer_degree (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (X : ↥(W₀)) :
    ((B₀).neighborFinset X).card = 3 := by
  have t := squareSyzygy_tag_image h p X
  have v : Set.InjOn ((f₀) X) (↑((B₀).neighborFinset X) : Set ↥(W₀)) := by
    intro Y a Z b q
    have m := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp a
    have l := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp b
    rw [squareSyzygy_tag_symm m] at q
    exact by_contra fun s => squareSyzygy_tag_ne h m.symm l s q
  rw [← card_image_of_injOn v,t,squareSyzygy_outer_size X.property]

theorem squareSyzygy_outer_orbit (h : G.IsSRGWith 99 14 1 2) (p : g ∈ LinearMap.ker (G₀)) :
    SquareSyzygyOrbit (B₀) G (f₀) where
  degree := squareSyzygy_outer_degree h p
  mirror := squareSyzygy_tag_symm
  separate := fun {_X Y _Z} m l v => squareSyzygy_outer_apart Y.property
    (squareSyzygy_tagged m).right (squareSyzygy_tagged l).left (squareSyzygy_tag_ne h m l v)
  cross := fun m l v u t => (squareSyzygy_tagged l).cross
    (squareSyzygy_tagged m).right (squareSyzygy_tag_ne h m l v)
    (squareSyzygy_tagged u).left (squareSyzygy_tag_ne h l u t).symm

theorem squareSyzygy_outer_pentagon (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (t : ℚ) :
    ¬ SquareSyzygyPentagon (squareSyzygyOuterGraph G g t) := by
  rintro ⟨_,_,a,_,b,w⟩
  exact (squareSyzygy_outer_orbit (t:=t) h p).no_layer_edge h a b w

theorem squareSyzygy_short_order (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : t ∈ squareSyzygyShortLevels h g) :
    0 < (W₀).card ∧ (W₀).card ≤ 28 ∧ (o₀) ≤ 168 := by
  obtain ⟨_,a,b,_⟩ := squareSyzygy_short_repeated p s
  have d := squareSyzygy_outer_order h g t
  have w := (B₀).sum_degrees_eq_twice_card_edges
  have l : ∀ X, (B₀).degree X = 3 := fun i => by simpa using squareSyzygy_outer_degree h p i
  simp only [l,sum_const,card_univ,smul_eq_mul,Fintype.card_coe] at w
  omega

end Conway99.Correspondence
