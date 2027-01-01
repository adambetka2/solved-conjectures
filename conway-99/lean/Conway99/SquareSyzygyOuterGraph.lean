module

public import Conway99.SquareSyzygyOuterTransition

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

noncomputable def squareSyzygyOuterGraph (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) : _root_.SimpleGraph ↥(squareSyzygyOuterNodes G g t) where
  Adj X Y := ∃ i, SquareSyzygyTransition G X.val Y.val i
  symm := ⟨by rintro X Y ⟨i,p⟩; exact ⟨i,p.reverse⟩⟩
  loopless := ⟨by rintro X ⟨i,p⟩; exact p.different X.property rfl⟩

open scoped Classical
local notation "B₀" => squareSyzygyOuterGraph G g t
variable {X Y Z D : ↥(squareSyzygyOuterNodes G g t)}

noncomputable def squareSyzygyOuterTag (X Y : ↥(squareSyzygyOuterNodes G g t)) : V :=
  if m : (B₀).Adj X Y then Classical.choose
    (show ∃ i, (T₁) X.val Y.val i from m)
  else Classical.choose (card_pos.mp (show 0 < X.val.card from
    by rw [squareSyzygy_outer_size X.property]; decide))

local notation "f₀" => @squareSyzygyOuterTag V _ _ G _ g t

lemma squareSyzygy_tagged (m : (B₀).Adj X Y) :
    (T₁) X.val Y.val ((f₀) X Y) := by
  rw [squareSyzygyOuterTag,dite_eq_left m]
  exact Classical.choose_spec (show ∃ i, (T₁) X.val Y.val i from m)

lemma squareSyzygy_tag_symm (m : (B₀).Adj X Y) : (f₀) X Y = (f₀) Y X :=
  (squareSyzygy_tagged m.symm).tag (squareSyzygy_tagged m).right (squareSyzygy_tagged m).left

theorem squareSyzygy_tag_image (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (X : ↥(W₀)) :
    ((B₀).neighborFinset X).image ((f₀) X) = X.val := by
  ext i
  constructor
  · intro l
    obtain ⟨Y,m,rfl⟩ := mem_image.mp l
    exact (squareSyzygy_tagged ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)).left
  intro l
  obtain ⟨T,m,e⟩ := squareSyzygy_outer_step h p X.property l
  let Y : ↥(W₀) := ⟨T,m⟩
  have t : (B₀).Adj X Y := ⟨i,e⟩
  exact mem_image.mpr ⟨Y,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr t,
    e.tag (squareSyzygy_tagged t).left (squareSyzygy_tagged t).right⟩

lemma squareSyzygy_tag_ne (h : G.IsSRGWith 99 14 1 2)
    (m : (B₀).Adj X Y) (l : (B₀).Adj Y Z) (t : X ≠ Z) : (f₀) X Y ≠ (f₀) Y Z := by
  intro q
  have g' := squareSyzygy_tagged m
  rw [q] at g'
  exact t (Subtype.ext (g'.reverse.determined h (squareSyzygy_tagged l)
    Y.property X.property Z.property))

end Conway99.Correspondence
