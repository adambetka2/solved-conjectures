module

public import Conway99.SquareSyzygyClawEdges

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
local notation "I₀" => SquareSyzygyClaw G g t
local notation "F₀" => SquareSyzygyFlag G g t
local notation "S₀" => squareSyzygySource G
local notation "W₀" => squareSyzygyClaws G g t
local notation "c₀" => squareSyzygyCenter G g t
variable {X Y Z : ↥(squareSyzygyClaws G g t)}
open scoped Classical
local notation "B₀" => squareSyzygyClawGraph G g t
local notation "A₀" => @squareSyzygyAux V _ _ G _ g t
variable {h : G.IsSRGWith 99 14 1 2}
local notation "T₀" => squareSyzygyLevelRows h g t
variable {U Z' : ↥(squareSyzygyClaws G g t)}

theorem squareSyzygy_claw_rows (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ)
    (h : G.IsSRGWith 99 14 1 2) :
    (squareSyzygyClaws G g t).card + (squareSyzygyClawGraph G g t).edgeFinset.card ≤
      (squareSyzygyLevelRows h g t).card := by
  let L := squareSyzygyLevelRows h g t
  let W := squareSyzygyClaws G g t
  let E := (squareSyzygyClawGraph G g t).edgeFinset
  let P (S : Finset V) := ∃ i ∈ S, ∃ j ∈ S, G.Adj i j
  have v : W.card ≤ (L.filter (fun S => ¬ P S)).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro X m
      have l := squareSyzygy_claw_vertex (G:=G) (g:=g) (t:=t) ⟨X,m⟩
      refine mem_filter.mpr ⟨l.row h,?_⟩
      rintro ⟨i,a,j,b,e⟩
      exact l.2.2.1 i a j b e
    intro X m Y n a
    have d : SquareSyzygyClaw G g t X.1 X.2 := squareSyzygy_mem_claws.mp m
    have e : SquareSyzygyClaw G g t Y.1 Y.2 := squareSyzygy_mem_claws.mp n
    exact Prod.ext (d.center h (by rw [a]; exact e)) a
  have e : E.card ≤ (L.filter P).card := by
    choose! f hf hr using (squareSyzygy_claw_edge (g:=g) (t:=t) h)
    apply card_le_card_of_injOn f
    · exact fun u m => mem_filter.mpr ⟨hf u m,(hr u m).2⟩
    intro a m b n d
    obtain ⟨X,Y,y,u,q,s⟩ := (hr a m).1
    obtain ⟨U,Z,z,w,r,l⟩ := (hr b n).1
    rw [q,r]
    exact squareSyzygy_claw_edge_unique u w (s.symm.trans (d.trans l))
  change W.card + E.card ≤ L.card
  rw [← card_filter_add_card_filter_not P,add_comm]
  exact Nat.add_le_add e v

theorem squareSyzygy_claw_count (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) :
    5 * ((W₀).card : ℤ) ≤ 2 * squareSyzygyFreeSize h g t := by
  have d (X : ↥(W₀)) : (B₀).degree X = 3 := by simpa using squareSyzygy_claw_degree h p X
  have w := (B₀).sum_degrees_eq_twice_card_edges
  simp only [d,sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at w
  have v := squareSyzygy_claw_rows g t h
  rw [squareSyzygy_level_size]
  omega

theorem squareSyzygy_claw_clear (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (m : (B₀).Adj X Y)
    (a : SquareSyzygyClearClaw X) (b : SquareSyzygyClearClaw Y) :
    45 ≤ squareSyzygyFreeSize h g t := by
  have l := squareSyzygy_claw_expansion h p m a b
  have q := squareSyzygy_claw_count (t:=t) h p
  omega

end Conway99.Correspondence
