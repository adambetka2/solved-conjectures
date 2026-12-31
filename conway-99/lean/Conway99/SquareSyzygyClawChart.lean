module

public import Conway99.SquareSyzygyClawGraph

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

theorem squareSyzygy_claw_degree (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (X : ↥(W₀)) :
    ((B₀).neighborFinset X).card = 3 := by
  rw [← (squareSyzygy_claw_vertex X).1]
  apply card_bij (fun Y _ => (c₀) Y)
  · intro Y m
    exact squareSyzygy_neighbor_leaf ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
  · intro Y m Z n
    exact squareSyzygy_neighbor_unique h ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp n)
  intro a m
  obtain ⟨Y,u,v⟩ := squareSyzygy_neighbor_exists h p m
  exact ⟨Y,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr u,v⟩

theorem squareSyzygy_claw_chart (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) :
    SquareSyzygyChart (B₀) G (c₀) (A₀) := by
  refine ⟨squareSyzygy_claw_degree h p,fun m => (squareSyzygy_step m).1.1,?_,
    squareSyzygy_aux_symm h,?_⟩
  · intro X Y Z m n e
    exact mem_across.mpr ⟨fun l => e (squareSyzygy_neighbor_unique h m.symm n l),
      (squareSyzygy_claw_vertex Y).2.2.1 _ (squareSyzygy_neighbor_leaf m.symm)
        _ (squareSyzygy_neighbor_leaf n)⟩
  intro X Y Z m n e
  have v := squareSyzygy_neighbor_leaf m.symm
  rw [(squareSyzygy_step n).2.1,squareSyzygySource,mem_insert] at v
  have a := v.resolve_left fun l => e (squareSyzygy_neighbor_unique h m.symm n l)
  exact (mem_common.mp a).2.symm

def SquareSyzygyClearClaw (X : ↥(squareSyzygyClaws G g t)) :=
  SquareSyzygyClear (B₀) (c₀) (A₀) X

theorem squareSyzygy_claw_expansion (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (m : (B₀).Adj X Y)
    (s : SquareSyzygyClearClaw X) (r : SquareSyzygyClearClaw Y) :
    18 ≤ (W₀).card := by
  have u := (squareSyzygy_claw_chart (t:=t) h p).expansion h m s r
  rwa [Fintype.card_coe] at u

end Conway99.Correspondence
