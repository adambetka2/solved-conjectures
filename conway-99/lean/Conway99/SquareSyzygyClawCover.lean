module

public import Conway99.SquareSyzygyClawRecovery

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
open CornerForms
local notation "o₀" => squareSyzygyOrderedSize G g t

theorem squareSyzygy_claw_present (p : g ∈ LinearMap.ker (G₀))
    (v : t ∈ squareSyzygyValues h g) (e : (o₀) = 0) : (W₀).Nonempty := by
  obtain ⟨S,_,l⟩ := mem_image.mp v
  have m : S.val ∈ (T₀) := mem_filter.mpr ⟨S.property,(squareSyzygy_keep_value S).trans l⟩
  rcases squareSyzygy_claw_or_flag m with ⟨x,u⟩|⟨x,a,y,q⟩|⟨i,j,k,z⟩
  · exact ⟨_,squareSyzygy_mem_claws.mpr u⟩
  · exact ⟨_,squareSyzygy_mem_claws.mpr (q.source h p)⟩
  have d : (squareSyzygyLabels G g t).Nonempty :=
    ⟨i,mem_filter.mpr ⟨mem_univ _,j,k,z⟩⟩
  exact ((lt_irrefl 0) (((squareSyzygy_label_nonempty h p).mp d).trans_eq e)).elim

theorem squareSyzygy_cubic_half {W : Type*} [Fintype W] [DecidableEq W]
    {B : _root_.SimpleGraph W} [DecidableRel B.Adj] {U : Finset W}
    (d : ∀ X, (B.neighborFinset X).card = 3)
    (a : ∀ X ∈ U, ∀ Y ∈ U, ¬ B.Adj X Y) : 2 * U.card ≤ Fintype.card W := by
  have z (X : W) : squareSyzygyCountAt B U X + (if X ∈ U then 3 else 0) ≤ 3 := by
    split
    next m =>
      have q : U ∩ B.neighborFinset X = ∅ := by
        apply eq_empty_of_forall_notMem
        intro Y n
        exact a X m Y (mem_inter.mp n).1
          ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_inter.mp n).2)
      simp [squareSyzygyCountAt,q]
    next =>
      have l := card_le_card (show U ∩ B.neighborFinset X ⊆ B.neighborFinset X from inter_subset_right)
      rwa [add_zero,← d X]
  have v := sum_le_sum (s:=univ) fun X _ => z X
  have q : univ.filter (fun X => X ∈ U) = U := by ext; simp
  rw [sum_add_distrib,squareSyzygy_cubic_sum d,← sum_filter,q,sum_const,sum_const,
    card_univ,smul_eq_mul,smul_eq_mul] at v
  omega

noncomputable def squareSyzygyCollisions (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :=
  univ.filter (fun X : ↥(squareSyzygyClaws G g t) => ¬ SquareSyzygyClearClaw X)

theorem squareSyzygy_claw_cover (p : g ∈ LinearMap.ker (G₀))
    (v : squareSyzygyFreeSize h g t < 45) :
    (W₀).card ≤ 2 * (squareSyzygyCollisions G g t).card := by
  let U := univ.filter (fun X : ↥(W₀) => SquareSyzygyClearClaw X)
  have a : ∀ X ∈ U, ∀ Y ∈ U, ¬ (B₀).Adj X Y := by
    intro X m Y n e
    exact v.not_ge (squareSyzygy_claw_clear h p e (mem_filter.mp m).2 (mem_filter.mp n).2)
  have l := squareSyzygy_cubic_half (B:=B₀) (squareSyzygy_claw_degree h p) a
  have q : U.card + (squareSyzygyCollisions G g t).card = (univ : Finset ↥(W₀)).card :=
    card_filter_add_card_filter_not _
  rw [card_univ,Fintype.card_coe] at q
  rw [Fintype.card_coe] at l
  omega

end Conway99.Correspondence
