module

public import Conway99.SquareSyzygyThetaArm

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {B : _root_.SimpleGraph W} [DecidableRel B.Adj]
  {i j x y z u v a b : W} {S T : Finset W}

local notation "N₀" => B.neighborFinset

open Diagonal
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : W → V} {f : W → W → V}

variable (r : SquareSyzygyChart B G c f)
local notation "L₀" => squareSyzygyLayer B
local notation "d₀" => squareSyzygyCountAt B
variable {d e l w m n p q j' a' u' b' v' : W} {y₀ : V}
variable (t : SquareSyzygyTheta B x z)
local notation "U₀" => squareSyzygyThetaSide B
local notation "H₀" => squareSyzygyCore B
local notation "J₀" => squareSyzygyRim B
local notation "R₀" => squareSyzygySurplus B

variable (h₂ : (squareSyzygySurplus B x z).card = 2)
variable (h : G.IsSRGWith 99 14 1 2)
  (p₀ : ∀ ⦃i j⦄, B.Adj i j → c i ≠ f i j)
variable (k : SquareSyzygyColor B G c x z u v y₀)
variable (l₀ : SquareSyzygyArm B x z a b u v)

include t r l₀ h p₀ k in
theorem SquareSyzygyArm.order (m : G.Adj (c x) y₀) (n : G.Adj (c z) y₀) :
    18 ≤ Fintype.card W := by
  by_contra! d
  have v₀ : G.Adj (c a) y₀ ∧ G.Adj (c b) y₀ := by
    rcases t.surplus_card r d with e|e
    · exact ⟨l₀.flip.empty r t.flip h p₀ k.flip (by rw [squareSyzygy_surplus_swap,e]) n,
        l₀.empty r t h p₀ k e m⟩
    exact ⟨l₀.filled r t e h p₀ k,
      l₀.flip.filled r t.flip (by rw [squareSyzygy_surplus_swap,e]) h p₀ k.flip⟩
  have f₁ : x ≠ b := fun e => t.non (e.symm ▸ l₀.zb.symm)
  exact (mem_across.mp (r.corner l₀.xa l₀.ab f₁)).1
    (Diagonal.unique h v₀.1 (r.side l₀.xa).symm m.symm (r.side l₀.ab) v₀.2.symm)

def SquareSyzygyMark (B : _root_.SimpleGraph W) (f : W → W → V) (x z a : W) (y : V) :=
  ∀ i j, B.Adj x i → B.Adj i j → B.Adj z j → i ≠ a → f i j = y

include r t l₀ in
lemma SquareSyzygyArm.mark_flip (p : SquareSyzygyMark B f x z a y₀) :
    SquareSyzygyMark B f z x b y₀ := by
  intro i j d m n e
  rw [r.reflected m]
  exact p j i n m.symm d (fun q => e (t.partner l₀.xa d (q ▸ m.symm) l₀.zb l₀.ab))

include r t l₀ in
lemma SquareSyzygyArm.mark_side (p : SquareSyzygyMark B f x z a y₀)
    (m : i ∈ (U₀) x z) (n : i ≠ u) : G.Adj (c i) y₀ := by
  obtain ⟨j,d,e,w⟩ := squareSyzygy_mem_layer.mp (squareSyzygy_mem_side.mp m).1
  obtain ⟨l,o,q⟩ := t.other d
  have aj : j ≠ a := by
    intro g
    subst j
    have xu := (r.layer_clear (squareSyzygy_mem_side.mp l₀.mu).1).1
    have bu : b ≠ u := fun f₁ => (squareSyzygy_mem_side.mp l₀.mu).2 (f₁ ▸ l₀.zb)
    have xb : x ≠ b := fun f₁ => t.non (f₁.symm ▸ l₀.zb.symm)
    have h₀ := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr e
    rw [r.neighbors l₀.xa.symm l₀.ab l₀.au xb xu bu,mem_insert,mem_insert,mem_singleton] at h₀
    have ib := (h₀.resolve_left w.symm).resolve_right n
    exact (squareSyzygy_mem_side.mp m).2 (ib.symm ▸ l₀.zb)
  rw [← p _ _ d q o aj]
  exact r.linked e.symm q (fun l₁ => (squareSyzygy_mem_side.mp m).2 (l₁.symm ▸ o))

include r t l₀ in
theorem SquareSyzygyArm.colored (p : SquareSyzygyMark B f x z a y₀) :
    SquareSyzygyColor B G c x z u v y₀ := by
  intro i m n d
  rcases mem_union.mp m with l|l
  · exact l₀.mark_side r t p l n
  exact l₀.flip.mark_side r t.flip (l₀.mark_flip r t p) l d

end Conway99.Correspondence
