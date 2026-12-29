module

public import Conway99.LabelTriples

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

open Diagonal

structure TipLink (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y z : V) where
  parent : V
  left : y ∈ across G x
  right : z ∈ across G x
  edge : G.Adj y z
  root : G.Adj x parent
  first : G.Adj y parent
  second : G.Adj z parent

namespace TipLink

variable {x y z u v w t : V} (h : G.IsSRGWith 99 14 1 2)
  (large : 11 ≤ Module.finrank (ZMod 3) (labels G))

noncomputable def make (m : y ∈ across G x) (n : z ∈ tips G y x) : TipLink G x y z := by
  let a := (mem_tips.mp n).2.choose
  have p := (mem_tips.mp n).2.choose_spec
  have q : x ≠ z := fun e => (mem_across.mp (reverse m)).2 (by rw [e]; exact (mem_tips.mp n).1)
  exact ⟨a,m,mem_across.mpr ⟨q,tip_private h (reverse m) n⟩,
    (mem_tips.mp n).1,(mem_common.mp p.1).2,(mem_common.mp p.1).1,p.2⟩

def flip (P : TipLink G x y z) : TipLink G x z y :=
  ⟨P.parent,P.right,P.left,P.edge.symm,P.root,P.second,P.first⟩

lemma sum (P : TipLink G x y z) (c : labels G) : c.val y + c.val z + c.val P.parent = 0 :=
  line_sum c P.edge P.first P.second

include h

lemma turn (P : TipLink G x y z) (Q : TipLink G x z u) (n : y ≠ u) :
    P.parent ≠ Q.parent ∧ ¬ G.Adj P.parent Q.parent := by
  have f : P.parent ≠ Q.parent := by
    intro e
    exact n (unique h P.second P.edge.symm P.first.symm Q.edge (by rw [e]; exact Q.second.symm))
  exact ⟨f,Diagonal.independent h P.right (mem_common.mpr ⟨P.root,P.second⟩)
    (mem_common.mpr ⟨Q.root,Q.first⟩)⟩

lemma distinct (P : TipLink G x y z) (Q : TipLink G x z u) (R : TipLink G x u v)
    (n : y ≠ u) : P.parent ≠ R.parent := by
  intro e
  have b := Star.common_pair h (P.turn h Q n).1 (mem_across.mp P.right).1
    P.root.symm Q.root.symm P.second.symm Q.first.symm
    (by rw [e]; exact R.first.symm) Q.second.symm
  exact b.elim (mem_across.mp Q.right).1.symm Q.edge.ne.symm

include large

lemma skip (P : TipLink G x y z) (Q : TipLink G x z u) (R : TipLink G x u v)
    (n : v ∉ tips G y x) : ¬ G.Adj P.parent R.parent := by
  intro b
  obtain ⟨a,xa,qa⟩ := triangle h Q.root
  have a₁ : y ≠ a := fun e => (mem_across.mp P.left).2 (by rw [e]; exact xa)
  have a₂ : v ≠ a := fun e => (mem_across.mp R.right).2 (by rw [e]; exact xa)
  have r : y ≠ v := by
    intro d
    have e := unique h P.edge P.first P.second (by rw [d]; exact R.edge.symm) Q.edge
    exact (mem_across.mp Q.right).2 (by rw [← e]; exact P.root)
  have z' (c : labels G) : c.val y + c.val v + c.val a = 0 := by
    have f := line_sum c P.root R.root b
    have g := line_sum c Q.root xa qa
    linear_combination P.sum c - Q.sum c + R.sum c - f + g
  obtain ⟨yv,ya,va⟩ := triple_complete h large r a₁ a₂ z'
  exact n (mem_tips.mpr ⟨yv,a,mem_common.mpr ⟨ya,xa⟩,va⟩)

lemma opposite (P : TipLink G x y z) (Q : TipLink G x z u) (R : TipLink G x u v)
    (S : TipLink G x v w) (T : TipLink G x w t) (U : TipLink G x t y)
    (yu : y ≠ u) (wy : w ≠ y) (tz : t ≠ z) (m : v ∉ tips G y x) (k : z ∉ tips G w x) :
    P.parent = S.parent := by
  obtain ⟨c,p⟩ := free_axis h large P.root
  obtain ⟨n,f⟩ := P.turn h Q yu
  obtain ⟨e,g⟩ := U.turn h P tz
  have a := p.away _ Q.root n f
  have b := p.away _ U.root e.symm (fun d => g d.symm)
  have j := p.away _ R.root (P.distinct h Q R yu) (P.skip h large Q R m)
  have d := p.away _ T.root (T.distinct h U P wy).symm (fun q => T.skip h large U P k q.symm)
  apply p.unit S.root
  linear_combination S.sum c - T.sum c + U.sum c - P.sum c + Q.sum c - R.sum c +
    p.value - a + j + d - b

lemma forbidden (P : TipLink G x y z) (Q : TipLink G x z u) (R : TipLink G x u v)
    (S : TipLink G x v w) (T : TipLink G x w t) (U : TipLink G x t y)
    (yu : y ≠ u) (wy : w ≠ y) (tz : t ≠ z) (zv : z ≠ v) (zw : z ≠ w)
    (m : v ∉ tips G y x) (k : z ∉ tips G w x) (j : u ∉ tips G t x) : False := by
  have a := P.opposite h large Q R S T U yu wy tz m k
  have b := Q.opposite h large R S T U P zv tz yu (fun e => k (Star.tip_swap e)) j
  have q := Star.common_pair h (P.turn h Q yu).1 (mem_across.mp P.right).1
    P.root.symm Q.root.symm P.second.symm Q.first.symm
    (by rw [a]; exact S.second.symm) (by rw [b]; exact T.first.symm)
  exact q.elim (mem_across.mp S.right).1.symm zw.symm

end TipLink

end Conway99.Ternary
