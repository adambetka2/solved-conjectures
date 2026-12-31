module

public import Conway99.LineStarBounds
public import Conway99.TransportBound

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l x : V} {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "C" => closedPeriods G
local notation "P" => periodSpace G
local notation "R" => Cells.Root G x false

local notation "F" => lineStarForm G
variable {a b d : Fin 7} {r : Cells.Root G x false} {t : ℚ}

variable {u v : V}

lemma lineStar_commute_edge (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ closeSpace G) (d : ∀ i, X i i = 0) (c : A * X = X * A)
    (a : G.Adj i j) (b : G.Adj j k) (e : G.Adj k i) : X i j = X j k := by
  have E := symm_adj (G := G) p.1 i k
  rw [c,close_common p (fun _ => d k),close_common p (fun _ => d i),
    triangle_common h e b.symm a,triangle_common h e.symm a b.symm,
    sum_singleton,sum_singleton,p.1.apply j k] at E
  exact E.symm

lemma lineStar_commute_pair (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ closeSpace G) (c : A * X = X * A)
    (w : circuit G i u j v) : X i u + X i v = X j u + X j v := by
  have E := symm_adj (G := G) p.1 i j
  rw [c,close_common p (fun e => (w.missing h e.symm).elim),
    close_common p (fun e => (w.missing h e).elim),
    w.parents h,w.rot.rot.parents h,sum_pair w.2.1,sum_pair w.2.1.symm] at E
  exact E.symm.trans (add_comm _ _)

lemma lineStar_commute_square (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ closeSpace G) (c : A * X = X * A)
    (w : circuit G i u j v) : X i u = X v j := by
  have e := lineStar_commute_pair h p c w
  have f := lineStar_commute_pair h p c w.rot
  rw [p.1.apply i u,p.1.apply j u,p.1.apply i v,p.1.apply j v] at f
  rw [p.1.apply j v]
  linarith

lemma lineStar_transport (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ closeSpace G) (d : ∀ i, X i i = 0) (c : A * X = X * A)
    (a : G.Adj i j) (b : G.Adj u v) : X i j = X u v := by
  by_contra ne
  let W : V → V → ℤ := fun s t => if G.Adj s t then (if X s t = X i j then 1 else 0) else 0
  have T : Selection G W := by
    refine ⟨?_,?_,?_,?_⟩
    · intro s t
      unfold W
      split
      · split <;> simp
      · simp
    · intro s t
      simp only [W,_root_.SimpleGraph.adj_comm (G := G) (u := t) (v := s),p.1.apply s t]
    · intro s t e
      simp [W,e]
    · intro s t z e g k
      simp [W,e,g,lineStar_commute_edge h p d c e g k]
  have e : W ≠ 0 := by
    intro k
    have H := congrFun (congrFun k i) j
    simp [W,a] at H
  have f : W ≠ Rigidity.edge G := by
    intro k
    have H := congrFun (congrFun k u) v
    simp [W,b,Rigidity.edge,Ne.symm ne] at H
  have z : linkEnergy G W = 0 := by
    unfold linkEnergy squareSum flagSum
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun z _ =>
      sum_eq_zero fun v _ => ?_
    split
    · rename_i w
      simp [difference,W,w.2.2.1,w.2.2.2.2.1.symm,lineStar_commute_square h p c w]
    · rfl
  have q := cut_bound h T e f
  omega

end Conway99.Correspondence
