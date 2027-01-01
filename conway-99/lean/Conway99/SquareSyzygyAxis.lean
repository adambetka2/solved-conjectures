module

public import Conway99.SquareSyzygyExchangeBounds
public import Conway99.WindowRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}
local notation "L₀" => SquareSyzygyLevel G g t
local notation "P₀" => squareSyzygyLabels G g t

structure SquareSyzygyAxis (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i a b : V) where
  ia : G.Adj i a
  ib : G.Adj i b
  ab : G.Adj a b
  left : ↥(exterior G i a b) ≃ ↥(exterior G a i b)
  right : ↥(exterior G i a b) ≃ ↥(exterior G b i a)
  move : Equiv.Perm ↥(exterior G i a b)
  first : ∀ c, G.Adj c.val (left c).val
  second : ∀ d, G.Adj d.val (right d).val
  bridge : ∀ d, G.Adj (right d).val (left (move d)).val

lemma squareSyzygy_exterior_rev :
    exterior G i a b = exterior G i b a := erase_right_comm

theorem squareSyzygy_axis_exists (h : G.IsSRGWith 99 14 1 2)
    (ia : G.Adj i a) (ib : G.Adj i b) (ab : G.Adj a b) :
    Nonempty (SquareSyzygyAxis G i a b) := by
  obtain ⟨L,hl⟩ := window_matching h ia ib ab
  have r : ∃ f : ↥(exterior G i a b) ≃ ↥(exterior G b i a), ∀ j, G.Adj j.val (f j).val := by
    rw [squareSyzygy_exterior_rev (i:=i)]
    exact window_matching h ib ia ab.symm
  have u : ∃ f : ↥(exterior G b i a) ≃ ↥(exterior G a i b), ∀ j, G.Adj j.val (f j).val := by
    rw [squareSyzygy_exterior_rev (i:=b),squareSyzygy_exterior_rev (i:=a)]
    exact window_matching h ab.symm ib.symm ia.symm
  obtain ⟨R,hr⟩ := r
  obtain ⟨C,hc⟩ := u
  refine ⟨⟨ia,ib,ab,L,R,R.trans (C.trans L.symm),hl,hr,fun d => ?_⟩⟩
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using hc (R d)

variable (r : SquareSyzygyAxis G i a b) (c d : ↥(exterior G i a b))

lemma SquareSyzygyAxis.card (h : G.IsSRGWith 99 14 1 2) (r : SquareSyzygyAxis G i a b) :
    Fintype.card ↥(exterior G i a b) = 12 := by
  rw [Fintype.card_coe,twelve_side h r.ia.symm r.ab r.ib]

lemma SquareSyzygyAxis.first_square : circuit G i a (r.left c).val c.val := by
  have u := c.property
  have v := (r.left c).property
  simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at u v
  exact ⟨v.2.1.symm,u.2.1.symm,r.ia,v.2.2,(r.first c).symm,u.2.2.symm⟩

lemma SquareSyzygyAxis.second_square : circuit G i b (r.right d).val d.val := by
  have u := d.property
  have v := (r.right d).property
  simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at u v
  exact ⟨v.2.1.symm,u.1.symm,r.ib,v.2.2,(r.second d).symm,u.2.2.symm⟩

lemma SquareSyzygyAxis.middle_square :
    circuit G (r.right d).val b a (r.left (r.move d)).val := by
  have u := (r.right d).property
  have v := (r.left (r.move d)).property
  simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at u v
  exact ⟨u.1,v.1.symm,u.2.2.symm,r.ab.symm,v.2.2,(r.bridge d).symm⟩

end Conway99.Correspondence
