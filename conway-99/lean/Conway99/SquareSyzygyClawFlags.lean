module

public import Conway99.Opposite
public import Conway99.SquareSyzygyCubicExpansion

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

def SquareSyzygyClaw (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (x : V) (S : Finset V) : Prop :=
  S.card = 3 ∧ (∀ a ∈ S, G.Adj x a) ∧ (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) ∧
  squareSyzygyExtend G g S = t

noncomputable def squareSyzygyClaws (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) : Finset (V × Finset V) := by
  classical
  exact univ.filter fun p => SquareSyzygyClaw G g t p.1 p.2

def SquareSyzygyFlag (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (x a y : V) : Prop :=
  G.Adj x a ∧ y ∈ across G x ∧ y ∈ across G a ∧ (∀ b ∈ common G x a, ¬ G.Adj y b) ∧
  squareSyzygyExtend G g {x,a,y} = t

def squareSyzygySource (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x a y : V) :=
  insert a (common G x y)

local notation "I₀" => SquareSyzygyClaw G g t
local notation "F₀" => SquareSyzygyFlag G g t
local notation "S₀" => squareSyzygySource G

lemma squareSyzygy_mem_claws : (x,S) ∈ squareSyzygyClaws G g t ↔ (I₀) x S := by
  classical
  simp [squareSyzygyClaws]

lemma SquareSyzygyFlag.reverse (p : (F₀) x a y) : (F₀) a x y :=
  ⟨p.1.symm,p.2.2.1,p.2.1,by rw [common_symm]; exact p.2.2.2.1,
    by rw [insert_comm]; exact p.2.2.2.2⟩

lemma SquareSyzygyFlag.omit (p : (F₀) x a y) : a ∉ common G x y :=
  fun m => (mem_across.mp p.2.2.1).2 (mem_common.mp m).2.symm

lemma SquareSyzygyFlag.erase (p : (F₀) x a y) :
    ((S₀) x a y).erase a = common G x y := erase_insert p.omit

theorem SquareSyzygyFlag.source (h : G.IsSRGWith 99 14 1 2)
    (e : g ∈ LinearMap.ker (G₀)) (p : (F₀) x a y) : (I₀) x ((S₀) x a y) := by
  have n (b : V) (z : b ∈ common G x y) : ¬ G.Adj a b := by
    obtain ⟨m,l⟩ := mem_common.mp z
    exact fun q => p.2.2.2.1 b (mem_common.mpr ⟨m,q⟩) l
  obtain ⟨u,v,q⟩ := circuit_of_across h p.2.1
  unfold squareSyzygySource
  refine ⟨by rw [card_insert_of_notMem p.omit,two h p.2.1],?_,?_,?_⟩
  · intro b m
    rcases mem_insert.mp m with rfl|l
    · exact p.1
    exact (mem_common.mp l).1
  · intro b m d l
    rcases mem_insert.mp m with rfl|mb <;> rcases mem_insert.mp l with rfl|ld
    · exact G.loopless.irrefl _
    · exact n _ ld
    · exact fun z => n _ mb z.symm
    exact squareSyzygy_common_independent h q.1 mb ld
  rw [q.parents h,← (squareSyzygy_flat_iff h).mp e a q,insert_comm]
  exact p.2.2.2.2

theorem SquareSyzygyFlag.determined (h : G.IsSRGWith 99 14 1 2)
    (p : (F₀) x a y) (q : (F₀) x a z)
    (e : (S₀) x a y = (S₀) x a z) : y = z :=
  Diagonal.corner_unique h p.2.1 q.2.1 (by rw [← p.erase,← q.erase,e])

end Conway99.Correspondence
