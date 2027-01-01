module

public import Conway99.SquareSyzygyClawCount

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

lemma squareSyzygy_free_sides (m : ({x,a,y} : Finset V) ∈ squareSyzygyFree h)
    (e : G.Adj x a) (n : a ≠ y) : ¬ G.Adj x y := by
  intro u
  obtain ⟨p,q⟩ := mem_sdiff.mp m
  by_cases z : G.Adj a y
  · apply (mem_sdiff.mp p).2
    apply _root_.SimpleGraph.mem_cliqueFinset_iff.mpr
    refine ⟨?_,(mem_powersetCard.mp (mem_sdiff.mp p).1).2⟩
    intro i s j l d
    simp only [Finset.mem_coe,mem_insert,mem_singleton] at s l
    rcases s with rfl|rfl|rfl <;> rcases l with rfl|rfl|rfl <;>
      first | exact (d rfl).elim | assumption | exact e.symm | exact u.symm | exact z.symm
  exact q (mem_union_left _ (mem_image.mpr
    ⟨(x,a,y),squareSyzygy_mem_sites.mpr ⟨e,u,n,z⟩,rfl⟩))

lemma squareSyzygy_flag_of_side (m : ({x,a,y} : Finset V) ∈ (T₀))
    (e : G.Adj x a) (n : x ≠ y) (l : a ≠ y) : (F₀) x a y := by
  obtain ⟨s,w⟩ := mem_filter.mp m
  have v := squareSyzygy_free_sides s e l
  have u := squareSyzygy_free_sides (h:=h) (by rw [insert_comm]; exact s) e.symm n
  refine ⟨e,mem_across.mpr ⟨n,v⟩,mem_across.mpr ⟨l,u⟩,?_,w⟩
  intro b r q
  obtain ⟨b₁,b₂⟩ := mem_common.mp r
  apply (mem_sdiff.mp s).2
  apply mem_union_right
  exact mem_image.mpr ⟨(b,x,y),squareSyzygy_mem_sites.mpr ⟨b₁.symm,q.symm,n,v⟩,by
    change ({x,mate h b x,y} : Finset V) = _
    rw [mate_eq h b₁.symm b₂.symm e]⟩

theorem squareSyzygy_claw_or_flag (m : S ∈ (T₀)) :
    (∃ x, (I₀) x S) ∨ (∃ x a y, (F₀) x a y) ∨ ∃ i j k, SquareSyzygyLevel G g t i j k := by
  have s := (mem_powersetCard.mp
    (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp m).1).1).1).2
  obtain ⟨i,j,k,n,u,v,rfl⟩ := card_eq_three.mp s
  by_cases e : G.Adj i j
  · exact .inr (.inl ⟨i,j,k,squareSyzygy_flag_of_side m e u v⟩)
  by_cases a : G.Adj i k
  · rw [pair_comm j k] at m
    exact .inr (.inl ⟨i,k,j,squareSyzygy_flag_of_side m a n v.symm⟩)
  by_cases b : G.Adj j k
  · rw [insert_comm i j,pair_comm i k] at m
    exact .inr (.inl ⟨j,k,i,squareSyzygy_flag_of_side m b n.symm u.symm⟩)
  by_cases q : ∀ x ∈ common G i j, ¬ G.Adj k x
  · exact .inr (.inr ⟨i,j,k,mem_across.mpr ⟨n,e⟩,mem_far.mpr
      ⟨mem_across.mpr ⟨u,a⟩,mem_across.mpr ⟨v,b⟩,q⟩,(mem_filter.mp m).2⟩)
  push Not at q
  obtain ⟨x,l,d⟩ := q
  refine .inl ⟨x,s,?_,fun _ y _ z => squareSyzygy_independent e a b y z,(mem_filter.mp m).2⟩
  intro y w
  simp only [mem_insert,mem_singleton] at w
  rcases w with rfl|rfl|rfl
  · exact (mem_common.mp l).1.symm
  · exact (mem_common.mp l).2.symm
  exact d.symm

end Conway99.Correspondence
