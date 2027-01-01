module

public import Conway99.SquareSyzygyLabelTotal

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {B : _root_.SimpleGraph W} [DecidableRel B.Adj]
  {i j k x y z u v a b : W} {S T : Finset W}

local notation "N₀" => B.neighborFinset

open Diagonal Rigidity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : W → V} {f : W → W → V}

variable (r : SquareSyzygyChart B G c f)
local notation "L₀" => squareSyzygyLayer B
local notation "d₀" => squareSyzygyCountAt B
variable {d e l w m n p q j' a' u' b' v' : W} {y₀ : V}
variable (h : G.IsSRGWith 99 14 1 2)
  (p₀ : ∀ ⦃i j⦄, B.Adj i j → c i ≠ f i j)

local notation "C₀" => univ.image c
local notation "Y₀" => squareSyzygyChartLabels B f

variable (n₁ : Fintype.card W < 18)
local notation "D₀" => squareSyzygyDistant B

local notation "I₀" => squareSyzygyIncidence B

local notation "E₀" => squareSyzygyChartEnds B f
local notation "A₀" => squareSyzygyChartAround G c
local notation "U₀" => squareSyzygyChartUnused B G c f

include r h p₀ in
lemma SquareSyzygyChart.ends_even (y : V) :
    ∃ k : ℕ, ((E₀) y).card = 2 * k := by
  classical
  let L : _root_.SimpleGraph W :=
    { Adj := fun i j => B.Adj i j ∧ f i j = y
      symm := ⟨fun _ _ m => ⟨m.1.symm,(r.reflected m.1).symm.trans m.2⟩⟩
      loopless := ⟨fun _ m => m.1.ne rfl⟩ }
  have d (i : W) : L.degree i = if i ∈ (E₀) y then 1 else 0 := by
    rw [← L.card_neighborFinset_eq_degree]
    by_cases m : i ∈ (E₀) y
    · rw [ite_eq_left m]
      obtain ⟨a,u,l⟩ := squareSyzygy_mem_ends.mp m
      have g : L.neighborFinset i = {a} := by
        ext j
        rw [_root_.SimpleGraph.mem_neighborFinset,mem_singleton]
        change B.Adj i j ∧ f i j = y ↔ j = a
        constructor
        · rintro ⟨v,q⟩
          exact r.label_injective h p₀ i
            ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr v)
            ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr u) (q.trans l.symm)
        rintro rfl
        exact ⟨u,l⟩
      rw [g,card_singleton]
    rw [ite_eq_right m,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro j e
    have q := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp e
    exact m (squareSyzygy_mem_ends.mpr ⟨j,q⟩)
  have v := L.sum_degrees_eq_twice_card_edges
  simp only [d,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] at v
  exact ⟨_,v⟩

include r h p₀ n₁ in
lemma SquareSyzygyChart.outside_ends (m : y₀ ∈ (Y₀)) (q : x ∉ (E₀) y₀) :
    (d₀) ((A₀) y₀) x ≤ 1 := by
  apply card_le_one.mpr
  intro i l j g
  by_contra v
  simp only [mem_inter,squareSyzygy_mem_around,_root_.SimpleGraph.mem_neighborFinset] at l g
  obtain ⟨d,k,u,w⟩ := r.third i x j
  have t : c x ≠ y₀ := fun e => disjoint_left.mp (r.external h p₀ n₁)
    (mem_image.mpr ⟨x,mem_univ _,e⟩) m
  apply q
  refine squareSyzygy_mem_ends.mpr ⟨d,k,r.transfer h p₀ k t ?_⟩
  intro a e p
  rw [r.neighbors l.2 g.2 k v u w,mem_insert,mem_insert,mem_singleton] at e
  rcases e with rfl|rfl|rfl
  · exact l.1.symm
  · exact g.1.symm
  exact (p rfl).elim

end Conway99.Correspondence
