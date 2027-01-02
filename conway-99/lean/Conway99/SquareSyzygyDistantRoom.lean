module

public import Conway99.SquareSyzygyShortcutRepeat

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

local notation "R₀" => (D₀) x \ insert z ((N₀) z)
variable (m₀ : x ≠ z) (v₀ : c x = c z)

include r h p₀ n₁ m₀ v₀ in
lemma SquareSyzygyChart.room : (R₀).card ≤ 2 := by
  have v := B.sum_degrees_eq_twice_card_edges
  have d : ∀ i, B.degree i = 3 := fun i => by simpa using r.degree i
  simp only [d,sum_const,card_univ,smul_eq_mul] at v
  have u := r.distant_count h p₀ n₁ x
  rw [card_sdiff_of_subset (r.coincidence m₀ v₀),card_insert_of_notMem (by simp),r.degree]
  omega

include r h p₀ n₁ in
lemma SquareSyzygyChart.shortcut_gap (t : SquareSyzygyShortcut B G c x a b i) :
    i ∈ (D₀) x := by
  apply r.distant_neighbor t.closes
  intro l
  exact n₁.not_ge (r.square_order h p₀
    (show circuit B x a b i from ⟨t.left,t.right,t.start,t.central,t.finish,l.symm⟩))

include r h p₀ n₁ m₀ v₀ in
lemma SquareSyzygyChart.room_path (e : B.Adj z d) (k : B.Adj d b)
    (u : b ∈ (L₀) x) :
    ∃ i ∈ (R₀), G.Adj (c x) (c i) ∧ G.Adj (c d) (c i) := by
  obtain ⟨a,q,t,w⟩ := squareSyzygy_mem_layer.mp u
  have y := squareSyzygy_mem_distant.mp
    (r.coincidence m₀ v₀ (mem_insert_of_mem ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr e)))
  have l : SquareSyzygyShortcut B G c x a b d :=
    ⟨q,t,k.symm,w,fun g => y.2.1 (g ▸ q),by rw [v₀]; exact r.side e⟩
  obtain ⟨_,i,g,_,s,_⟩ := r.shortcut_turn h p₀ l
  have j := (r.shortcut_triangle l).2
  rw [← s] at j
  refine ⟨i,mem_sdiff.mpr ⟨r.shortcut_gap h p₀ n₁ g,?_⟩,g.closes,j⟩
  rw [mem_insert,_root_.SimpleGraph.mem_neighborFinset]
  rintro (rfl|p)
  · exact g.closes.ne v₀
  exact r.same_side p e j

include r h p₀ n₁ m₀ v₀ in
theorem SquareSyzygyChart.room_full (e : B.Adj z d)
    (p : ¬ ∃ i ∈ (R₀), G.Adj (c x) (c i) ∧ G.Adj (c d) (c i)) :
    ((N₀) d).erase z = (R₀) := by
  apply eq_of_subset_of_card_le
  · intro j l
    obtain ⟨q,t⟩ := mem_erase.mp l
    have u := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp t
    have w := (mem_across.mp (r.corner e u q.symm))
    rw [← v₀] at w
    refine mem_sdiff.mpr ⟨squareSyzygy_mem_distant.mpr
      ⟨fun g => w.1 (congrArg c g.symm),fun g => w.2 (r.side g),
       fun k => p (r.room_path h p₀ n₁ m₀ v₀ e u k)⟩,?_⟩
    rw [mem_insert,_root_.SimpleGraph.mem_neighborFinset]
    exact not_or.mpr ⟨q,r.no_triangle e u⟩
  rw [card_erase_of_mem ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr e.symm),r.degree]
  exact r.room h p₀ n₁ m₀ v₀

end Conway99.Correspondence
