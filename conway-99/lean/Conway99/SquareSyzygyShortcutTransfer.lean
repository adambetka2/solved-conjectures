module

public import Conway99.SquareSyzygyShortcut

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

variable (e₀ : SquareSyzygyShortcut B G c x a b z)
  (d₀' : Function.Injective c)

variable (sₓ : ∀ j, c j = c x → j = x)
  (s_z : ∀ j, c j = c z → j = z)

include r in
omit [DecidableEq W] in
lemma SquareSyzygyChart.same_side (m : B.Adj z v) (l : B.Adj z b) :
    ¬ G.Adj (c b) (c v) := by
  by_cases e : b = v
  · exact fun g => g.ne (congrArg c e)
  exact (mem_across.mp (r.corner l.symm m e)).2

include r e₀ h p₀ sₓ s_z in
theorem SquareSyzygyChart.shortcut_transfer :
    ∃ v, B.Adj z v ∧ f z v = f x a := by
  obtain ⟨u,i,t,_,_,l⟩ := r.shortcut_turn h p₀ e₀
  obtain ⟨v,j,p,_,k,m⟩ := r.shortcut_turn h p₀ t.flip
  rw [r.reflected t.central.symm,l] at k
  have kj := s_z j k
  subst j
  obtain ⟨w,j',q,d,k',_⟩ := r.shortcut_turn h p₀ p.flip
  rw [r.reflected p.central.symm,m] at k'
  have kj' := sₓ j' k'
  subst j'
  have e : c v ≠ f x a := by
    intro g
    apply r.same_side p.finish.symm e₀.finish.symm
    rw [g,r.reflected e₀.start]
    exact r.linked e₀.central.symm e₀.start.symm e₀.left.symm
  have n : w ≠ a := fun g => r.no_triangle p.central q.central (by rw [g]; exact t.central.symm)
  refine ⟨v,p.finish.symm,?_⟩
  rw [r.reflected p.finish.symm]
  apply r.transfer h p₀ p.finish e
  intro l' f' g
  rw [r.neighbors p.central.symm q.central p.finish d p.right q.left.symm,
    mem_insert,mem_insert,mem_singleton] at f'
  rcases f' with rfl|rfl|rfl
  · rw [r.reflected e₀.start]
    exact r.linked t.central.symm e₀.start.symm t.left.symm
  · exact r.linked q.finish e₀.start n
  exact (g rfl).elim

end Conway99.Correspondence
