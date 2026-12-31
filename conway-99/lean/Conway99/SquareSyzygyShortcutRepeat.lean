module

public import Conway99.SquareSyzygyTriangleLabels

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
variable {y₁ y₂ y₃ y₄ : V}
  (s_f : ∀ i j, c i = f a b → c j = f a b → i = j)

include r h p₀ e₀ sₓ s_z s_f in
theorem SquareSyzygyChart.shortcut_repeat : False := by
  obtain ⟨g,l⟩ := r.shortcut_triangle e₀
  have n : f x a ≠ f z b := by
    intro w
    have d := r.linked e₀.central.symm e₀.start.symm e₀.left.symm
    rw [r.reflected e₀.start.symm,w,r.reflected e₀.finish.symm] at d
    exact r.label_far h p₀ e₀.finish d
  obtain ⟨v,u,d⟩ := r.shortcut_transfer h p₀ e₀ sₓ s_z
  obtain ⟨v',u',d'⟩ := r.shortcut_transfer h p₀ e₀.flip s_z sₓ
  obtain ⟨p,q⟩ := r.shared_neighbor h p₀ e₀.start u' rfl d'
  obtain ⟨p',q'⟩ := r.shared_neighbor h p₀ u e₀.finish.symm d rfl
  obtain ⟨_,i,t,_,k,_⟩ := r.shortcut_turn h p₀ e₀
  obtain ⟨_,j,t',_,k',_⟩ := r.shortcut_turn h p₀ e₀.flip
  rw [r.reflected e₀.central.symm] at k'
  have m := s_f j i k' k
  subst j
  have s (j : W) (w : c j = c i) := s_f j i (w.trans k) k
  obtain ⟨a₁,m₁,w₁⟩ := r.shortcut_transfer h p₀ t sₓ s
  obtain ⟨a₂,m₂,w₂⟩ := r.shortcut_transfer h p₀ t' s_z s
  have y := r.shared_neighbor h p₀ m₁ m₂ w₁ w₂
  rw [k] at y
  exact squareSyzygy_triangle_labels h e₀.closes g l n p p' y.1 q q' y.2

include r h p₀ d₀' in
theorem SquareSyzygyChart.no_shortcut (m : B.Adj x a) (l : B.Adj a b)
    (u : x ≠ b) (v : B.Adj b z) (q : a ≠ z) : ¬ G.Adj (c x) (c z) :=
  fun k => r.shortcut_repeat h p₀ ⟨m,l,v,u,q,k⟩
    (fun _ n => d₀' n) (fun _ n => d₀' n) (fun _ _ g t => d₀' (g.trans t.symm))

include r h p₀ e₀ in
theorem SquareSyzygyChart.shortcut_order : 14 ≤ Fintype.card W := by
  by_contra! p
  exact r.no_shortcut h p₀ (r.small_injective h p₀ p)
    e₀.start e₀.central e₀.left e₀.finish e₀.right e₀.closes

end Conway99.Correspondence
