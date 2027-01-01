module

public import Conway99.SquareSyzygyShortcutTransfer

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

include h in
lemma squareSyzygy_triangle_unique (e : G.Adj y₁ y₂)
    (a : G.Adj y₁ y₃) (b : G.Adj y₂ y₃) (c : G.Adj y₁ y₄) (d : G.Adj y₂ y₄) : y₃ = y₄ :=
  card_le_one.mp (one h e).le y₃ (mem_common.mpr ⟨a,b⟩) y₄ (mem_common.mpr ⟨c,d⟩)

include h in
theorem squareSyzygy_triangle_labels (e : G.Adj y₁ y₂)
    (a : G.Adj y₁ y₃) (b : G.Adj y₂ y₃) (k : y₀ ≠ y₄)
    (p : ¬ G.Adj y₁ y₀) (q : ¬ G.Adj y₂ y₀) (v : ¬ G.Adj y₃ y₀)
    (u : ∃ t ∈ common G y₀ y₄, G.Adj y₁ t)
    (w : ∃ t ∈ common G y₀ y₄, G.Adj y₂ t)
    (l : ∃ t ∈ common G y₀ y₄, G.Adj y₃ t) : False := by
  obtain ⟨i,m,r⟩ := u
  obtain ⟨j,n,s⟩ := w
  obtain ⟨z,o,t⟩ := l
  have g : i ≠ j := by
    rintro rfl
    have d := squareSyzygy_triangle_unique h e r s a b
    exact v (d ▸ (mem_common.mp m).1.symm)
  have f : i ≠ z := by
    rintro rfl
    have d := squareSyzygy_triangle_unique h a r t e b.symm
    exact q (d ▸ (mem_common.mp m).1.symm)
  have d : j ≠ z := by
    rintro rfl
    have h₁ := squareSyzygy_triangle_unique h b s t e.symm a.symm
    exact p (h₁ ▸ (mem_common.mp n).1.symm)
  have c : ({i,j,z} : Finset V) ⊆ common G y₀ y₄ := by
    intro x e₁
    simp only [mem_insert,mem_singleton] at e₁
    rcases e₁ with rfl|rfl|rfl
    · exact m
    · exact n
    · exact o
  have h₁ := card_le_card c
  rw [card_eq_three.mpr ⟨_,_,_,g,f,d,rfl⟩] at h₁
  by_cases h₂ : G.Adj y₀ y₄
  · rw [one h h₂] at h₁; omega
  rw [two h (mem_across.mpr ⟨k,h₂⟩)] at h₁
  omega

include r h p₀ in
lemma SquareSyzygyChart.shared_neighbor (m : B.Adj x a) (n : B.Adj x b)
    (v : f x a = y₀) (u : f x b = y₄) :
    ¬ G.Adj (c x) y₀ ∧ ∃ t ∈ common G y₀ y₄, G.Adj (c x) t := by
  obtain ⟨i,s,k,l⟩ := r.third a x b
  rw [← v,← u]
  exact ⟨r.label_far h p₀ m, c i,mem_common.mpr
    ⟨(r.linked s.symm m k.symm).symm,(r.linked s.symm n l.symm).symm⟩,r.side s⟩

end Conway99.Correspondence
