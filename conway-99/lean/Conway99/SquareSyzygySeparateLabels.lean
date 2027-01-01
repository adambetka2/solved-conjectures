module

public import Conway99.SquareSyzygyDistantStar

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

include r h p₀ n₁ in
lemma SquareSyzygyChart.opposite_distant (e : B.Adj x a) (l : c z = f x a)
    (u : B.Adj x b) : ¬ B.Adj z b := by
  intro v
  obtain ⟨i,m,p,q⟩ := r.third a x b
  have y : G.Adj (c z) (c i) := by rw [l]; exact (r.linked m.symm e p.symm).symm
  have o : z ≠ x := fun k => p₀ e ((congrArg c k.symm).trans l)
  exact r.no_shortcut h p₀ (r.injective h p₀ n₁) v u.symm o m q y

include r h p₀ n₁ in
theorem SquareSyzygyChart.external : Disjoint (C₀) (Y₀) := by
  apply disjoint_left.mpr
  intro l m w
  obtain ⟨z,_,rfl⟩ := mem_image.mp m
  obtain ⟨x,a,e,p⟩ := squareSyzygy_mem_chart_labels.mp w
  obtain ⟨b,v,t,_⟩ := r.third a x a
  obtain ⟨d,k,s,u⟩ := r.third a x b
  have y : G.Adj (c z) (c b) := by rw [← p]; exact (r.linked v.symm e t.symm).symm
  have q : G.Adj (c z) (c d) := by rw [← p]; exact (r.linked k.symm e s.symm).symm
  exact r.no_triangle v.symm k (r.distant_pair h p₀ n₁ q
    (r.opposite_distant h p₀ n₁ e p.symm k) y
    (r.opposite_distant h p₀ n₁ e p.symm v) u)

include r h p₀ n₁ in
theorem SquareSyzygyChart.distinct_count :
    8 * (18 - (Fintype.card W : ℤ)) * (Y₀).card ≤ 3 * (Fintype.card W : ℤ)^2 := by
  have u := r.outside h
  rw [sdiff_eq_self_of_disjoint (r.external h p₀ n₁).symm,
    card_image_of_injective _ (r.injective h p₀ n₁),card_univ] at u
  exact u

end Conway99.Correspondence
