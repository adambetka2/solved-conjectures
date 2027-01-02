module

public import Conway99.SquareSyzygyEndWitnesses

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

variable (n₂ : Fintype.card W = 16)

variable {D : Finset V} {t₁ t₂ t₃ : V}

variable {i' k' z' x' d' : W}

structure SquareSyzygyRing (B : _root_.SimpleGraph W) (x a b z i : W) : Prop where
  xa : B.Adj x a
  ab : B.Adj a b
  bz : B.Adj b z
  zi : B.Adj z i
  ix : B.Adj i x

variable (p₁ : SquareSyzygyRing B x a b z i)

include p₁ in
omit [Fintype W] [DecidableEq W] [DecidableRel B.Adj] in
lemma SquareSyzygyRing.turn : SquareSyzygyRing B a b z i x :=
  ⟨p₁.ab,p₁.bz,p₁.zi,p₁.ix,p₁.xa⟩

include p₁ in
omit [Fintype W] [DecidableEq W] [DecidableRel B.Adj] in
lemma SquareSyzygyRing.back : SquareSyzygyRing B z b a x i :=
  ⟨p₁.bz.symm,p₁.ab.symm,p₁.xa.symm,p₁.ix.symm,p₁.zi.symm⟩

include r p₁ in
omit [DecidableEq W] in
lemma SquareSyzygyChart.ring_ne : x ≠ b :=
  fun l => r.no_triangle p₁.bz p₁.zi (by rw [← l]; exact p₁.ix.symm)

include r h p₀ n₁ in
theorem SquareSyzygyChart.ring (x : W) :
    ∃ a b d z i, SquareSyzygyRing B a b d z i := by
  obtain ⟨x,a,m,b,p,t⟩ := r.pentagon h p₀ n₁ x
  obtain ⟨u,i,j,_⟩ := squareSyzygy_mem_layer.mp m
  obtain ⟨v,k,l,_⟩ := squareSyzygy_mem_layer.mp p
  exact ⟨u,a,b,v,x,j,t,l.symm,k.symm,i⟩

include r h p₀ n₁ p₁ in
theorem SquareSyzygyChart.ring_opposite (m : B.Adj i j)
    (u : x ≠ j) (v : z ≠ j) : f i j = f a b := by
  have t := squareSyzygy_mem_chart_labels.mpr
    (show ∃ x d, B.Adj x d ∧ f x d = f a b from ⟨a,b,p₁.ab,rfl⟩)
  have l : c i ≠ f a b := fun e => disjoint_left.mp (r.external h p₀ n₁)
    (mem_image_of_mem c (mem_univ i)) (by rw [e]; exact t)
  apply r.transfer h p₀ m l
  intro w e k
  rw [r.neighbors p₁.ix p₁.zi.symm m (r.ring_ne p₁.turn.turn.turn).symm u v,
    mem_insert,mem_insert,mem_singleton] at e
  rcases e with rfl|rfl|rfl
  · exact r.linked p₁.xa p₁.ab (r.ring_ne p₁)
  · rw [r.reflected p₁.ab]
    exact r.linked p₁.bz.symm p₁.ab.symm (r.ring_ne p₁.back)
  exact (k rfl).elim

end Conway99.Correspondence
