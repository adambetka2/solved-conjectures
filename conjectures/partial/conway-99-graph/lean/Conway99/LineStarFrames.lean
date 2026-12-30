module

public import Conway99.LineStarPotential

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l x : V} {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "C" => closedPeriods G
local notation "P" => periodSpace G
local notation "R" => Cells.Root G x false

local notation "F" => lineStarForm G
variable {a b d : Fin 7} {r : Cells.Root G x false} {t : ℚ}

variable {u v : V}

local notation "W" => edgeHalf G

structure LineStarNegative (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (Y : Matrix V V ℚ) : Prop where
  symm : Y.IsSymm
  diag : ∀ i, Y i i = 0
  eigen : Y * G.adjMatrix ℚ = (-4 : ℚ) • Y
  orthogonal : ∀ ⦃x⦄ (r : Cells.Root G x false) ⦃a b⦄, a ≠ b → lineStarBlock r Y a b = 0

def lineStarFrame (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {Y | LineStarNegative G Y}
  add_mem' := by
    rintro X Y (p : LineStarNegative G X) (q : LineStarNegative G Y)
    exact ⟨p.symm.add q.symm,fun i => by rw [Matrix.add_apply,p.diag,q.diag,add_zero],
      by rw [Matrix.add_mul,p.eigen,q.eigen,smul_add],
      fun x r a b e => by rw [map_add,Matrix.add_apply,p.orthogonal r e,q.orthogonal r e,add_zero]⟩
  zero_mem' := ⟨Matrix.isSymm_zero,fun i => rfl,by rw [Matrix.zero_mul,smul_zero],
    fun x r a b _ => by rw [map_zero,Matrix.zero_apply]⟩
  smul_mem' := by
    rintro c X (p : LineStarNegative G X)
    exact ⟨p.symm.smul _,fun i => by rw [Matrix.smul_apply,p.diag,smul_zero],
      by rw [Matrix.smul_mul,p.eigen,smul_comm c],
      fun x r a b e => by rw [map_smul,Matrix.smul_apply,p.orthogonal r e,smul_zero]⟩

lemma LineStarNegative.block (p : LineStarNegative G Y) (r : R) (a : Fin 7) :
    lineStarBlock r Y a a = 3 * (Y (r.pt a false) x + Y (r.pt a true) x) := by
  have E := lineStarBlock_sum r Y a
  rw [sum_eq_single a] at E
  · rw [p.eigen,Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,p.diag] at E
    simp only [smul_eq_mul] at E
    linarith
  · exact fun b _ n => p.orthogonal r n.symm
  · exact fun n => (n (mem_univ a)).elim

lemma LineStarNegative.pair (p : LineStarNegative G Y) (r : R)
    (u : G.Adj x i) (v : G.Adj x j) (e : G.Adj i j) :
    2 * Y i j = Y i x + Y j x := by
  obtain ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := lineStar_ends r u v e
  · have E := p.block r a
    rw [lineStarBlock_diag r p.symm p.diag] at E
    linarith
  · have E := p.block r a
    rw [lineStarBlock_diag r p.symm p.diag,p.symm.apply (r.pt a true) (r.pt a false)] at E
    linarith

theorem LineStarNegative.triangle (h : G.IsSRGWith 99 14 1 2) (p : LineStarNegative G Y)
    (a : G.Adj i j) (b : G.Adj j k) (c : G.Adj k i) : Y i j = Y j k := by
  obtain ⟨r⟩ := Cells.any_chart h k
  obtain ⟨s⟩ := Cells.any_chart h i
  have e := p.pair r c b.symm a
  have f := p.pair s a c.symm b
  rw [p.symm.apply i j,p.symm.apply i k] at f
  linarith

omit [Fintype V] [DecidableEq V] in
lemma lineStar_weight_close (Y : Matrix V V ℚ) : W Y ∈ closeSpace G :=
  ⟨half_symm _,fun _ _ _ n => half_off _ n⟩

end Conway99.Correspondence
