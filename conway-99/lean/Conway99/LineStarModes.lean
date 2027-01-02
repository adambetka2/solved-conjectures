module

public import Conway99.LineStarFrames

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

structure LineStarMode (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (t : ℚ) (Y : Matrix V V ℚ) : Prop where
  symm : Y.IsSymm
  diag : ∀ i, Y i i = 0
  eigen : Y * G.adjMatrix ℚ = t • Y

def lineStarModes (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (t : ℚ) :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {Y | LineStarMode G t Y}
  add_mem' := by
    rintro X Y (p : LineStarMode G t X) (q : LineStarMode G t Y)
    exact ⟨p.symm.add q.symm,fun i => by rw [Matrix.add_apply,p.diag,q.diag,add_zero],
      by rw [Matrix.add_mul,p.eigen,q.eigen,smul_add]⟩
  zero_mem' := ⟨Matrix.isSymm_zero,fun i => rfl,by rw [Matrix.zero_mul,smul_zero]⟩
  smul_mem' := by
    rintro c X (p : LineStarMode G t X)
    exact ⟨p.symm.smul _,fun i => by rw [Matrix.smul_apply,p.diag,smul_zero],
      by rw [Matrix.smul_mul,p.eigen,smul_comm c]⟩

def lineStarLevel (G : _root_.SimpleGraph V) (Y : Matrix V V ℚ) : Prop :=
  ∀ ⦃i j k⦄, G.Adj i j → G.Adj j k → G.Adj k i → Y i j = Y j k

lemma LineStarNegative.mode (p : LineStarNegative G Y) : LineStarMode G (-4) Y :=
  ⟨p.symm,p.diag,p.eigen⟩

lemma LineStarNegative.level (p : LineStarNegative G Y) (h : G.IsSRGWith 99 14 1 2) :
    lineStarLevel G Y := fun _ _ _ a b c => p.triangle h a b c

omit [DecidableEq V] in
lemma LineStarMode.edge (p : LineStarMode G t Y) (e : G.Adj i j) :
    W Y i j = Y i j := by
  rw [half_edge _ e,p.symm.apply i j]
  ring

omit [DecidableEq V] in
lemma LineStarMode.diag_mul (p : LineStarMode G t Y) (i : V) :
    (W Y * A) i i = 0 := by
  have E : (Y * A) i i = 0 := by rw [p.eigen,Matrix.smul_apply,p.diag,smul_zero]
  rw [← E,_root_.SimpleGraph.mul_adjMatrix_apply,_root_.SimpleGraph.mul_adjMatrix_apply]
  exact sum_congr rfl fun j f => p.edge ((G.mem_neighborFinset _ _).mp f)

omit [DecidableEq V] in
lemma LineStarMode.weight_rows (p : LineStarMode G t Y) (i : V) :
    ∑ j ∈ G.neighborFinset i, W Y i j = 0 := by
  rw [← _root_.SimpleGraph.mul_adjMatrix_apply,p.diag_mul]

omit [DecidableEq V] in
lemma LineStarMode.weight_center (p : LineStarMode G t Y) : W Y * J = 0 := by
  ext i j
  rw [Matrix.zero_apply,Matrix.mul_apply]
  simp only [TriangleForest.onesMatrix,Matrix.of_apply,mul_one]
  rw [← sum_subset (subset_univ (G.neighborFinset i)) (fun k _ e =>
      show W Y i k = 0 from half_off _ fun b => e ((G.mem_neighborFinset _ _).mpr b))]
  exact p.weight_rows i

lemma LineStarMode.weight_edge (p : LineStarMode G t Y) (h : G.IsSRGWith 99 14 1 2)
    (q : lineStarLevel G Y) (e : G.Adj i j) : (W Y * A) i j = W Y i j := by
  obtain ⟨k,b,c⟩ := Diagonal.triangle h e
  rw [close_common (lineStar_weight_close Y) (fun _ => half_off _ (by simp)),
    triangle_common h e b c,sum_singleton,p.edge b,p.edge e,p.symm.apply k i,q b.symm e c]

end Conway99.Correspondence
