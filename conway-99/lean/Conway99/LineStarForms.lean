module

public import Conway99.RationalSurfaces
public import Conway99.RootAxes
public import Conway99.EdgeNine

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

def lineStarForm (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) where
  toFun X := (3 : ℚ) • X - X * G.adjMatrix ℚ
  map_add' X Y := by simp only [Matrix.add_mul, smul_add]; abel
  map_smul' t X := by simp only [Matrix.smul_mul, RingHom.id_apply, smul_sub]; module

omit [DecidableEq V] in
lemma lineStarForm_apply (X : Matrix V V ℚ) (i j : V) :
    lineStarForm G X i j = 3 * X i j - (X * A) i j := rfl

lemma lineStarForm_symm (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    (lineStarForm G X).IsSymm := by
  have a := ((dual_iff h).mp p.1.1).1
  have b := dual_product_symm h p.1.1
  change ((3 : ℚ) • X - X * A).IsSymm
  exact (a.smul _).sub b

lemma lineStarForm_diag (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) (i : V) :
    lineStarForm G X i i = 0 := by
  rw [lineStarForm_apply, ((dual_iff h).mp p.1.1).2.1, dual_product_diag h p.1.1]
  ring

lemma lineStarForm_edge (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) (e : G.Adj i j) :
    lineStarForm G X i j = -(X * A) i j := by
  rw [lineStarForm_apply, ((dual_iff h).mp p.1.1).2.2.1 e]
  ring

lemma lineStarForm_eigen (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    lineStarForm G X * A = (-4 : ℚ) • lineStarForm G X := by
  change ((3 : ℚ) • X - X * A) * A = (-4 : ℚ) • ((3 : ℚ) • X - X * A)
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,adjMatrix_sq_rat h]
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    centered_rows h p.1,smul_zero]
  module

lemma lineStar_neighbors (r : R) (f : V → ℚ) :
    ∑ a, (f (r.pt a false) + f (r.pt a true)) = ∑ y ∈ G.neighborFinset x, f y := by
  have h : ∑ a : Fin 7 × Bool, f (r.pt a.1 a.2) = ∑ y ∈ G.neighborFinset x, f y := by
    refine sum_bij (fun a _ => r.pt a.1 a.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun a _ => (G.mem_neighborFinset _ _).mpr (r.touch _ _)
    · intro a _ b _ hab
      exact Prod.ext (r.inj hab).1 (r.inj hab).2
    · intro y hy
      obtain ⟨a,s,e⟩ := r.onto _ ((G.mem_neighborFinset _ _).mp hy)
      exact ⟨(a,s),mem_univ _,e⟩
  rw [Fintype.sum_prod_type] at h
  simpa only [Fintype.sum_bool,add_comm] using h

end Conway99.Correspondence
