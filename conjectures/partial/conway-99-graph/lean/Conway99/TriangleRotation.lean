module

public import Conway99.ParallelModes

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Diagonal

def rotations (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (turns G).map (boundary G)

def readColumn (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    Matrix V V ℚ →ₗ[ℚ] (↥(across G x) → ℚ) where
  toFun Y i := Y i x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def zeroColumn (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  squareSpace G ⊓ LinearMap.ker (readColumn G x)

def columnClasses (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (zeroColumn G x).map (rotations G).mkQ

def ColumnGeneration : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∃ x, zeroColumn G x ≤ rotations G

def directedTriple (i u v : V) : Matrix V V ℚ :=
  Matrix.single i u 1 + Matrix.single u v 1 + Matrix.single v i 1

def triangleTurn (i u v : V) : Matrix V V ℚ :=
  directedTriple i u v - (directedTriple i u v)ᵀ

omit [Fintype V] [DecidableRel G.Adj] in
lemma triple_supported (e : G.Adj i u) (f : G.Adj i v) (g : G.Adj u v) (n : ¬ G.Adj x y) :
    directedTriple i u v x y = 0 := by
  have a : ¬(i = x ∧ u = y) := fun h => n (h.1 ▸ h.2 ▸ e)
  have b : ¬(u = x ∧ v = y) := fun h => n (h.1 ▸ h.2 ▸ g)
  have d : ¬(v = x ∧ i = y) := fun h => n (h.1 ▸ h.2 ▸ f.symm)
  simp only [directedTriple,Matrix.add_apply,Matrix.single_apply,ite_eq_right a,ite_eq_right b,ite_eq_right d,zero_add]

omit [Fintype V] [DecidableRel G.Adj] in
lemma turn_supported (e : G.Adj i u) (f : G.Adj i v) (g : G.Adj u v) :
    triangleTurn i u v ∈ skewEdges G := by
  refine ⟨?_,fun a b n => ?_⟩
  · rw [triangleTurn,transpose_sub,transpose_transpose,neg_sub]
  rw [triangleTurn,Matrix.sub_apply,transpose_apply,triple_supported e f g n,
    triple_supported e f g (mt _root_.SimpleGraph.Adj.symm n),sub_self]

lemma rotate_single (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i u) (f : G.Adj i v) (g : G.Adj u v)
    (a : G.Adj x y) (b : G.Adj x z) (d : G.Adj y z) :
    Matrix.single i u (1 : ℚ) x y = Matrix.single u v (1 : ℚ) y z := by
  have l : (i = x ∧ u = y) ↔ (u = y ∧ v = z) := by
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,unique h e f g b d⟩
    rintro ⟨rfl,rfl⟩
    exact ⟨unique h g e.symm f.symm a.symm b.symm,rfl⟩
  simp only [Matrix.single_apply]
  grind

lemma triple_cyclic (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i u) (f : G.Adj i v) (g : G.Adj u v)
    (a : G.Adj x y) (b : G.Adj x z) (d : G.Adj y z) :
    directedTriple i u v x y = directedTriple i u v y z := by
  rw [directedTriple,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,
    rotate_single h e f g a b d,rotate_single h g e.symm f.symm a b d,
    rotate_single h f.symm g.symm e a b d]
  abel

lemma triangle_turn (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i u) (f : G.Adj i v) (g : G.Adj u v) :
    triangleTurn i u v ∈ turns G := by
  apply turns_mem h (turn_supported e f g)
  intro x y z a b d
  rw [triangleTurn,Matrix.sub_apply,Matrix.sub_apply,transpose_apply,transpose_apply,
    triple_cyclic h e f g a b d,triple_cyclic h e f g d.symm b.symm a.symm]

lemma rotate_column (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i u) (f : G.Adj i v) (g : G.Adj u v)
    (a : G.Adj x i) (b : u ∈ across G x) (d : v ∈ across G x) (j : V) :
    boundary G (triangleTurn i u v) j x = (if j = u then 1 else 0) - (if j = v then 1 else 0) := by
  obtain ⟨l,m⟩ := mem_across.mp b
  obtain ⟨r,s⟩ := mem_across.mp d
  rw [(turns_signs h (triangle_turn h e f g)).1,commutator_apply,triangleTurn,
    directedTriple,transpose_add,transpose_add,transpose_single,transpose_single,transpose_single]
  have w (k t : V) : (Matrix.single k t (1 : ℚ) * G.adjMatrix ℚ) j x =
      if j = k then G.adjMatrix ℚ t x else 0 := by
    by_cases q : j = k
    · rw [q,Matrix.single_mul_apply_same,one_mul,ite_eq_left rfl]
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ q,ite_eq_right q]
  simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,Matrix.sub_apply,
    Matrix.add_apply,Matrix.mul_single_apply_of_ne _ _ _ _ _ l,
    Matrix.mul_single_apply_of_ne _ _ _ _ _ r,Matrix.mul_single_apply_of_ne _ _ _ _ _ a.ne,w,
    _root_.SimpleGraph.adjMatrix_apply,ite_eq_left a.symm,ite_eq_right (mt _root_.SimpleGraph.Adj.symm m),
    ite_eq_right (mt _root_.SimpleGraph.Adj.symm s),ite_self]
  abel

end Conway99.Correspondence
