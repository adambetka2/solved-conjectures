module

public import Conway99.OuterModes
public import Conway99.ProductMagnitude
public import Conway99.QuietPeriods
public import Conway99.EdgeNine

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Diagonal Module Rigidity CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ} {i j x y z u v : V} {T : Finset V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V

structure Slide (G : _root_.SimpleGraph V) (X : Matrix V V ℚ) : Prop where
  symm : X.IsSymm
  diag : ∀ i, X i i = 0
  edge : ∀ ⦃i j⦄, G.Adj i j → X i j = 0
  square : ∀ ⦃i u j v⦄, circuit G i u j v → X i j = X u v
  slide : ∀ ⦃x y z i⦄, G.Adj x y → G.Adj x z → G.Adj y z → G.Adj x i → X i y = X i z

def slideEdge (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (1 / 2 : ℚ) • periodEdges G

def slideMass (V : Type*) [Fintype V] := (1 / 4 : ℚ) • loads V

def slideLift (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  LinearMap.id + slideEdge G + (Matrix.diagonalLinearMap V ℚ ℚ).comp (slideMass V)

def slidePair (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X Y : Matrix V V ℚ) : ℚ :=
  3 * (X * Y).trace - 4 * (slideEdge G X * slideEdge G Y).trace

def SlideFamily (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Submodule ℚ (Matrix V V ℚ)) : Prop :=
  (∀ X ∈ H, Slide G X ∧ ∑ i, slideMass V X i = 0) ∧
  (∀ X ∈ H, (∀ Y ∈ H, slidePair G X Y = 0) → X = 0)

def SlideExtension : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ {X : Matrix V V ℚ}, Slide G X →
    ∀ i j, (G.adjMatrix ℚ * slideLift G X) i j = 3 * slideLift G X i j + slideMass V X j

def SlideRank : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ {H : Submodule ℚ (Matrix V V ℚ)}, SlideFamily G H →
    finrank ℚ H ≤ finrank ℚ (periodSpace G)

lemma Slide.exterior_sum (p : Slide G X) (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    (∑ i ∈ exterior G x y z, X y i) = (X * A) y x := by
  have m : y ∈ G.neighborFinset x := by simpa using e
  have n : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨b.ne.symm, by simpa using a⟩
  rw [_root_.SimpleGraph.mul_adjMatrix_apply, exterior]
  have s := sum_erase_add _ (X y) m
  have t := sum_erase_add _ (X y) n
  rw [p.diag, add_zero] at s
  rw [p.edge b, add_zero] at t
  exact t.trans s

lemma Slide.exchange (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    (X * A) y x = (X * A) x y := by
  obtain ⟨z,i,j⟩ := Diagonal.triangle h e
  let a : G.Dart := ⟨(x,y),e⟩
  have m : (∑ b ∈ (parallel G).neighborFinset a, X y b.fst) =
      ∑ b ∈ (parallel G).neighborFinset a, X x b.snd := by
    refine sum_congr rfl fun b k => ?_
    have q : circuit G x y b.snd b.fst :=
      square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp k)
    exact (p.square q).symm
  rw [← p.exterior_sum e i j, ← p.exterior_sum e.symm j i]
  exact (parallel_sum (a := a) h i j (X y)).symm.trans
    (m.trans (parallel_sum_snd (a := a) h i j (X x)))

lemma slide_edge_symm (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ) :
    (slideEdge G X).IsSymm :=
  (half_symm (G := G) (X * G.adjMatrix ℚ)).smul (1/2 : ℚ)

lemma slide_edge_off (X : Matrix V V ℚ) (e : ¬ G.Adj i j) : slideEdge G X i j = 0 := by
  rw [slideEdge,LinearMap.smul_apply,period_edges_apply,Matrix.smul_apply,half_off _ e,smul_zero]

lemma Slide.edge_val (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    slideEdge G X x y = (X * A) x y / 2 := by
  rw [slideEdge,LinearMap.smul_apply,period_edges_apply,Matrix.smul_apply,half_edge _ e,
    p.exchange h e,smul_eq_mul]
  ring

lemma Slide.triangle (p : Slide G X) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    slideEdge G X x y = slideEdge G X x z := by
  rw [p.edge_val h e,p.edge_val h a,← p.exchange h e,← p.exchange h a,
    _root_.SimpleGraph.mul_adjMatrix_apply,_root_.SimpleGraph.mul_adjMatrix_apply]
  congr 1
  refine sum_congr rfl fun i m => ?_
  rw [p.symm.apply i y,p.symm.apply i z,p.slide e a b (by simpa using m)]

omit [DecidableEq V] in
lemma slide_mass (X : Matrix V V ℚ) (i : V) : slideMass V X i = loads V X i / 4 := by
  rw [slideMass,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma Slide.near (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (i : V) :
    ∑ j ∈ G.neighborFinset i, slideEdge G X i j = 4 * slideMass V X i := by
  have a : ∑ j ∈ G.neighborFinset i, slideEdge G X i j = (X * A * A) i i / 2 := by
    rw [_root_.SimpleGraph.mul_adjMatrix_apply,Finset.sum_div]
    exact sum_congr rfl fun j m => p.edge_val h (by simpa using m)
  have d : (X * A) i i = 0 := by
    rw [_root_.SimpleGraph.mul_adjMatrix_apply]
    exact sum_eq_zero fun j m => p.edge (by simpa using m)
  rw [a,Matrix.mul_assoc,adjMatrix_sq_rat h,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.smul_apply,p.diag,d,slide_mass,loads_ones]
  simp only [smul_eq_mul]
  ring

lemma Slide.edge_sum (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (i : V) :
    ∑ j, slideEdge G X i j = 4 * slideMass V X i := by
  rw [← p.near h i]
  exact (sum_subset (subset_univ (G.neighborFinset i))
    (fun j _ n => slide_edge_off X (by simpa using n))).symm

lemma slide_lift (X : Matrix V V ℚ) :
    slideLift G X = X + slideEdge G X + diagonal (slideMass V X) := rfl

lemma Slide.symmetric (p : Slide G X) : (slideLift G X).IsSymm :=
  (p.symm.add (slide_edge_symm G X)).add (isSymm_diagonal _)

lemma Slide.diagonal (p : Slide G X) (i : V) : slideLift G X i i = slideMass V X i := by
  rw [slide_lift,Matrix.add_apply,Matrix.add_apply,p.diag,slide_edge_off _ (G.loopless.irrefl i),
    diagonal_apply_eq,zero_add,zero_add]

lemma Slide.adjacent (p : Slide G X) (e : G.Adj i j) :
    slideLift G X i j = slideEdge G X i j := by
  rw [slide_lift,Matrix.add_apply,Matrix.add_apply,p.edge e,diagonal_apply_ne _ e.ne,
    zero_add,add_zero]

lemma slide_far (X : Matrix V V ℚ) (n : i ≠ j) (e : ¬ G.Adj i j) :
    slideLift G X i j = X i j := by
  rw [slide_lift,Matrix.add_apply,Matrix.add_apply,slide_edge_off _ e,diagonal_apply_ne _ n,
    add_zero,add_zero]

lemma Slide.row (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (i : V) :
    loads V (slideLift G X) i = 9 * slideMass V X i := by
  rw [slide_lift,loads_apply]
  simp only [Matrix.add_apply,sum_add_distrib,diagonal_apply,sum_ite_eq,mem_univ,ite_true]
  rw [p.edge_sum h,← loads_apply,slide_mass]
  ring

end Conway99.Correspondence
