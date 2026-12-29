module

public import Conway99.BalancedPeriods
public import Mathlib.Combinatorics.SimpleGraph.Prod

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport

abbrev Cell := Fin 3 × Fin 3

def rook : _root_.SimpleGraph Cell :=
  (⊤ : _root_.SimpleGraph (Fin 3)).boxProd (⊤ : _root_.SimpleGraph (Fin 3))

instance rookDec : DecidableRel rook.Adj := fun x y =>
  decidable_of_iff ((x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1)) (by
    simp [rook,_root_.SimpleGraph.boxProd_adj])

variable {X : Matrix Cell Cell ℚ}

theorem rook_srg : rook.IsSRGWith 9 4 1 2 := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro v
    revert v
    decide
  · intro v w
    revert v w
    decide
  intro v w
  revert v w
  decide

def rookProduct (a b : Cell → ℚ) : Matrix Cell Cell ℚ := vecMulVec a b + vecMulVec b a

lemma rook_product_mixed {a b : Cell → ℚ} (p : rook.adjMatrix ℚ *ᵥ a = a)
    (q : rook.adjMatrix ℚ *ᵥ b = (-2 : ℚ) • b) : rookProduct a b ∈ mixed rook := by
  have s : (rookProduct a b).IsSymm := by
    rw [rookProduct,Matrix.IsSymm,transpose_add,transpose_vecMulVec,transpose_vecMulVec,add_comm]
  refine ⟨s,LinearMap.mem_ker.mpr ?_⟩
  have u : rook.adjMatrix ℚ * rookProduct a b = vecMulVec a b + (-2 : ℚ) • vecMulVec b a := by
    rw [rookProduct,Matrix.mul_add,mul_vecMulVec,mul_vecMulVec,p,q,smul_vecMulVec]
  have v := congrArg transpose u
  rw [transpose_mul,s.eq,TriangleForest.adjMatrix_transpose,transpose_add,transpose_smul,
    transpose_vecMulVec,transpose_vecMulVec] at v
  rw [shift_apply,u,v,rookProduct]
  module

def rookCorner (x y : Cell) : Cell := (x.1,y.2)

def rookPulse (x y i j : Cell) : ℤ :=
  (if i = x ∧ j = y then 1 else 0) + (if i = y ∧ j = x then 1 else 0) -
    (if i = rookCorner x y ∧ j = rookCorner y x then 1 else 0) -
    (if i = rookCorner y x ∧ j = rookCorner x y then 1 else 0)

lemma rook_circuit : ∀ x u y v : Cell, circuit rook x u y v →
    x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ ((u = rookCorner x y ∧ v = rookCorner y x) ∨
      (u = rookCorner y x ∧ v = rookCorner x y)) := by
  decide +kernel

lemma rook_pulse_symm : ∀ x y i j : Cell, rookPulse x y i j = rookPulse x y j i := by decide +kernel

lemma rook_pulse_close : ∀ x y i j : Cell, x.1 ≠ y.1 → x.2 ≠ y.2 →
    (i.1 = j.1 ∨ i.2 = j.2) → rookPulse x y i j = 0 := by decide +kernel

lemma rook_pulse_turn : ∀ x y i j : Cell, x.1 ≠ y.1 → x.2 ≠ y.2 → i.1 ≠ j.1 → i.2 ≠ j.2 →
    rookPulse x y i j = -rookPulse x y (rookCorner i j) (rookCorner j i) := by decide +kernel

def rookImpulse (x y : Cell) : Matrix Cell Cell ℚ := Matrix.of fun i j => (rookPulse x y i j : ℚ)

lemma rook_impulse_signs {x y : Cell} (a : x.1 ≠ y.1) (b : x.2 ≠ y.2) : rookImpulse x y ∈ signs rook := by
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    exact congrArg (Int.cast : ℤ → ℚ) (rook_pulse_symm x y j i)
  · intro i
    change (rookPulse x y i i : ℚ) = 0
    rw [rook_pulse_close x y i i a b (Or.inl rfl),Int.cast_zero]
  · intro i j e
    change (rookPulse x y i j : ℚ) = 0
    rw [rook_pulse_close x y i j a b (by
      rcases of_decide_eq_true (decide_eq_true e) with ⟨_,h⟩ | ⟨_,h⟩
      · exact Or.inr h
      · exact Or.inl h),Int.cast_zero]
  intro i u j v q
  obtain ⟨c,d,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ := rook_circuit i u j v q
  · change (rookPulse x y i j : ℚ) = -(rookPulse x y _ _ : ℚ)
    rw [rook_pulse_turn x y i j a b c d,Int.cast_neg]
  change (rookPulse x y i j : ℚ) = -(rookPulse x y _ _ : ℚ)
  rw [rook_pulse_symm x y (rookCorner j i),rook_pulse_turn x y i j a b c d,Int.cast_neg]

lemma rook_dual_symm (p : X ∈ squareDual rook) (x y : Cell) : X x y = X y x := p.1.apply y x

lemma rook_dual_square (p : X ∈ squareDual rook) {x y : Cell} (a : x.1 ≠ y.1) (b : x.2 ≠ y.2) :
    X x y = X (rookCorner x y) (rookCorner y x) := by
  have t := dual_orthogonal p (Submodule.mem_sup_left (Submodule.mem_sup_left (rook_impulse_signs a b)))
  have f (u v : Cell) : ∑ i, ∑ j, X i j * (if j = u ∧ i = v then (1 : ℚ) else 0) = X v u := by
    rw [sum_eq_single v,sum_eq_single u] <;> simp_all
  have e : (X * rookImpulse x y).trace = X y x + X x y - X (rookCorner y x) (rookCorner x y) -
      X (rookCorner x y) (rookCorner y x) := by
    rw [← f x y,← f y x,← f (rookCorner x y),← f (rookCorner y x)]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,rookImpulse,Matrix.of_apply,rookPulse]
    push_cast
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [e,rook_dual_symm p y,rook_dual_symm p (rookCorner y x)] at t
  linarith

lemma rook_dual_close (p : X ∈ squareDual rook) {x y : Cell} (a : x.1 = y.1 ∨ x.2 = y.2) :
    X x y = 0 := by
  let D : Matrix Cell Cell ℚ := Matrix.single x y 1 + Matrix.single y x 1
  have q : D ∈ closeSpace rook := by
    refine ⟨?_,?_⟩
    · rw [Matrix.IsSymm,transpose_add,transpose_single,transpose_single,add_comm]
    intro i j n e
    have h : ¬(x = i ∧ y = j) := by
      rintro ⟨rfl,rfl⟩
      revert n e
      revert a x y
      decide
    have k : ¬(y = i ∧ x = j) := by
      rintro ⟨rfl,rfl⟩
      revert n e
      revert a x y
      decide
    change Matrix.single x y (1 : ℚ) i j + Matrix.single y x (1 : ℚ) i j = 0
    rw [Matrix.single_apply,Matrix.single_apply,ite_eq_right h,ite_eq_right k,add_zero]
  have t := dual_orthogonal p (Submodule.mem_sup_left (Submodule.mem_sup_right q))
  rw [Matrix.mul_add,trace_add,trace_mul_comm,trace_mul_comm X,trace_single_mul,trace_single_mul,
    one_smul,one_smul,rook_dual_symm p y] at t
  linarith

def rowSlope (r s : Fin 3) (x : Cell) : ℚ := (if x.1 = r then 1 else 0) - (if x.1 = s then 1 else 0)

def cellSlope (r s c d : Fin 3) (x : Cell) : ℚ :=
  rowSlope r s x * ((if x.2 = c then 1 else 0) - (if x.2 = d then 1 else 0))

lemma row_slope_mode : ∀ r s : Fin 3, rook.adjMatrix ℚ *ᵥ rowSlope r s = rowSlope r s := by
  decide +kernel

def columnSlope (c d : Fin 3) (x : Cell) : ℚ :=
  (if x.2 = c then 1 else 0) - (if x.2 = d then 1 else 0)

lemma column_slope_mode : ∀ c d : Fin 3,
    rook.adjMatrix ℚ *ᵥ columnSlope c d = columnSlope c d := by
  decide +kernel

lemma cell_slope_mode : ∀ r s c d : Fin 3,
    rook.adjMatrix ℚ *ᵥ cellSlope r s c d = (-2 : ℚ) • cellSlope r s c d := by
  decide +kernel

lemma rook_dual_swap (p : X ∈ squareDual rook) (r s : Fin 3) (a : r ≠ s) :
    X (r,1) (s,0) = X (r,0) (s,1) ∧ X (r,2) (s,0) = X (r,0) (s,2) ∧
      X (r,2) (s,1) = X (r,1) (s,2) :=
  ⟨(rook_dual_square p (x := (r,0)) (y := (s,1)) a (show (0 : Fin 3) ≠ 1 by decide)).symm,
    (rook_dual_square p (x := (r,0)) (y := (s,2)) a (show (0 : Fin 3) ≠ 2 by decide)).symm,
    (rook_dual_square p (x := (r,1)) (y := (s,2)) a (show (1 : Fin 3) ≠ 2 by decide)).symm⟩

lemma rook_rows_first (p : X ∈ squareDual rook) :
    X (0,0) (1,2) = X (0,0) (1,1) ∧ X (0,1) (1,2) = X (0,0) (1,1) := by
  have z (x y : Cell) (a : x.1 = y.1 ∨ x.2 = y.2) := rook_dual_close p a
  have t (c d : Fin 3) := dual_orthogonal p (Submodule.mem_sup_right
    (rook_product_mixed (row_slope_mode 0 1) (cell_slope_mode 0 1 c d)))
  have a := t 0 1
  have b := t 0 2
  simp [Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_three,rookProduct,
    vecMulVec_apply,rowSlope,cellSlope,z,rook_dual_symm p (1,_) (0,_),
    rook_dual_swap p 0 1 (by decide)] at a b
  constructor <;> linarith

lemma rook_rows_second (p : X ∈ squareDual rook) :
    X (0,0) (2,2) = X (0,0) (2,1) ∧ X (0,1) (2,2) = X (0,0) (2,1) := by
  have z (x y : Cell) (a : x.1 = y.1 ∨ x.2 = y.2) := rook_dual_close p a
  have t (c d : Fin 3) := dual_orthogonal p (Submodule.mem_sup_right
    (rook_product_mixed (row_slope_mode 0 2) (cell_slope_mode 0 2 c d)))
  have a := t 0 1
  have b := t 0 2
  simp [Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_three,rookProduct,
    vecMulVec_apply,rowSlope,cellSlope,z,rook_dual_symm p (2,_) (0,_),
    rook_dual_swap p 0 2 (by decide)] at a b
  constructor <;> linarith

lemma rook_rows_third (p : X ∈ squareDual rook) :
    X (1,0) (2,2) = X (1,0) (2,1) ∧ X (1,1) (2,2) = X (1,0) (2,1) := by
  have z (x y : Cell) (a : x.1 = y.1 ∨ x.2 = y.2) := rook_dual_close p a
  have t (c d : Fin 3) := dual_orthogonal p (Submodule.mem_sup_right
    (rook_product_mixed (row_slope_mode 1 2) (cell_slope_mode 1 2 c d)))
  have a := t 0 1
  have b := t 0 2
  simp [Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_three,rookProduct,
    vecMulVec_apply,rowSlope,cellSlope,z,rook_dual_symm p (2,_) (1,_),
    rook_dual_swap p 1 2 (by decide)] at a b
  constructor <;> linarith

lemma rook_columns (p : X ∈ squareDual rook) :
    X (0,0) (2,1) = X (0,0) (1,1) ∧ X (1,0) (2,1) = X (0,0) (1,1) := by
  have z (x y : Cell) (a : x.1 = y.1 ∨ x.2 = y.2) := rook_dual_close p a
  have t (r s : Fin 3) := dual_orthogonal p (Submodule.mem_sup_right
    (rook_product_mixed (column_slope_mode 0 1) (cell_slope_mode r s 0 1)))
  have a := t 0 1
  have b := t 0 2
  simp [Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_three,rookProduct,
    vecMulVec_apply,rowSlope,columnSlope,cellSlope,z,rook_dual_symm p (1,_) (0,_),
    rook_dual_symm p (2,_) (0,_),rook_dual_symm p (2,_) (1,_),
    rook_dual_swap p 0 1 (by decide),rook_dual_swap p 0 2 (by decide),
    rook_dual_swap p 1 2 (by decide)] at a b
  constructor <;> linarith

lemma rook_dual_constant (p : X ∈ squareDual rook) (x y : Cell) (a : x.1 < y.1) (b : x.2 ≠ y.2) :
    X x y = X (0,0) (1,1) := by
  obtain ⟨r,c⟩ := x
  obtain ⟨s,d⟩ := y
  have e := rook_rows_first p
  have f := rook_rows_second p
  have g := rook_rows_third p
  have k := rook_columns p
  have i := rook_dual_swap p 0 1 (by decide)
  have j := rook_dual_swap p 0 2 (by decide)
  have l := rook_dual_swap p 1 2 (by decide)
  fin_cases r <;> fin_cases s <;> first
    | (exfalso; simp at a; done)
    | (fin_cases c <;> fin_cases d <;> first
        | (exfalso; simp at b; done)
        | rfl
        | simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,e,f,g,k,i,j,l])

lemma rook_adj {x y : Cell} :
    rook.Adj x y ↔ (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1) := by
  simp [rook,_root_.SimpleGraph.boxProd_adj]

lemma rook_unit_apply (x y : Cell) : nonedgeUnit rook x y =
    if x.1 ≠ y.1 ∧ x.2 ≠ y.2 then (1 : ℚ) else 0 := by
  rw [nonedgeUnit,Matrix.sub_apply,Matrix.sub_apply,Matrix.one_apply,
    _root_.SimpleGraph.adjMatrix_apply]
  by_cases a : x.1 = y.1 <;> by_cases b : x.2 = y.2 <;>
    simp [Prod.ext_iff,rook_adj,a,b,TriangleForest.onesMatrix]

theorem rook_periods : Module.finrank ℚ (periodSpace rook) = 0 := by
  rw [Submodule.finrank_eq_zero,eq_bot_iff]
  intro X p
  have q : X ∈ squareDual rook := p.1.1
  have e : X = X (0,0) (1,1) • nonedgeUnit rook := by
    ext x y
    rw [Matrix.smul_apply,rook_unit_apply,smul_eq_mul]
    split_ifs with h
    · rw [mul_one]
      rcases lt_or_gt_of_ne h.1 with l | l
      · exact rook_dual_constant q x y l h.2
      rw [rook_dual_symm q]
      exact rook_dual_constant q y x l h.2.symm
    · rw [mul_zero]
      exact rook_dual_close q (by tauto)
  have t : (X * nonedgeUnit rook).trace = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp p.1.2)
      ⟨nonedgeUnit rook,Submodule.mem_span_singleton_self _⟩
  have n : (nonedgeUnit rook * nonedgeUnit rook).trace = 36 := by decide +kernel
  rw [e,Matrix.smul_mul,trace_smul,n,smul_eq_mul] at t
  have c : X (0,0) (1,1) = 0 := by linarith
  rw [Submodule.mem_bot,e,c,zero_smul]

theorem no_uniform_period_bound : ¬ ∀ {V : Type} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {v k : ℕ},
    G.IsSRGWith v k 1 2 → 1 ≤ Module.finrank ℚ (periodSpace G) := by
  intro f
  have a := f rook_srg
  rw [rook_periods] at a
  omega

end Conway99.Correspondence
