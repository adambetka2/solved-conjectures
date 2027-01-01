module

public import Conway99.NegativeLayer

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "T" => contact G
local notation "U" => reduced G
local notation "B" => potential G
local notation "H" => halfLaplacian G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

local notation "Z" => doubleMove G
local notation "F" => projF G
local notation "D" => negativeLayer G

omit [DecidableEq V] in
lemma symmetric_range_bound (R S : Module.End ℚ (Matrix V V ℚ))
    (p : ∀ X, (R X).IsSymm) (c : ℚ)
    (t : ∀ X ∈ LinearMap.range R, (X * R (S X)).trace ≤ c * (X * X).trace) :
    tr (R ∘ₗ S) ≤ c * Module.finrank ℚ (LinearMap.range R) := by
  let M := LinearMap.range R
  let Q : LinearMap.BilinForm ℚ M := (pairing M).comp M.subtype
  have s : LinearMap.IsSymm Q := ⟨fun X Y => trace_mul_comm X.val Y.val⟩
  have u (v : M) (n : v ≠ 0) : 0 < Q v v := by
    have q : v.val.IsSymm := by
      obtain ⟨W,f⟩ := v.property
      rw [← f]
      exact p W
    change 0 < (v.val * v.val).trace
    refine lt_of_le_of_ne (symmetric_trace q) fun g => n ?_
    apply Subtype.ext
    apply eq_zero_of_trace_squares
    rw [q.eq]
    exact g.symm
  have d : R ∘ₗ S = M.subtype ∘ₗ R.rangeRestrict ∘ₗ S := rfl
  rw [d,LinearMap.trace_comp_comm']
  exact trace_bound Q s u _ c fun v => t v.val v.property

lemma double_negative_trace (h : G.IsSRGWith 99 14 1 2) : tr (D ∘ₗ Z) ≤ -1538 := by
  have t : tr (D ∘ₗ Z) ≤ (-769/22) * Module.finrank ℚ (LinearMap.range D) := by
    apply symmetric_range_bound _ _ (fun X => (negative_signs h X).symm)
    intro X p
    have w : D X = X := (negative_proj h).map_id _ p
    obtain ⟨f,rfl⟩ := negative_range p
    rw [← negative_adjoint h (potential_signs h _) (double_signs h _),w]
    exact negative_rayleigh h f
  rw [negative_dimension h] at t
  exact t.trans (by norm_num)

def adjustedMove (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  doubleMove G + (12 : ℚ) • signProjection G + (42 : ℚ) • negativeLayer G

local notation "R" => adjustedMove G

lemma adjusted_apply (X : Matrix V V ℚ) :
    R X = Z X + (12 : ℚ) • P X + (42 : ℚ) • D X := rfl

lemma adjusted_signs (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    Opposed G (R X) :=
  (signs G).add_mem ((signs G).add_mem (double_signs h X)
    ((signs G).smul_mem _ ((sign_proj h).map_mem X))) ((signs G).smul_mem _ (negative_signs h X))

lemma adjusted_adjoint (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) (q : Opposed G Y) :
    (R X * Y).trace = (X * R Y).trace := by
  simp only [adjusted_apply,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,
    trace_smul,double_adjoint h,sign_adjoint h,negative_adjoint h p q]

lemma adjusted_kernel (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareSpace G) :
    R X = 0 := by
  rw [adjusted_apply,double_mixed h p,(sign_proj h).map_id _ p.1,negative_mixed h p]
  module

lemma adjusted_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (LinearMap.range R) + Module.finrank ℚ (squareSpace G) ≤ 2079 := by
  have e : (signs G).map R = LinearMap.range R := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨X,_,rfl⟩
      exact ⟨X,rfl⟩
    rintro _ ⟨X,rfl⟩
    refine ⟨P X,(sign_proj h).map_mem X,?_⟩
    rw [adjusted_apply,adjusted_apply X,double_factor h,negative_factor h,
      (sign_proj h).map_id _ ((sign_proj h).map_mem _)]
  have t := restrict_rank (signs G) R
  rw [e,signs_dimension h] at t
  have s : squareSpace G ≤ signs G ⊓ LinearMap.ker R :=
    fun _ p => ⟨p.1,adjusted_kernel h p⟩
  exact (Nat.add_le_add_left (Submodule.finrank_mono s) _).trans_eq t

lemma adjusted_trace (h : G.IsSRGWith 99 14 1 2) : tr R = 22638 := by
  simp only [adjustedMove,map_add,map_smul,double_trace h,negative_trace h,sign_trace h,smul_eq_mul]
  norm_num

lemma adjusted_second (h : G.IsSRGWith 99 14 1 2) :
    tr (R ∘ₗ R) ≤ 429366 := by
  have a : P ∘ₗ P = P := LinearMap.ext fun X => (sign_proj h).map_id _ ((sign_proj h).map_mem X)
  have b : P ∘ₗ Z = Z := LinearMap.ext fun X => (sign_proj h).map_id _ (double_signs h X)
  have c : P ∘ₗ D = D := LinearMap.ext fun X => (sign_proj h).map_id _ (negative_signs h X)
  have t : Z ∘ₗ P = Z := by
    apply LinearMap.ext; intro X; rw [LinearMap.comp_apply,double_factor h]
  have s : D ∘ₗ P = D := by
    apply LinearMap.ext; intro X; rw [LinearMap.comp_apply,negative_factor h]
  have u : tr (Z ∘ₗ D) = tr (D ∘ₗ Z) := LinearMap.trace_comp_comm' _ _
  simp only [adjustedMove,LinearMap.add_comp,LinearMap.comp_add,LinearMap.smul_comp,
    LinearMap.comp_smul,a,b,c,t,s,negative_id h,map_add,map_smul,smul_eq_mul,
    double_trace h,negative_trace h,sign_trace h,u]
  linarith only [double_moment h,double_negative_trace h]

theorem double_rank (h : G.IsSRGWith 99 14 1 2) : 1194 ≤ Module.finrank ℚ (LinearMap.range R) := by
  let S : Module.End ℚ (Matrix V V ℚ) := (38 : ℚ) • LinearMap.id - R
  have t : tr (R ∘ₗ S) ≤ 361 * Module.finrank ℚ (LinearMap.range R) := by
    apply symmetric_range_bound _ _ (fun X => (adjusted_signs h X).symm)
    intro X e
    have p : Opposed G X := by obtain ⟨Y,rfl⟩ := e; exact adjusted_signs h Y
    have q := adjusted_signs h X
    have n := symmetric_trace (q.symm.sub (p.symm.smul (19 : ℚ)))
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,trace_sub,trace_smul,
      smul_eq_mul,trace_mul_comm (R X) X,adjusted_adjoint h p q] at n
    simp only [S,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,
      Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul]
    linarith only [n]
  simp only [S,LinearMap.comp_sub,LinearMap.comp_smul,LinearMap.comp_id,map_sub,map_smul,
    smul_eq_mul,adjusted_trace h] at t
  by_contra! e
  have d : (Module.finrank ℚ (LinearMap.range R) : ℚ) ≤ 1193 := by
    exact_mod_cast Nat.le_of_lt_succ e
  linarith only [d,t,adjusted_second h]

theorem double_upper (h : G.IsSRGWith 99 14 1 2) : Module.finrank ℚ (squareSpace G) ≤ 885 := by
  have u := double_rank h
  have w := adjusted_rank h
  omega

theorem double_bounds (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    287 ≤ Module.finrank ℚ (squareSpace G) ∧ Module.finrank ℚ (squareSpace G) ≤ 885 ∧
    56 ≤ Module.finrank ℚ (primitive c) ∧ Module.finrank ℚ (primitive c) ≤ 654 := by
  have t := double_upper h
  have u := turned_bounds h
  have e := primitive_exact h c
  omega

theorem double_threshold (h : G.IsSRGWith 99 14 1 2) :
    (Module.finrank ℚ (squareSpace G) ≤ 308 → Module.finrank ℚ (balancedSpace G) ≤ 98) ∧
    (Module.finrank ℚ (squareSpace G) ≤ 314 →
      Module.finrank ℚ (balancedSpace G) ≤ 99 + Module.finrank ℚ (silent G)) := by
  have t := square_upper h
  have q := boundary_kernel h
  have r := turned_kernel h
  unfold silent at t ⊢
  omega

end Conway99.Correspondence
