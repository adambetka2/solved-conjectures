module

public import Conway99.EdgeGap
public import Conway99.WedgeRelations

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

section Rows

variable {D : Type*} [Fintype D] [DecidableEq D] {E H R X Y : Matrix D D ℚ} {a : D}

def rowFold (E X : Matrix D D ℚ) (a : D) : ℚ := (X * E) a a

omit [DecidableEq D] in
lemma fold_rows : (∑ a, rowFold E X a) = foldTrace E X := rfl

omit [DecidableEq D] in
lemma row_add : rowFold E (X + Y) a = rowFold E X a + rowFold E Y a := by
  rw [rowFold,Matrix.add_mul,Matrix.add_apply]; rfl

omit [DecidableEq D] in
lemma row_sub : rowFold E (X - Y) a = rowFold E X a - rowFold E Y a := by
  rw [rowFold,Matrix.sub_mul,Matrix.sub_apply]; rfl

omit [DecidableEq D] in
lemma row_smul (c : ℚ) : rowFold E (c • X) a = c * rowFold E X a := by
  rw [rowFold,Matrix.smul_mul,Matrix.smul_apply]; rfl

omit [DecidableEq D] in
lemma row_transpose (s : Eᵀ = E) (p : Xᵀ * E = E * Xᵀ) : rowFold E Xᵀ a = rowFold E X a := by
  rw [rowFold,rowFold,p,← Matrix.transpose_apply (X * E),transpose_mul,s]

omit [DecidableEq D] in
lemma commute_product (p : X * E = E * X) (q : Y * E = E * Y) : (X * Y) * E = E * (X * Y) := by
  rw [Matrix.mul_assoc,q,← Matrix.mul_assoc,p,Matrix.mul_assoc]

def probe (H R : Matrix D D ℚ) : Matrix D D ℚ :=
  (4 : ℚ) • (H * H) - (2 : ℚ) • H - (33 : ℚ) • 1 + (7 : ℚ) • (R * H + H * R)

def probeCross (H R : Matrix D D ℚ) : Matrix D D ℚ :=
  (-4 : ℚ) • (H * (H * (H * (R * H)))) - (4 : ℚ) • (H * (H * (H * (H * R)))) +
    (50 : ℚ) • (H * (H * (R * H))) + (50 : ℚ) • (H * (H * (H * R))) +
    (9 : ℚ) • (H * (R * H)) + (9 : ℚ) • (H * (H * R)) -
    (396 : ℚ) • (R * H) - (396 : ℚ) • (H * R)

lemma probe_words (s : Hᵀ = H) (t : Rᵀ = R) (r : R * R = (2 : ℚ) • 1 + R) :
    probe H R * (((12 : ℚ) • 1 - H) * probe H R) =
      (-16 : ℚ) • (H * (H * (H * (H * H)))) + (208 : ℚ) • (H * (H * (H * H))) +
        (68 : ℚ) • (H * (H * H)) - (3252 : ℚ) • (H * H) + (495 : ℚ) • H + (13068 : ℚ) • 1 +
        (7 : ℚ) • (probeCross H R + (probeCross H R)ᵀ) +
        (588 : ℚ) • (R * (H * (R * H)) + R * (H * (H * R)) + ((2 : ℚ) • (H * H) + H * (R * H)) +
          H * (R * (H * R))) -
        (49 : ℚ) • (R * (H * (H * (R * H))) + R * (H * (H * (H * R))) +
          H * (R * (H * (R * H))) + H * (R * (H * (H * R)))) := by
  have rr (X : Matrix D D ℚ) : R * (R * X) = (2 : ℚ) • X + R * X := by
    rw [← Matrix.mul_assoc,r,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul]
  simp only [probe,probeCross,transpose_add,transpose_sub,transpose_smul,transpose_mul,s,t,
    Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,rr]
  module

omit [DecidableEq D] in
lemma row_multiplicity {B W Q : Matrix D D ℚ} {c g : ℚ} (s : Wᵀ = W)
    (p : ∀ x, 0 ≤ x ⬝ᵥ (W *ᵥ x)) (t : Qᵀ = Q) (q : Q * Q = Q) (b : B * Q = c • Q)
    (w : W * Q = g • Q) (a : D) : g * c^2 * Q a a ≤ (B * W * Bᵀ) a a := by
  have pw : Q * W = g • Q := by
    simpa only [transpose_mul,transpose_smul,t,s] using congrArg transpose w
  have pb : Q * Bᵀ = c • Q := by
    simpa only [transpose_mul,transpose_smul,t] using congrArg transpose b
  have x : (B - c • Q) * W * (B - c • Q)ᵀ = B * W * Bᵀ - (g * c^2) • Q := by
    rw [transpose_sub,transpose_smul,t]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,pw,pb,q,
      Matrix.mul_assoc B W Q,w,b,smul_smul]
    module
  have n : 0 ≤ ((B - c • Q) * W * (B - c • Q)ᵀ) a a := by
    have e : ((B - c • Q) * W * (B - c • Q)ᵀ) a a =
        (B - c • Q) a ⬝ᵥ (W *ᵥ (B - c • Q) a) := by
      rw [Matrix.mul_assoc,Matrix.mul_apply]
      refine sum_congr rfl fun b _ => ?_
      congr 1
    rw [e]
    exact p _
  rw [x,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at n
  linarith

lemma projection_columns {U : Type*} [AddCommGroup U] [Module ℚ U] {f : U →ₗ[ℚ] (D → ℚ)}
    (i : Function.Injective f) {Q : Matrix D D ℚ}
    (m : ∀ (B : Matrix D D ℚ) (c : ℚ), (∀ u, B *ᵥ f u = c • f u) → B * Q = c • Q) (b : D) :
    ∃ u, ∀ a, Q a b = f u a := by
  obtain ⟨g,e⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr i)
  have t := m (LinearMap.toMatrix' (f.comp g)) 1 fun u => by
    rw [LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,one_smul]
    exact congrArg f (congrArg (fun k => k u) e)
  refine ⟨g (fun a => Q a b),fun a => ?_⟩
  have s := congrFun (congrFun t a) b
  rw [one_smul] at s
  have r : (LinearMap.toMatrix' (f.comp g) *ᵥ fun a => Q a b) a = Q a b := s
  rw [LinearMap.toMatrix'_mulVec] at r
  exact r.symm

end Rows

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart}

local notation "P" => _root_.SimpleGraph.adjMatrix ℚ (parallel G)
local notation "E" => flipSum G
local notation "W" => ((12 : ℚ) • (1 : Matrix G.Dart G.Dart ℚ) - P)

lemma row_dots (X Y : Matrix G.Dart G.Dart ℚ) (p : Yᵀ * E = E * Yᵀ) (a : G.Dart) :
    (∑ b, (X * E) a b * (Y * E) a b) = 2 * rowFold E (X * Yᵀ) a := by
  have e : (∑ b, (X * E) a b * (Y * E) a b) = ((X * E) * (Y * E)ᵀ) a a := by
    simp only [Matrix.mul_apply (M := X * E),transpose_apply]
  rw [e,transpose_mul,flip_transpose,← Matrix.mul_assoc,Matrix.mul_assoc X,flip_twice,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,rowFold,Matrix.mul_assoc X,
    Matrix.mul_assoc X,p,smul_eq_mul]

lemma row_nonneg {X : Matrix G.Dart G.Dart ℚ} (p : ∀ a b, 0 ≤ X a b) (a : G.Dart) :
    0 ≤ rowFold E X a := by
  rw [rowFold,flip_right]
  exact add_nonneg (p _ _) (p _ _)

lemma row_one (a : G.Dart) : rowFold E 1 a = 1 := by
  rw [rowFold,Matrix.one_mul]
  simp [flipSum,a.symm_ne.symm]

lemma row_parallel (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : rowFold E P a = 0 := by
  rw [rowFold,← once_matrix]
  exact once_start h (.inl rfl)

lemma row_turned (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    rowFold E (P * turnSum h) a = 0 := by
  rw [rowFold,Matrix.mul_assoc,turn_flip,← Matrix.mul_assoc,turn_right,← once_matrix,
    ← once_matrix,once_start h (.inr rfl),← bend_twice,once_flip,
    once_start h (a := a) (b := bend h a) (.inl rfl),add_zero]

lemma left_commute (h : G.IsSRGWith 99 14 1 2) :
    (turnSum h * P) * E = E * (turnSum h * P) := commute_product (turn_flip h) parallel_flip

lemma right_commute (h : G.IsSRGWith 99 14 1 2) :
    (P * turnSum h) * E = E * (P * turnSum h) := commute_product parallel_flip (turn_flip h)

lemma turned_transpose (h : G.IsSRGWith 99 14 1 2) :
    (P * turnSum h)ᵀ = turnSum h * P := by
  rw [transpose_mul,parallel_transpose,turn_transpose]

lemma front_transpose (h : G.IsSRGWith 99 14 1 2) :
    (turnSum h * P)ᵀ = P * turnSum h := by
  rw [transpose_mul,parallel_transpose,turn_transpose]

lemma row_front (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    rowFold E (turnSum h * P) a = 0 := by
  rw [← turned_transpose,row_transpose flip_transpose
    (by rw [turned_transpose,left_commute]),row_turned]

lemma front_matrix (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    (turnSum h * P * E) a b = once (turn h a) b + once (turn h (turn h a)) b := by
  rw [Matrix.mul_assoc,turn_left,← once_matrix,← once_matrix]

lemma once_square (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    once a b * once a b = once a b := by
  by_cases v : once a b = 0
  · simp [v]
  simp [(star_once h v).1]

lemma once_exclusive (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    once a b * (once (turn h a) b + once (turn h (turn h a)) b) = 0 := by
  by_cases v : once a b = 0
  · rw [v,zero_mul]
  have z := turn_once h b a (by rwa [once_comm])
  rw [otherTurns,once_comm b,once_comm b] at z
  rw [z,mul_zero]

lemma row_square (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : rowFold E (P * P) a = 12 := by
  have t := row_dots P P (by rw [parallel_transpose,parallel_flip]) a
  simp only [← once_matrix,once_square h,once_card h,parallel_transpose] at t
  linarith

lemma row_middle (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    rowFold E (P * (turnSum h * P)) a = 0 := by
  have t := row_dots P (P * turnSum h) (turned_commute h) a
  rw [turned_transpose] at t
  have s : (∑ b, (P * E) a b * (P * turnSum h * E) a b) = 0 := by
    refine sum_eq_zero fun b _ => ?_
    rw [← once_matrix,← turns_matrix]
    by_cases v : once a b = 0
    · rw [v,zero_mul]
    rw [turn_once h a b v,mul_zero]
  linarith

lemma row_square_turned (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    rowFold E (P * (P * turnSum h)) a = 0 := by
  have t := row_dots P (turnSum h * P) (by rw [front_transpose,right_commute]) a
  rw [front_transpose] at t
  have s : (∑ b, (P * E) a b * (turnSum h * P * E) a b) = 0 := by
    refine sum_eq_zero fun b _ => ?_
    rw [← once_matrix,front_matrix,once_exclusive h]
  linarith

lemma row_outer (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    rowFold E (turnSum h * (P * (P * turnSum h))) a = 24 := by
  have t := row_dots (turnSum h * P) (turnSum h * P) (by rw [front_transpose,right_commute]) a
  rw [front_transpose,Matrix.mul_assoc (turnSum h) P (P * turnSum h)] at t
  have s (b : G.Dart) : (turnSum h * P * E) a b * (turnSum h * P * E) a b =
      once (turn h a) b + once (turn h (turn h a)) b := by
    have u := once_exclusive h (turn h a) b
    rw [turn_thrice,mul_add] at u
    have v := mul_nonneg (once_nonneg (turn h a) b) (once_nonneg (turn h (turn h a)) b)
    have w := mul_nonneg (once_nonneg (turn h a) b) (once_nonneg a b)
    have x : once (turn h a) b * once (turn h (turn h a)) b = 0 := by linarith
    rw [front_matrix]
    linear_combination once_square h (turn h a) b + once_square h (turn h (turn h a)) b + 2 * x
  simp only [s,sum_add_distrib,once_card h] at t
  linarith

lemma row_contact (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (∑ b, once a b * tipContact h a b) = rowFold E (P * (turnSum h * (P * turnSum h))) a := by
  have c : ((1 + turnSum h) * (P * turnSum h))ᵀ = turnSum h * P + turnSum h * (P * turnSum h) := by
    rw [transpose_mul,turned_transpose,transpose_add,transpose_one,turn_transpose,Matrix.mul_add,
      Matrix.mul_one,Matrix.mul_assoc]
  have t := row_dots P ((1 + turnSum h) * (P * turnSum h)) (by
    rw [c,Matrix.add_mul,Matrix.mul_add,left_commute h,
      commute_product (turn_flip h) (right_commute h)]) a
  rw [c,Matrix.mul_add,row_add,row_middle h,zero_add] at t
  have s (b : G.Dart) : (P * E) a b * ((1 + turnSum h) * (P * turnSum h) * E) a b =
      2 * (once a b * tipContact h a b) := by
    rw [← once_matrix,← starts_matrix]
    by_cases v : once a b = 0
    · rw [v,zero_mul,zero_mul,mul_zero]
    rw [starts_on_sides h v]
    ring
  simp only [s,← mul_sum] at t
  linarith

lemma row_steps (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (∑ b, twice a b * twice a b) = 2 * rowFold E (P * (P * (P * P))) a - 288 := by
  have t := row_dots (twoSteps G) (twoSteps G) (by rw [steps_transpose,steps_flip]) a
  simp only [← twice_matrix] at t
  have s : twoSteps G * twoSteps G = P * (P * (P * P)) - (24 : ℚ) • (P * P) + (144 : ℚ) • 1 := by
    simp only [twoSteps,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
    module
  rw [t,steps_transpose,s,row_add,row_sub,row_smul,row_smul,row_square h,row_one]
  ring

lemma row_returns (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (∑ b, twice a b * once a b) = 2 * rowFold E (P * (P * P)) a := by
  have t := row_dots (twoSteps G) P (by rw [parallel_transpose,parallel_flip]) a
  simp only [← twice_matrix,← once_matrix] at t
  rw [t,parallel_transpose,twoSteps,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,row_sub,row_smul,
    row_parallel h,Matrix.mul_assoc]
  ring

lemma row_starts (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (∑ b, twice a b * allStarts h a b) =
      2 * rowFold E (P * (P * P)) a + 2 * rowFold E (P * (P * (P * turnSum h))) a := by
  have t := row_dots (twoSteps G) (turnSum h * P) (by rw [front_transpose,right_commute]) a
  simp only [← twice_matrix,front_matrix] at t
  rw [front_transpose,twoSteps,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,row_sub,row_smul,
    row_turned h,Matrix.mul_assoc] at t
  simp only [allStarts,add_assoc]
  simp only [mul_add (twice a _) (once a _),sum_add_distrib]
  rw [row_returns h,t]
  ring

lemma row_fourth (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    rowFold E (P * (P * (P * P))) a ≤ 576 + 3 * rowFold E (P * (P * P)) a +
      rowFold E (P * (P * (P * turnSum h))) a +
      rowFold E (P * (turnSum h * (P * turnSum h))) a := by
  have t := third_energy_row h a
  rw [third_row h,row_contact h,row_steps h,row_returns h,row_starts h] at t
  linarith

lemma row_fifth (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    35 * rowFold E (P * (P * P)) a ≤ rowFold E (P * (P * (P * (P * P)))) a := by
  have n : 0 ≤ rowFold E ((twoSteps G * P - (11 : ℚ) • P) * twoSteps G) a := by
    refine row_nonneg (product_nonneg ?_ fun a b => (steps_entries h a b).1) a
    intro a b
    rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    exact sub_nonneg.mpr (three_steps h a b)
  have s : (twoSteps G * P - (11 : ℚ) • P) * twoSteps G =
      P * (P * (P * (P * P))) - (35 : ℚ) • (P * (P * P)) + (276 : ℚ) • P := by
    simp only [twoSteps,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_assoc]
    module
  rw [s,row_add,row_sub,row_smul,row_smul,row_parallel h] at n
  linarith

noncomputable def rowCost (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : ℚ :=
  132 * rowFold E (P * (P * P)) a + 1384 * rowFold E (P * (turnSum h * (P * turnSum h))) a +
    908 * rowFold E (P * (P * (P * turnSum h))) a + 700 * rowFold E (P * (P * (turnSum h * P))) a

lemma cost_nonneg (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : 0 ≤ rowCost h a := by
  have p := parallel_nonneg (G := G)
  have r := turn_nonneg h
  have i := row_nonneg (product_nonneg p (product_nonneg p p)) a
  have j := row_nonneg (product_nonneg p (product_nonneg r (product_nonneg p r))) a
  have k := row_nonneg (product_nonneg p (product_nonneg p (product_nonneg p r))) a
  have l := row_nonneg (product_nonneg p (product_nonneg p (product_nonneg r p))) a
  unfold rowCost
  linarith

lemma cost_total (h : G.IsSRGWith 99 14 1 2) :
    (∑ a, rowCost h a) = 1450 * returnMass G + 804 * bendMass h := by
  have t : foldTrace E (P * (P * (turnSum h * P))) = bendMass h / 2 := by
    rw [← fold_cube_turned h,← Matrix.mul_assoc P (turnSum h),← Matrix.mul_assoc P (P * turnSum h),
      fold_cycle parallel_flip]
  simp only [rowCost,sum_add_distrib,← mul_sum,fold_rows,fold_cube h,fold_cube_turned h,
    fold_turned_square h,t]
  ring

lemma cross_commute (h : G.IsSRGWith 99 14 1 2) :
    (probeCross P (turnSum h))ᵀ * E = E * (probeCross P (turnSum h))ᵀ := by
  have p := parallel_flip (G := G)
  have r := turn_flip h
  have c {X Y : Matrix G.Dart G.Dart ℚ} (i : X * E = E * X) (j : Y * E = E * Y) :
      (X * Y) * E = E * (X * Y) := commute_product i j
  have q : probeCross P (turnSum h) * E = E * probeCross P (turnSum h) := by
    simp only [probeCross,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
      Matrix.smul_mul,Matrix.mul_smul,c p (c p (c p (c r p))),c p (c p (c p (c p r))),
      c p (c p (c r p)),c p (c p (c p r)),c p (c r p),c p (c p r),c r p,c p r]
  have t := congrArg transpose q
  rw [transpose_mul,transpose_mul,flip_transpose] at t
  exact t.symm

lemma cross_row (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    rowFold E (probeCross P (turnSum h)) a ≤ 50 * rowFold E (P * (P * (turnSum h * P))) a +
      50 * rowFold E (P * (P * (P * turnSum h))) a := by
  have p := parallel_nonneg (G := G)
  have r := turn_nonneg h
  have i := row_nonneg (product_nonneg p (product_nonneg p (product_nonneg p
    (product_nonneg r p)))) a
  have j := row_nonneg (product_nonneg p (product_nonneg p (product_nonneg p
    (product_nonneg p r)))) a
  simp only [probeCross,row_add,row_sub,row_smul,row_middle h,row_square_turned h,row_front h,
    row_turned h]
  linarith

theorem probe_row (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    rowFold E (probe P (turnSum h) * (W * probe P (turnSum h))) a ≤ 122076 + rowCost h a := by
  have p := parallel_nonneg (G := G)
  have r := turn_nonneg h
  have i := row_nonneg (product_nonneg r (product_nonneg p (product_nonneg p
    (product_nonneg r p)))) a
  have j := row_nonneg (product_nonneg r (product_nonneg p (product_nonneg p
    (product_nonneg p r)))) a
  have k := row_nonneg (product_nonneg p (product_nonneg r (product_nonneg p
    (product_nonneg r p)))) a
  have l := row_nonneg (product_nonneg p (product_nonneg r (product_nonneg p
    (product_nonneg p r)))) a
  have m : rowFold E (turnSum h * (P * (turnSum h * P))) a =
      rowFold E (P * (turnSum h * (P * turnSum h))) a := by
    have e : (P * (turnSum h * (P * turnSum h)))ᵀ = turnSum h * (P * (turnSum h * P)) := by
      simp only [transpose_mul,parallel_transpose,turn_transpose,Matrix.mul_assoc]
    rw [← e]
    refine row_transpose flip_transpose ?_
    rw [e]
    exact commute_product (turn_flip h) (commute_product parallel_flip (left_commute h))
  rw [probe_words parallel_transpose (turn_transpose h) (turn_square h)]
  simp only [row_add,row_sub,row_smul,row_transpose flip_transpose (cross_commute h),row_one,
    row_parallel h,row_square h,row_outer h,row_middle h,m]
  unfold rowCost
  linarith [cross_row h a,row_fourth h a,row_fifth h a]

lemma probe_transpose (h : G.IsSRGWith 99 14 1 2) :
    (probe P (turnSum h))ᵀ = probe P (turnSum h) := by
  simp only [probe,transpose_add,transpose_sub,transpose_smul,transpose_mul,transpose_one,
    parallel_transpose,turn_transpose]
  rw [add_comm (P * turnSum h)]

lemma probe_diagonal (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (probe P (turnSum h) * E * W * (probe P (turnSum h) * E)ᵀ) a a =
      2 * rowFold E (probe P (turnSum h) * (W * probe P (turnSum h))) a := by
  have g : W * E = E * W := by
    rw [Matrix.sub_mul,Matrix.mul_sub,parallel_flip,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one]
  have q : probe P (turnSum h) * E = E * probe P (turnSum h) := by
    simp only [probe,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,commute_product parallel_flip parallel_flip,
      parallel_flip,left_commute h,right_commute h]
  rw [transpose_mul,flip_transpose,probe_transpose,Matrix.mul_assoc (probe P (turnSum h)),← g,
    Matrix.mul_assoc (probe P (turnSum h)),Matrix.mul_assoc W,← Matrix.mul_assoc E,flip_twice,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,rowFold,← q]
  simp only [Matrix.mul_assoc]

lemma probe_action (h : G.IsSRGWith 99 14 1 2) {X : Matrix V V ℚ} (p : X ∈ edgeKernel G) :
    (probe P (turnSum h) * E) *ᵥ onDarts G X = (1254 : ℚ) • onDarts G X := by
  let w := onDarts G X
  have e : E *ᵥ w = (2 : ℚ) • w := by
    funext a
    have s : w a.symm = w a := Matrix.IsSymm.apply p.1.1 a.fst a.snd
    simp only [mulVec,dotProduct,flipSum,of_apply,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
      sum_ite_eq',mem_univ,ite_true,Pi.smul_apply,smul_eq_mul,s]
    ring
  have q : P *ᵥ w = (-11 : ℚ) • w := edge_action h p
  have r : turnSum h *ᵥ w = (-1 : ℚ) • w := by
    funext a
    have s : w a + w (turn h a) + w (turn h (turn h a)) = 0 := edge_turn h p a
    simp only [mulVec,dotProduct,turnSum,of_apply,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
      sum_ite_eq',mem_univ,ite_true,Pi.smul_apply,smul_eq_mul]
    linarith
  change (probe P (turnSum h) * E) *ᵥ w = (1254 : ℚ) • w
  rw [← mulVec_mulVec,e,mulVec_smul,probe]
  simp only [add_mulVec,sub_mulVec,smul_mulVec,← mulVec_mulVec,q,r,mulVec_smul,one_mulVec]
  module

lemma projection_energy (h : G.IsSRGWith 99 14 1 2) {Q : Matrix G.Dart G.Dart ℚ}
    (t : Qᵀ = Q) (q : Q * Q = Q)
    (c : ∀ b, ∃ u : edgeKernel G, ∀ a, Q a b = u.val a.fst a.snd) :
    (∑ a, relationLoad h a * Q a a) ≤ 2 * Q.trace := by
  have d (a : G.Dart) : Q a a = ∑ b, Q a b^2 := by
    have s := congrFun (congrFun q a) a
    rw [Matrix.mul_apply] at s
    rw [← s]
    exact sum_congr rfl fun b _ => by
      rw [show Q b a = Q a b from congrFun (congrFun t a) b,sq]
  have e (b : G.Dart) : (∑ a, relationLoad h a * Q a b^2) ≤ 2 * ∑ a, Q a b^2 := by
    obtain ⟨u,v⟩ := c b
    simp only [v]
    exact relation_energy h u.property
  have s := sum_le_sum (s := univ) fun b _ => e b
  rw [sum_comm,← mul_sum,sum_comm (f := fun b a => Q a b^2)] at s
  simp only [← mul_sum,← d] at s
  exact s

theorem edge_weighted (h : G.IsSRGWith 99 14 1 2) :
    23 * 1254^2 * (Module.finrank ℚ (edgeKernel G) : ℚ) ≤
      2 * (122076 * (1386 * (132/125))) := by
  let f := (onDarts G).domRestrict (edgeKernel G)
  obtain ⟨Q,t,q,k,m⟩ := image_projection f (edge_injection h)
  have b := m (probe P (turnSum h) * E) 1254 fun u => probe_action h u.property
  have w := m W 23 fun u => by
    change W *ᵥ onDarts G u.val = _
    rw [sub_mulVec,smul_mulVec,one_mulVec,edge_action h u.property]
    change _ = (23 : ℚ) • onDarts G u.val
    module
  have e := projection_energy h t q (projection_columns (edge_injection h) m)
  let o (a : G.Dart) : ℚ := 1 + 7/250 * (2 - relationLoad h a)
  have r (a : G.Dart) : o a * (23 * 1254^2 * Q a a) ≤
      2 * (122076 * o a + 132/125 * rowCost h a) := by
    have i := row_multiplicity gap_transpose (gap_nonneg h) t q b w a
    rw [probe_diagonal h] at i
    have j := probe_row h a
    have n : 0 ≤ o a := by
      unfold o
      linarith [relation_bound h a]
    have u : o a ≤ 132/125 := by
      unfold o
      linarith [relation_nonneg h a]
    have x := mul_le_mul_of_nonneg_left (i.trans (mul_le_mul_of_nonneg_left j (by norm_num))) n
    have y := mul_le_mul_of_nonneg_right u (cost_nonneg h a)
    linarith
  have s := sum_le_sum (s := univ) fun a _ => r a
  have x : (∑ a, o a * (23 * 1254^2 * Q a a)) =
      23 * 1254^2 * (132/125 * Q.trace - 7/250 * ∑ a, relationLoad h a * Q a a) := by
    simp only [Matrix.trace,diag_apply,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by unfold o; ring
  have y : (∑ a, o a) = 1386 * (132/125) - 7/250 * ∑ a, relationLoad h a := by
    simp only [o,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,dart_count h,
      nsmul_eq_mul]
    push_cast
    ring
  rw [x] at s
  simp only [← mul_sum,sum_add_distrib] at s
  rw [y,cost_total h,k] at s
  rw [k] at e
  have z := relation_total h
  have i := return_nonneg G h
  have j : 0 ≤ bendMass h := by
    rw [bend_walks h]
    positivity
  linarith

theorem edge_nine (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (edgeKernel G) ≤ 9 := by
  by_contra! p
  have q : (10 : ℚ) ≤ Module.finrank ℚ (edgeKernel G) := by exact_mod_cast p
  linarith only [q,edge_weighted h]

theorem square_lower_nine (h : G.IsSRGWith 99 14 1 2) :
    289 ≤ Module.finrank ℚ (squareSpace G) := by
  have t := balanced_periods h
  have u := (distant_upper h).1
  have b := boundary_kernel h
  have k := edge_nine h
  have q := dimension_sum h
  unfold silent at t u
  omega

end Conway99.Correspondence
