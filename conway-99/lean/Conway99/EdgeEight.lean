module

public import Conway99.BentSteps
public import Conway99.GridResidue

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

section Words

variable {D : Type*} [Fintype D] [DecidableEq D] {E H R N : Matrix D D ℚ} {b g d p : ℚ}

def stepTest (b g d : ℚ) (H R : Matrix D D ℚ) : Matrix D D ℚ :=
  (40 : ℚ) • (H * H) + b • H + g • 1 + d • (R * H + H * R)

def stepCross (b g : ℚ) (H R : Matrix D D ℚ) : Matrix D D ℚ :=
  (-40 : ℚ) • (H * (H * (H * (R * H)))) + (-40 : ℚ) • (H * (H * (H * (H * R)))) +
    (480 - b) • (H * (H * (R * H))) + (480 - b) • (H * (H * (H * R))) +
      (12 * b - g) • (H * (R * H)) + (12 * b - g) • (H * (H * R)) + (12 * g) • (R * H) +
        (12 * g) • (H * R)

lemma step_words (s : Hᵀ = H) (t : Rᵀ = R) (r : R * R = (2 : ℚ) • 1 + R) :
    stepTest b g d H R * (((12 : ℚ) • 1 - H) * stepTest b g d H R) =
      (-1600 : ℚ) • (H * (H * (H * (H * H)))) + (19200 - 80 * b) • (H * (H * (H * H))) +
        (960 * b - b^2 - 80 * g) • (H * (H * H)) + (960 * g - 2 * b * g + 12 * b^2) • (H * H) +
          (24 * b * g - g^2) • H + (12 * g^2) • 1 + d • (stepCross b g H R + (stepCross b g H R)ᵀ) +
        (12 * d^2) • (R * (H * (R * H)) + R * (H * (H * R)) + ((2 : ℚ) • (H * H) + H * (R * H)) +
          H * (R * (H * R))) -
        (d^2) • (R * (H * (H * (R * H))) + R * (H * (H * (H * R))) +
          H * (R * (H * (R * H))) + H * (R * (H * (H * R)))) := by
  have rr (X : Matrix D D ℚ) : R * (R * X) = (2 : ℚ) • X + R * X := by
    rw [← Matrix.mul_assoc,r,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul]
  simp only [stepTest,stepCross,transpose_add,transpose_smul,transpose_mul,s,t,Matrix.add_mul,
    Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,Matrix.mul_assoc,rr]
  module

lemma step_transpose (s : Hᵀ = H) (t : Rᵀ = R) : (stepTest b g d H R)ᵀ = stepTest b g d H R := by
  simp only [stepTest,transpose_add,transpose_smul,transpose_mul,transpose_one,s,t]
  rw [add_comm (H * R)]

lemma step_flip (p : H * E = E * H) (q : R * E = E * R) :
    stepTest b g d H R * E = E * stepTest b g d H R := by
  simp only [stepTest,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,commute_product p p,p,commute_product q p,commute_product p q]

omit [DecidableEq D] in
lemma projected_square {B Y Q : Matrix D D ℚ} {l : ℚ} (t : Qᵀ = Q) (q : Q * Q = Q)
    (u : Y * Q = (23 : ℚ) • Q) (v : Q * Y = (23 : ℚ) • Q) (s : Bᵀ = B) :
    (B - (2 * l) • Q) * Y * (B - (2 * l) • Q)ᵀ = B * Y * Bᵀ - (46 * l) • (B * Q) -
      (46 * l) • (Q * B) + (92 * l^2) • Q := by
  rw [transpose_sub,transpose_smul,t,s]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,v,q,Matrix.mul_assoc B Y Q,
    u,smul_smul]
  module

omit [DecidableEq D] in
lemma folded_matrix {B Y : Matrix D D ℚ} (s : B * E = E * B) (w : Y * E = E * Y)
    (e : E * E = (2 : ℚ) • E) : B * E * Y * (B * E) = (2 : ℚ) • (B * (Y * B) * E) := by
  calc B * E * Y * (B * E) = B * (E * Y) * (E * B) := by rw [s,Matrix.mul_assoc E B Y,
        ← Matrix.mul_assoc B E Y,s,Matrix.mul_assoc E B Y]
    _ = B * (Y * E) * (E * B) := by rw [w]
    _ = B * Y * (E * E) * B := by simp only [Matrix.mul_assoc]
    _ = (2 : ℚ) • (B * Y * (E * B)) := by
      rw [e,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc (B * Y)]
    _ = _ := by rw [← s]; simp only [Matrix.mul_assoc]

omit [DecidableEq D] in
lemma folded_square {B Y : Matrix D D ℚ} (s : B * E = E * B) (w : Y * E = E * Y)
    (e : E * E = (2 : ℚ) • E) :
    (B * E * Y * (B * E)).trace = 2 * foldTrace E (B * (Y * B)) := by
  rw [folded_matrix s w e,trace_smul,smul_eq_mul]
  rfl

end Words

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X : Matrix V V ℚ}

local notation "P" => _root_.SimpleGraph.adjMatrix ℚ (parallel G)
local notation "E" => flipSum G
local notation "N" => bentSteps G
local notation "W" => ((12 : ℚ) • (1 : Matrix G.Dart G.Dart ℚ) - P)

omit [DecidableEq V] in
lemma dart_even (p : X ∈ edgeKernel G) (a : G.Dart) : onDarts G X a.symm = onDarts G X a :=
  Matrix.IsSymm.apply p.1.1 a.fst a.snd

lemma flip_action (p : X ∈ edgeKernel G) : E *ᵥ onDarts G X = (2 : ℚ) • onDarts G X := by
  funext a
  simp only [mulVec,dotProduct,flipSum,of_apply,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true,Pi.smul_apply,smul_eq_mul,dart_even p]
  ring

lemma turn_action (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) :
    turnSum h *ᵥ onDarts G X = (-1 : ℚ) • onDarts G X := by
  funext a
  have s : onDarts G X a + onDarts G X (turn h a) + onDarts G X (turn h (turn h a)) = 0 :=
    edge_turn h p a
  simp only [mulVec,dotProduct,turnSum,of_apply,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true,Pi.smul_apply,smul_eq_mul]
  linarith

lemma step_action (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (b g d : ℚ) :
    stepTest b g d P (turnSum h) *ᵥ onDarts G X = (4840 - 11 * b + g + 22 * d) • onDarts G X := by
  have q : P *ᵥ onDarts G X = (-11 : ℚ) • onDarts G X := edge_action h p
  simp only [stepTest,add_mulVec,smul_mulVec,← mulVec_mulVec,q,turn_action h p,mulVec_smul,one_mulVec]
  module

lemma bent_trace (h : G.IsSRGWith 99 14 1 2) {Q : Matrix G.Dart G.Dart ℚ} (t : Qᵀ = Q)
    (q : Q * Q = Q) (c : ∀ b, ∃ u : edgeKernel G, ∀ a, Q a b = u.val a.fst a.snd) :
    49/3 * Q.trace ≤ (N * Q).trace := by
  have e : (N * Q).trace = ∑ c, ∑ a, ∑ b, Q a c * N a b * Q b c := by
    have r : N * Q = N * (Q * Qᵀ) := by rw [t,q]
    rw [r,Matrix.trace]
    simp only [diag_apply,Matrix.mul_apply,transpose_apply,mul_sum]
    rw [show (∑ a, ∑ b, ∑ c, N a b * (Q b c * Q a c)) = ∑ a, ∑ c, ∑ b, N a b * (Q b c * Q a c) from
      sum_congr rfl fun a _ => sum_comm,sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have f : Q.trace = ∑ c, ∑ a, Q a c^2 := by
    have r : Q = Qᵀ * Q := by rw [t,q]
    rw [Matrix.trace]
    refine sum_congr rfl fun c _ => ?_
    rw [diag_apply]
    conv_lhs => rw [r]
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun a _ => by rw [transpose_apply]; ring
  rw [e,f,mul_sum]
  refine sum_le_sum fun d _ => ?_
  obtain ⟨u,v⟩ := c d
  have w := bent_form h (onDarts G u.val) (edge_action h u.property) (dart_even u.property)
  simp only [v]
  exact w

lemma bent_multiplicity (h : G.IsSRGWith 99 14 1 2) (b g d p : ℚ) (n : 0 ≤ p)
    (m : 0 ≤ 4840 - 11 * b + g + 22 * d + 49/3 * p) :
    46 * (4840 - 11 * b + g + 22 * d + 49/3 * p)^2 * (Module.finrank ℚ (edgeKernel G) : ℚ) ≤
      foldTrace E ((stepTest b g d P (turnSum h) + p • N) *
        (W * (stepTest b g d P (turnSum h) + p • N))) := by
  let T := stepTest b g d P (turnSum h)
  let M := T + p • N
  let c := 4840 - 11 * b + g + 22 * d
  let l := c + 49/3 * p
  let f := (onDarts G).domRestrict (edgeKernel G)
  obtain ⟨Q,t,q,k,act⟩ := image_projection f (edge_injection h)
  have tt : Tᵀ = T := step_transpose parallel_transpose (turn_transpose h)
  have mt : Mᵀ = M := by
    change (T + p • N)ᵀ = _
    rw [transpose_add,transpose_smul,tt,bent_transpose]
  have me : M * E = E * M := by
    change (T + p • N) * E = E * (T + p • N)
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,bent_flip,
      step_flip parallel_flip (turn_flip h)]
  have we : W * E = E * W := by
    rw [Matrix.sub_mul,Matrix.mul_sub,parallel_flip,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one]
  have wq : W * Q = (23 : ℚ) • Q := act W 23 fun u => by
    change W *ᵥ onDarts G u.val = _
    rw [sub_mulVec,smul_mulVec,one_mulVec,edge_action h u.property]
    change _ = (23 : ℚ) • onDarts G u.val
    module
  have qw : Q * W = (23 : ℚ) • Q := by
    simpa only [transpose_mul,transpose_smul,t,gap_transpose] using congrArg transpose wq
  have eq : E * Q = (2 : ℚ) • Q := act E 2 fun u => flip_action u.property
  have tq : T * Q = c • Q := act T c fun u => step_action h u.property b g d
  have col := projection_columns (edge_injection h) act
  have nq := bent_trace h t q col
  let B := M * E
  have bt : Bᵀ = B := by
    change (M * E)ᵀ = _
    rw [transpose_mul,flip_transpose,mt]
    exact me.symm
  have bq : (B * Q).trace = 2 * (c * Q.trace + p * (N * Q).trace) := by
    change (M * E * Q).trace = _
    rw [Matrix.mul_assoc,eq,Matrix.mul_smul]
    change ((2 : ℚ) • ((T + p • N) * Q)).trace = _
    rw [Matrix.add_mul,tq,Matrix.smul_mul,trace_smul,trace_add,trace_smul,trace_smul]
    simp only [smul_eq_mul]
  have pos := weighted_nonneg (B - (2 * l) • Q) W (gap_nonneg h)
  have x := projected_square (l := l) t q wq qw bt
  have y : (B * W * Bᵀ).trace = 2 * foldTrace E (M * (W * M)) := by
    rw [bt]
    exact folded_square me we flip_twice
  rw [x,trace_add,trace_sub,trace_sub,trace_smul,trace_smul,trace_smul,trace_mul_comm Q B,y,bq,k] at pos
  simp only [smul_eq_mul] at pos
  rw [k] at nq
  have low : l * (Module.finrank ℚ (edgeKernel G) : ℚ) ≤
      c * (Module.finrank ℚ (edgeKernel G) : ℚ) + p * (N * Q).trace := by
    have := mul_le_mul_of_nonneg_left nq n
    change (c + 49/3 * p) * _ ≤ _
    linarith
  have hi := mul_le_mul_of_nonneg_left low (show 0 ≤ 184 * l by
    have : 0 ≤ l := m
    linarith)
  change 46 * l^2 * _ ≤ foldTrace E (M * (W * M))
  nlinarith

lemma fold_words (h : G.IsSRGWith 99 14 1 2) :
    foldTrace E (P * (turnSum h * P)) = 0 ∧ foldTrace E (turnSum h * P) = 0 ∧
    foldTrace E (P * (P * (turnSum h * P))) = bendMass h / 2 ∧
    foldTrace E (turnSum h * (P * (turnSum h * P))) = returnMass G ∧
    foldTrace E (turnSum h * (P * (P * turnSum h))) = 33264 ∧
    foldTrace E (turnSum h * (P * (P * (P * turnSum h)))) = returnMass G + bendMass h / 2 := by
  have cp (Y : Matrix G.Dart G.Dart ℚ) : foldTrace E (P * Y) = foldTrace E (Y * P) :=
    (fold_cycle parallel_flip).symm
  have cr (Y : Matrix G.Dart G.Dart ℚ) : foldTrace E (turnSum h * Y) = foldTrace E (Y * turnSum h) :=
    (fold_cycle (turn_flip h)).symm
  have r := turn_square h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [cp,Matrix.mul_assoc,cr,Matrix.mul_assoc,fold_square_turned h]
  · rw [cr,fold_turned h]
  · rw [cp]
    simp only [Matrix.mul_assoc]
    rw [cp]
    simp only [Matrix.mul_assoc]
    rw [cr]
    simp only [Matrix.mul_assoc]
    exact fold_cube_turned h
  · rw [cr]
    simp only [Matrix.mul_assoc]
    exact fold_turned_square h
  · rw [cr]
    simp only [Matrix.mul_assoc,r,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one]
    rw [fold_add,fold_smul,fold_square h,fold_square_turned h]
    norm_num
  · rw [cr]
    simp only [Matrix.mul_assoc,r,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one]
    rw [fold_add,fold_smul,fold_cube h,fold_cube_turned h]
    ring

def stepBound (b g d R B U : ℚ) : ℚ :=
  (19200 - 80 * b) * U + ((960 * b - b^2 - 80 * g)/2 - 28000 + 23 * d^2) * R +
    (2 * d * (480 - b) - d^2/2) * B +
    16632 * (960 * g - 2 * b * g + 12 * b^2) + 16632 * g^2 + 798336 * d^2

def crossBound (b g d R B : ℚ) : ℚ :=
  33264 * (480 - b) + (12 * b - g - 920) * R + 12 * d * B

def bentBound (b g d p R B U : ℚ) : ℚ :=
  stepBound b g d R B U + 2 * p * crossBound b g d R B + p^2 * (399168 + 12 * R)

lemma weighted_step_fold (h : G.IsSRGWith 99 14 1 2) (b g d : ℚ) (hd : 0 ≤ d) :
    foldTrace E (stepTest b g d P (turnSum h) * (W * stepTest b g d P (turnSum h))) ≤
      stepBound b g d (returnMass G) (bendMass h) (foldTrace E (P * (P * (P * P)))) := by
  have p := parallel_nonneg (G := G)
  have r := turn_nonneg h
  obtain ⟨w1,w2,w3,w4,w5,w6⟩ := fold_words h
  have x1 := fold_nonneg (product_nonneg p (product_nonneg p (product_nonneg p (product_nonneg r p))))
  have x2 := fold_nonneg (product_nonneg p (product_nonneg p (product_nonneg p (product_nonneg p r))))
  have x3 := fold_nonneg (product_nonneg r (product_nonneg p (product_nonneg p (product_nonneg r p))))
  have x4 := fold_nonneg (product_nonneg p (product_nonneg r (product_nonneg p (product_nonneg r p))))
  have x5 := fold_nonneg (product_nonneg p (product_nonneg r (product_nonneg p (product_nonneg p r))))
  rw [step_words parallel_transpose (turn_transpose h) (turn_square h)]
  simp only [fold_add,fold_sub,fold_smul,fold_transpose]
  simp only [stepCross,fold_add,fold_smul]
  rw [w1,w2,w3,w4,w5,w6,fold_square h,fold_cube h,fold_cube_turned h,fold_square_turned h,
    fold_turned h,fold_turned_square h,fold_parallel h,fold_one h]
  unfold stepBound
  linear_combination 1600 * fold_fifth h + 80 * d * x1 + 80 * d * x2 +
    d^2 * x3 + d^2 * x4 + d^2 * x5

lemma weighted_mixed_fold (h : G.IsSRGWith 99 14 1 2) (b g d : ℚ) (hd : 0 ≤ d) :
    foldTrace E (N * (W * stepTest b g d P (turnSum h))) ≤
      crossBound b g d (returnMass G) (bendMass h) := by
  have p := parallel_nonneg (G := G)
  have r := turn_nonneg h
  have n := bent_nonneg h
  have e : N * (W * stepTest b g d P (turnSum h)) =
      (-40 : ℚ) • (N * (P * (P * P))) + (480 - b) • (N * (P * P)) + (12 * b - g) • (N * P) +
        (12 * g) • N + (12 * d) • (N * (turnSum h * P) + N * (P * turnSum h)) -
          d • (N * (P * (turnSum h * P)) + N * (P * (P * turnSum h))) := by
    simp only [stepTest,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one]
    module
  have t : foldTrace E (N * (P * turnSum h)) = foldTrace E (N * (turnSum h * P)) := by
    rw [← fold_transpose,transpose_mul,turned_transpose,bent_transpose,fold_cycle bent_flip]
  have i := fold_nonneg (product_nonneg n (product_nonneg p (product_nonneg r p)))
  have j := fold_nonneg (product_nonneg n (product_nonneg p (product_nonneg p r)))
  rw [e]
  simp only [fold_add,fold_sub,fold_smul]
  rw [t,fold_bent_square h,fold_bent_parallel h,fold_bent h]
  unfold crossBound
  linear_combination 40 * fold_bent_cube h + 24 * d * fold_bent_turn h + d * i + d * j

lemma step_fold (h : G.IsSRGWith 99 14 1 2) :
    foldTrace E (stepTest (-51) (-327) 35 P (turnSum h) * (W * stepTest (-51) (-327) 35 P (turnSum h))) ≤
      13632701544 + 83589/2 * returnMass G + 111915/2 * bendMass h := by
  have t := weighted_step_fold h (-51) (-327) 35 (by norm_num)
  unfold stepBound at t
  linarith only [t,coincidence_fold h]

lemma mixed_fold (h : G.IsSRGWith 99 14 1 2) :
    foldTrace E (N * (W * stepTest (-51) (-327) 35 P (turnSum h))) ≤
      17663184 - 1205 * returnMass G + 420 * bendMass h := by
  have t := weighted_mixed_fold h (-51) (-327) 35 (by norm_num)
  unfold crossBound at t
  linarith only [t]

lemma bent_fold (h : G.IsSRGWith 99 14 1 2) :
    foldTrace E (N * (W * N)) ≤ 399168 + 12 * returnMass G := by
  have e : N * (W * N) = (12 : ℚ) • (N * N) - N * (P * N) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul]
  have i := fold_nonneg (product_nonneg (bent_nonneg h) (product_nonneg parallel_nonneg (bent_nonneg h)))
  rw [e,fold_sub,fold_smul]
  linarith [fold_bent_twice h]

theorem weighted_bent_test (h : G.IsSRGWith 99 14 1 2) (b g d p : ℚ) (hd : 0 ≤ d) (hp : 0 ≤ p)
    (hl : 0 ≤ 4840 - 11 * b + g + 22 * d + 49/3 * p) :
    46 * (4840 - 11 * b + g + 22 * d + 49/3 * p)^2 * (Module.finrank ℚ (edgeKernel G) : ℚ) ≤
      bentBound b g d p (returnMass G) (bendMass h) (foldTrace E (P * (P * (P * P)))) := by
  let T := stepTest b g d P (turnSum h)
  have t := bent_multiplicity h b g d p hp hl
  have tt : Tᵀ = T := step_transpose parallel_transpose (turn_transpose h)
  have e : (T + p • N) * (W * (T + p • N)) = T * (W * T) +
      p • (N * (W * T)) + p • (T * (W * N)) + p^2 • (N * (W * N)) := by
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]
    module
  have s : foldTrace E (T * (W * N)) = foldTrace E (N * (W * T)) := by
    rw [← fold_transpose,transpose_mul,transpose_mul,gap_transpose,bent_transpose,tt,Matrix.mul_assoc]
  change _ ≤ foldTrace E ((T + p • N) * (W * (T + p • N))) at t
  rw [e,fold_add,fold_add,fold_add,fold_smul,fold_smul,fold_smul,s] at t
  have u := weighted_step_fold h b g d hd
  have v := weighted_mixed_fold h b g d hd
  change foldTrace E (T * (W * T)) ≤ _ at u
  change foldTrace E (N * (W * T)) ≤ _ at v
  unfold bentBound
  linear_combination t + u + 2 * p * v + p^2 * bent_fold h

theorem first_test (h : G.IsSRGWith 99 14 1 2) :
    46 * (20080/3)^2 * (Module.finrank ℚ (edgeKernel G) : ℚ) ≤
      16549022952 - 102155/2 * returnMass G + 199275/2 * bendMass h := by
  have t := weighted_bent_test h (-51) (-327) 35 52 (by norm_num) (by norm_num) (by norm_num)
  unfold bentBound stepBound crossBound at t
  linarith only [t,coincidence_fold h]

noncomputable def stepCost (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : ℚ :=
  524 * rowFold E (P * (P * P)) a + 91904 * rowFold E (P * (turnSum h * (P * turnSum h))) a +
    77432 * rowFold E (P * (P * (P * turnSum h))) a + 55512 * rowFold E (P * (P * (turnSum h * P))) a

lemma step_cost_nonneg (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : 0 ≤ stepCost h a := by
  have p := parallel_nonneg (G := G)
  have r := turn_nonneg h
  have i := row_nonneg (product_nonneg p (product_nonneg p p)) a
  have j := row_nonneg (product_nonneg p (product_nonneg r (product_nonneg p r))) a
  have k := row_nonneg (product_nonneg p (product_nonneg p (product_nonneg p r))) a
  have l := row_nonneg (product_nonneg p (product_nonneg p (product_nonneg r p))) a
  unfold stepCost
  linarith

lemma step_cost_total (h : G.IsSRGWith 99 14 1 2) :
    (∑ a, stepCost h a) = 92166 * returnMass G + 66472 * bendMass h := by
  simp only [stepCost,sum_add_distrib,← mul_sum,fold_rows,fold_cube h,fold_cube_turned h,
    fold_turned_square h,(fold_words h).2.2.1]
  ring

lemma step_cross_commute (h : G.IsSRGWith 99 14 1 2) (b g : ℚ) :
    (stepCross b g P (turnSum h))ᵀ * E = E * (stepCross b g P (turnSum h))ᵀ := by
  have p := parallel_flip (G := G)
  have r := turn_flip h
  have c {X Y : Matrix G.Dart G.Dart ℚ} (i : X * E = E * X) (j : Y * E = E * Y) :
      (X * Y) * E = E * (X * Y) := commute_product i j
  have q : stepCross b g P (turnSum h) * E = E * stepCross b g P (turnSum h) := by
    simp only [stepCross,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      c p (c p (c p (c r p))),c p (c p (c p (c p r))),c p (c p (c r p)),c p (c p (c p r)),
      c p (c r p),c p (c p r),c r p,c p r]
  have t := congrArg transpose q
  rw [transpose_mul,transpose_mul,flip_transpose] at t
  exact t.symm

lemma step_row (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    rowFold E (stepTest (-34) (-307) 54 P (turnSum h) * (W * stepTest (-34) (-307) 54 P (turnSum h))) a ≤
      11815836 + stepCost h a := by
  have p := parallel_nonneg (G := G)
  have r := turn_nonneg h
  have x1 := row_nonneg (product_nonneg p (product_nonneg p (product_nonneg p (product_nonneg r p)))) a
  have x2 := row_nonneg (product_nonneg p (product_nonneg p (product_nonneg p (product_nonneg p r)))) a
  have x3 := row_nonneg (product_nonneg r (product_nonneg p (product_nonneg p (product_nonneg r p)))) a
  have x4 := row_nonneg (product_nonneg r (product_nonneg p (product_nonneg p (product_nonneg p r)))) a
  have x5 := row_nonneg (product_nonneg p (product_nonneg r (product_nonneg p (product_nonneg r p)))) a
  have x6 := row_nonneg (product_nonneg p (product_nonneg r (product_nonneg p (product_nonneg p r)))) a
  have m : rowFold E (turnSum h * (P * (turnSum h * P))) a =
      rowFold E (P * (turnSum h * (P * turnSum h))) a := by
    have e : (P * (turnSum h * (P * turnSum h)))ᵀ = turnSum h * (P * (turnSum h * P)) := by
      simp only [transpose_mul,parallel_transpose,turn_transpose,Matrix.mul_assoc]
    rw [← e]
    refine row_transpose flip_transpose ?_
    rw [e]
    exact commute_product (turn_flip h) (commute_product parallel_flip (left_commute h))
  rw [step_words parallel_transpose (turn_transpose h) (turn_square h)]
  simp only [row_add,row_sub,row_smul,row_transpose flip_transpose (step_cross_commute h _ _),row_one,
    row_parallel h,row_square h,row_outer h,row_middle h,m]
  simp only [stepCross,row_add,row_smul,row_middle h,row_square_turned h,row_front h,row_turned h]
  unfold stepCost
  linarith [row_fourth h a,row_fifth h a]

lemma wedge_projection (h : G.IsSRGWith 99 14 1 2) {Q : Matrix G.Dart G.Dart ℚ} (t : Qᵀ = Q)
    (q : Q * Q = Q) (c : ∀ b, ∃ u : edgeKernel G, ∀ a, Q a b = u.val a.fst a.snd) :
    (∑ a, (#(wedgePairs h a) : ℚ) * Q a a) ≤ 2 * Q.trace := by
  refine (sum_le_sum fun a _ => ?_).trans (projection_energy h t q c)
  have d : 0 ≤ Q a a := by
    have s := congrFun (congrFun q a) a
    rw [Matrix.mul_apply] at s
    rw [← s]
    exact sum_nonneg fun b _ => by
      rw [show Q b a = Q a b from congrFun (congrFun t a) b]
      exact mul_self_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ d
  unfold relationLoad
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem second_test (h : G.IsSRGWith 99 14 1 2) :
    46 * 6095^2 * (Module.finrank ℚ (edgeKernel G) : ℚ) ≤
      98260492176/5 + 552996/5 * returnMass G - 431259/2 * bendMass h := by
  let f := (onDarts G).domRestrict (edgeKernel G)
  let T := stepTest (-34) (-307) 54 P (turnSum h)
  obtain ⟨Q,t,q,k,m⟩ := image_projection f (edge_injection h)
  have tt : Tᵀ = T := step_transpose parallel_transpose (turn_transpose h)
  have te : T * E = E * T := step_flip parallel_flip (turn_flip h)
  have we : W * E = E * W := by
    rw [Matrix.sub_mul,Matrix.mul_sub,parallel_flip,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one]
  have b := m (T * E) 12190 fun u => by
    change (T * E) *ᵥ onDarts G u.val = _
    rw [← mulVec_mulVec,flip_action u.property,mulVec_smul,step_action h u.property]
    change _ = (12190 : ℚ) • onDarts G u.val
    module
  have w := m W 23 fun u => by
    change W *ᵥ onDarts G u.val = _
    rw [sub_mulVec,smul_mulVec,one_mulVec,edge_action h u.property]
    change _ = (23 : ℚ) • onDarts G u.val
    module
  have e := wedge_projection h t q (projection_columns (edge_injection h) m)
  let o (a : G.Dart) : ℚ := 6/5 - 1/10 * #(wedgePairs h a)
  have r (a : G.Dart) : o a * (23 * 12190^2 * Q a a) ≤
      2 * (11815836 * o a + 6/5 * stepCost h a) := by
    have i := row_multiplicity gap_transpose (gap_nonneg h) t q b w a
    have bt : (T * E)ᵀ = T * E := by rw [transpose_mul,flip_transpose,tt,te]
    rw [bt,folded_matrix te we flip_twice,Matrix.smul_apply,smul_eq_mul] at i
    change _ ≤ 2 * rowFold E (T * (W * T)) a at i
    have j := step_row h a
    have c : (#(wedgePairs h a) : ℚ) ≤ 12 := by exact_mod_cast wedge_card h a
    have n : 0 ≤ o a := by unfold o; linarith
    have u : o a ≤ 6/5 := by
      unfold o
      linarith [Nat.cast_nonneg (α := ℚ) #(wedgePairs h a)]
    have x := mul_le_mul_of_nonneg_left (i.trans (mul_le_mul_of_nonneg_left j (by norm_num))) n
    have y := mul_le_mul_of_nonneg_right u (step_cost_nonneg h a)
    linarith
  have s := sum_le_sum (s := univ) fun a _ => r a
  have x : (∑ a, o a * (23 * 12190^2 * Q a a)) =
      23 * 12190^2 * (6/5 * Q.trace - 1/10 * ∑ a, (#(wedgePairs h a) : ℚ) * Q a a) := by
    simp only [Matrix.trace,diag_apply,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by unfold o; ring
  have z := relation_total h
  simp only [relationLoad,sum_add_distrib] at z
  rw [rung_total h] at z
  have y : (∑ a, o a) = 1386 * (6/5) - 1/10 * (bendMass h / 4) := by
    simp only [o,← mul_sum,sum_sub_distrib,sum_const,card_univ,dart_count h,nsmul_eq_mul]
    push_cast
    linarith
  rw [x] at s
  simp only [← mul_sum,sum_add_distrib] at s
  rw [y,step_cost_total h,k] at s
  rw [k] at e
  linarith

theorem edge_eight (h : G.IsSRGWith 99 14 1 2) : Module.finrank ℚ (edgeKernel G) ≤ 8 := by
  by_contra! p
  have q : (9 : ℚ) ≤ Module.finrank ℚ (edgeKernel G) := by exact_mod_cast p
  have r := return_nonneg G h
  have b : 0 ≤ bendMass h := by rw [bend_walks h]; positivity
  linarith [first_test h,second_test h,turn_budget h]

theorem square_lower_eight (h : G.IsSRGWith 99 14 1 2) :
    290 ≤ Module.finrank ℚ (squareSpace G) := by
  have t := period_rank h
  have k := edge_eight h
  omega

theorem grid_square_eight (h : G.IsSRGWith 99 14 1 2) (g : 30 ≤ (Diagonal.grids G).card) :
    320 ≤ Module.finrank ℚ (squareSpace G) := by
  have t := period_rank h
  have k := edge_eight h
  have p := grid_period h
  by_cases e : (Diagonal.grids G).card = 30
  · have u := grid_full h (by rw [e]; norm_num)
    omega
  omega

end Conway99.Correspondence
