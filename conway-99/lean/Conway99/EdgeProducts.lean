module

public import Conway99.StarCubes

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y Z : Matrix V V ℚ} {x y z u v : V}

omit [DecidableEq V] in
theorem triple_balance (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ edgeKernel G) (q : Y ∈ edgeKernel G) (r : Z ∈ edgeKernel G) :
    ∑ x, ∑ y ∈ G.neighborFinset x, X x y * Y x y * Z x y = 0 := by
  let K := edgeKernel G
  have t : 6 * (∑ x, ∑ y ∈ G.neighborFinset x, X x y * Y x y * Z x y) =
      (∑ x, starPower G (X + Y + Z) 3 x) - (∑ x, starPower G (X + Y) 3 x) -
      (∑ x, starPower G (Y + Z) 3 x) - (∑ x, starPower G (Z + X) 3 x) +
      (∑ x, starPower G X 3 x) + (∑ x, starPower G Y 3 x) + ∑ x, starPower G Z 3 x := by
    simp only [starPower, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [Matrix.add_apply]
    ring
  rw [cubic_total h (K.add_mem (K.add_mem p q) r), cubic_total h (K.add_mem p q),
    cubic_total h (K.add_mem q r), cubic_total h (K.add_mem r p),
    cubic_total h p, cubic_total h q, cubic_total h r] at t
  linarith

lemma edge_off (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (e : ¬ G.Adj x y) : X x y = 0 := by
  by_cases n : x = y
  · subst y
    exact (edge_diagonal h p x).1
  exact p.1.2 n e

def edgeMoment (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ)
    (f : ℚ → ℚ) : Matrix V V ℚ :=
  Matrix.of fun x y => if G.Adj x y then f (X x y) else 0

def momentRow (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (X : Matrix V V ℚ) (f : ℚ → ℚ) (x : V) :=
  ∑ y ∈ G.neighborFinset x, f (2 * X x y)

lemma moment_product (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ)
    (f g : ℚ → ℚ) (x z : V) :
    (edgeMoment G X f * edgeMoment G X g) x z =
    ∑ y ∈ Diagonal.common G x z, f (X x y) * g (X y z) := by
  rw [Matrix.mul_apply]
  have e : Diagonal.common G x z = univ.filter (fun y => G.Adj x y ∧ G.Adj y z) := by
    ext y
    simp only [Diagonal.mem_common, mem_filter, mem_univ, true_and]
    exact and_congr_right fun _ => ⟨fun h => h.symm, fun h => h.symm⟩
  rw [e, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  simp only [edgeMoment, Matrix.of_apply]
  by_cases a : G.Adj x y <;> by_cases b : G.Adj y z <;> simp [a,b]

lemma power_one_edge (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) :
    edgeMoment G X (fun a => a) = X := by
  ext i j
  by_cases e : G.Adj i j
  · simp [edgeMoment, e]
  simp [edgeMoment,e,edge_off h p e]

lemma power_two_edge (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) :
    edgeMoment G X (fun a => a^2) = squared X := by
  ext i j
  by_cases e : G.Adj i j
  · simp [edgeMoment, squared, e]
  simp [edgeMoment, squared,e,edge_off h p e]

theorem cubic_matrix (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) :
    shift G (edgeMoment G X (fun a => a^3)) +
      (3:ℚ) • (squared X * X + X * squared X) =
    diagonal (momentRow G X (fun a => a^3)) := by
  have c : edgeMoment G X (fun _ => 1) = G.adjMatrix ℚ := by
    ext i j
    simp [edgeMoment, _root_.SimpleGraph.adjMatrix_apply]
  ext i j
  rw [shift_apply, ← c, ← power_two_edge h p]
  have t := star_path_balance h p (fun a => a ^ 3) (by intro a; ring) i j
  have d : diagonal (momentRow G X (fun a => a^3)) i j =
      if i = j then ∑ y ∈ G.neighborFinset i, (2 * X i y)^3 else 0 := by
    simp [Matrix.diagonal_apply,momentRow]
  rw [d, ← t]
  have b := moment_product G X (fun a => a^2) (fun a => a) i j
  have e := moment_product G X (fun a => a) (fun a => a^2) i j
  rw [power_one_edge h p] at b e
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, b, e, moment_product]
  change _ + (if G.Adj i j then X i j ^ 3 else 0) + _ = _
  rw [add_right_comm, add_left_inj]
  simp only [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  ring

def positivePart (X : Matrix V V ℚ) : Matrix V V ℚ := (1/2:ℚ) • (squared X + X)

def negativePart (X : Matrix V V ℚ) : Matrix V V ℚ := (1/2:ℚ) • (squared X - X)

theorem signed_anticommute (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (s : ∀ i j, X i j ^ 3 = X i j) :
    squared X * X + X * squared X = 0 := by
  have a : edgeMoment G X (fun x => x^3) = X := by
    refine Eq.trans ?_ (power_one_edge h p)
    ext i j
    simp [edgeMoment,s]
  have b : momentRow G X (fun x => x^3) = 0 := by
    ext x
    simp only [momentRow, mul_pow, s, ← mul_sum, (edge_diagonal h p x).2,
      Pi.zero_apply, mul_zero]
  have t := cubic_matrix h p
  rw [a, show shift G X = 0 from p.2, zero_add, b, show diagonal (0 : V → ℚ) = 0 from diagonal_zero] at t
  exact (smul_eq_zero.mp t).resolve_left (by norm_num)

theorem signed_pair (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (s : ∀ i j, X i j ^ 3 = X i j) :
    positivePart X * positivePart X = negativePart X * negativePart X := by
  have q := signed_anticommute h p s
  rw [positivePart,negativePart,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul]
  congr 2
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
  rw [show squared X * X = -(X * squared X) from eq_neg_of_add_eq_zero_left q]
  abel

theorem signed_neighbors (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (s : ∀ i j, X i j = 0 ∨ X i j = 1 ∨ X i j = -1) (i j : V) :
    #{y | X i y = 1 ∧ X j y = 1} = #{y | X i y = -1 ∧ X j y = -1} := by
  have b (x y : V) : X x y ^ 3 = X x y := by
    rcases s x y with q|q|q <;> rw [q] <;> norm_num
  have t := congrArg (fun M => M i j) (signed_pair h p b)
  rw [Matrix.mul_apply,Matrix.mul_apply] at t
  have a (y : V) : positivePart X i y * positivePart X y j =
      if X i y = 1 ∧ X j y = 1 then 1 else 0 := by
    simp only [positivePart,squared,Matrix.smul_apply,Matrix.add_apply,Matrix.of_apply,
      Matrix.IsSymm.apply p.1.1 j y,smul_eq_mul]
    rcases s i y with r|r|r <;> rcases s j y with q|q|q <;> rw [r,q] <;> norm_num
  have c (y : V) : negativePart X i y * negativePart X y j =
      if X i y = -1 ∧ X j y = -1 then 1 else 0 := by
    simp only [negativePart,squared,Matrix.smul_apply,Matrix.sub_apply,Matrix.of_apply,
      Matrix.IsSymm.apply p.1.1 j y,smul_eq_mul]
    rcases s i y with r|r|r <;> rcases s j y with q|q|q <;> rw [r,q] <;> norm_num
  simp_rw [a,c,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at t
  exact_mod_cast t

theorem signed_load (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (s : ∀ i j, X i j ^ 3 = X i j) :
    X *ᵥ starPower G X 2 = 0 := by
  have t := third_vector h p
  have z : starPower G X 3 = 0 := by
    ext x
    simp [starPower,s,(edge_diagonal h p x).2]
  rw [z,mulVec_zero,smul_zero,add_zero] at t
  exact (smul_eq_zero.mp t.symm).resolve_left (by norm_num)

end Conway99.Correspondence
