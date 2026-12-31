module

public import Conway99.EdgeBalance

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y Z : Matrix V V ℚ} {x y z u v : V}

def starPower (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ)
    (n : ℕ) (x : V) : ℚ := ∑ y ∈ G.neighborFinset x, X x y ^ n

omit [DecidableEq V] in
lemma third_shift (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (a : ℚ) (y : V) :
    (∑ z ∈ G.neighborFinset y, (a + X y z)^3) =
      14*a^3 + 3*a*starPower G X 2 y + starPower G X 3 y := by
  classical
  have t (z : V) : (a + X y z)^3 =
    a^3 + 3*a^2*X y z + 3*a*X y z ^ 2 + X y z ^ 3 := by ring
  simp_rw [t, sum_add_distrib, ← mul_sum, (edge_diagonal h p y).2, sum_const,
    G.card_neighborFinset_eq_degree, h.regular.degree_eq, starPower]
  norm_num

omit [DecidableEq V] in
lemma fifth_shift (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (a : ℚ) (y : V) :
    (∑ z ∈ G.neighborFinset y, (a + X y z)^5) =
      14*a^5 + 10*a^3*starPower G X 2 y + 10*a^2*starPower G X 3 y +
        5*a*starPower G X 4 y + starPower G X 5 y := by
  classical
  have t (z : V) : (a + X y z)^5 =
    a^5 + 5*a^4*X y z + 10*a^3*X y z ^ 2 + 10*a^2*X y z ^ 3 +
      5*a*X y z ^ 4 + X y z ^ 5 := by ring
  simp_rw [t, sum_add_distrib, ← mul_sum, (edge_diagonal h p y).2, sum_const,
    G.card_neighborFinset_eq_degree, h.regular.degree_eq, starPower]
  norm_num

omit [DecidableEq V] in
theorem third_balance (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (x : V) :
    (∑ y ∈ G.neighborFinset x, starPower G X 3 y) + 7 * starPower G X 3 x =
      -3 * ∑ y ∈ G.neighborFinset x, X x y * starPower G X 2 y := by
  classical
  have t := edge_balance h p (fun a => a ^ 3) (by intro a; ring) x
  simp only [third_shift h p, sum_add_distrib, mul_pow, mul_assoc, ← mul_sum] at t
  change _ + starPower G X 3 x = (2:ℚ)^3 * starPower G X 3 x at t
  rw [show (∑ y ∈ G.neighborFinset x, X x y ^ 3) = starPower G X 3 x from rfl] at t
  linarith

omit [DecidableEq V] in
lemma third_star (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (y : V) :
    (∑ x ∈ G.neighborFinset y, ∑ z ∈ G.neighborFinset y, (X y x + X y z)^3) =
      28 * starPower G X 3 y := by
  classical
  simp_rw [third_shift h p, sum_add_distrib, ← sum_mul, ← mul_sum, (edge_diagonal h p y).2,
    sum_const, G.card_neighborFinset_eq_degree, h.regular.degree_eq, starPower]
  norm_num
  ring

omit [DecidableEq V] in
lemma fifth_star (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (y : V) :
    (∑ x ∈ G.neighborFinset y, ∑ z ∈ G.neighborFinset y, (X y x + X y z)^5) =
      28 * starPower G X 5 y + 20 * (starPower G X 2 y * starPower G X 3 y) := by
  classical
  simp_rw [fifth_shift h p, sum_add_distrib, ← sum_mul, ← mul_sum, (edge_diagonal h p y).2,
    sum_const, G.card_neighborFinset_eq_degree, h.regular.degree_eq, starPower]
  norm_num
  ring

omit [DecidableEq V] in
theorem cubic_total (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) :
    ∑ y, starPower G X 3 y = 0 := by
  have t := edge_balance_total h p (fun a => a ^ 3) (by intro a; ring)
  simp only [third_star h p, mul_pow, ← mul_sum, starPower] at t
  unfold starPower
  linarith

omit [DecidableEq V] in
theorem fifth_total (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) :
    3 * ∑ y, starPower G X 5 y = 20 * ∑ y, starPower G X 2 y * starPower G X 3 y := by
  have t := edge_balance_total h p (fun a => a ^ 5) (by intro a; ring)
  simp only [fifth_star h p, sum_add_distrib, mul_pow, ← mul_sum, starPower] at t
  unfold starPower
  linarith

local notation "A" => G.adjMatrix ℚ

lemma third_vector (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) :
    A *ᵥ starPower G X 3 + (7:ℚ) • starPower G X 3 =
      (-3:ℚ) • X *ᵥ starPower G X 2 := by
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, _root_.SimpleGraph.adjMatrix_mulVec_apply]
  rw [third_balance h p]
  congr 1
  unfold mulVec dotProduct
  refine sum_subset (subset_univ _) ?_
  intro y _ n
  by_cases e : x = y
  · subst y
    rw [(edge_diagonal h p x).1, zero_mul]
  rw [p.1.2 e (by simpa using n), zero_mul]

omit [DecidableEq V] in
lemma kernel_interchange (p : X ∈ edgeKernel G) (d : V → ℚ) :
    A *ᵥ (X *ᵥ d) + X *ᵥ (A *ᵥ d) + X *ᵥ d = 0 := by
  have t := congrArg (fun M : Matrix V V ℚ => M *ᵥ d) (show shift G X = 0 from p.2)
  change (A * X + X * A + X) *ᵥ d = (0 : Matrix V V ℚ) *ᵥ d at t
  simpa only [add_mulVec, zero_mulVec, ← mulVec_mulVec] using t

theorem third_eliminate (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) :
    (10:ℚ) • starPower G X 3 +
      X *ᵥ (A *ᵥ starPower G X 2 + (7:ℚ) • starPower G X 2) = 0 := by
  let d := starPower G X 2
  let u := starPower G X 3
  have c := third_vector h p
  have w := congrArg (fun v => A *ᵥ v) c
  have g : onesMatrix V *ᵥ u = 0 := by
    ext x
    simp [onesMatrix, mulVec, dotProduct, u, cubic_total h p]
  have z := congrArg (fun M : Matrix V V ℚ => M *ᵥ u) (adjMatrix_sq_rat h)
  simp only [← mulVec_mulVec,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,g,smul_zero] at z
  change A *ᵥ u + (7:ℚ) • u = (-3:ℚ) • (X *ᵥ d) at c
  change A *ᵥ (A *ᵥ u + (7:ℚ) • u) = A *ᵥ ((-3:ℚ) • (X *ᵥ d)) at w
  simp only [mulVec_add,mulVec_smul] at w
  change (10:ℚ) • u + X *ᵥ (A *ᵥ d + (7:ℚ) • d) = 0
  rw [mulVec_add, mulVec_smul]
  ext x
  have a := congrFun c x
  have b := congrFun w x
  have e := congrFun z x
  have f := congrFun (kernel_interchange p d) x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at a b e f ⊢
  linarith

omit [DecidableEq V] in
lemma kernel_energy (p : X ∈ edgeKernel G) (d : V → ℚ) :
    2 * (d ⬝ᵥ (X *ᵥ (A *ᵥ d))) + d ⬝ᵥ (X *ᵥ d) = 0 := by
  have b : d ⬝ᵥ (A *ᵥ (X *ᵥ d)) = d ⬝ᵥ (X *ᵥ (A *ᵥ d)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (G.isSymm_adjMatrix (α := ℚ)).eq,
      dotProduct_comm, dotProduct_mulVec d X, ← mulVec_transpose, (show Xᵀ = X from p.1.1)]
  have t := congrArg (fun v => d ⬝ᵥ v) (kernel_interchange p d)
  simp only [dotProduct_add, dotProduct_zero, b] at t
  linarith

theorem fifth_eliminate (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) :
    3 * ∑ y, starPower G X 5 y =
      -13 * (starPower G X 2 ⬝ᵥ (X *ᵥ starPower G X 2)) := by
  let d := starPower G X 2
  have t := congrArg (fun v => d ⬝ᵥ v) (third_eliminate h p)
  simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_zero] at t
  rw [fifth_total h p]
  change 20 * (d ⬝ᵥ starPower G X 3) = -13 * (d ⬝ᵥ (X *ᵥ d))
  dsimp only [d] at t ⊢
  linarith [kernel_energy p (starPower G X 2)]

end Conway99.Correspondence
