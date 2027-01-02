module

public import WeakMitter.Radical

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


abbrev Phase (n : ℕ) := Point n → Point n → ℝ

theorem symbol_nonzero {P : DiffOp n} {d : ℕ}
    (h : diffOpOrder P = d) (hd : 0 < d) : symbol P d ≠ 0 := by
  intro hz
  have H : diffOpOrder P ≤ d - 1 := by
    refine Finset.sup_le ?_
    intro α hα
    have hle : multiDeg α ≤ diffOpOrder P := Finset.le_sup hα
    by_cases he : multiDeg α = d
    · exfalso
      apply Finsupp.mem_support_iff.mp hα
      ext x
      exact mvPolynomial_sum_eq_zero (P.support.filter (fun β => multiDeg β = d))
        (fun β => (P β).1 x) (fun ξ => congrFun (congrFun hz x) ξ)
        α (Finset.mem_filter.mpr ⟨hα, he⟩)
    · omega
  omega

theorem multiDeg_zero {α : Fin n → ℕ} (h : multiDeg α = 0) : α = 0 := by
  funext i
  have hle : α i ≤ multiDeg α :=
    Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  exact Nat.eq_zero_of_le_zero (hle.trans h.le)

theorem order_zero_mul {P : DiffOp n} (hp : diffOpOrder P ≤ 0) :
    P = mulDiffOp0 (P 0).1 (mem_smoothFn.mp (P 0).2) := by
  unfold mulDiffOp0
  ext α
  by_cases h : α = 0
  · subst α
    rw [Finsupp.single_eq_same]
  · have hm : α ∉ P.support := fun hα =>
      h (multiDeg_zero (Nat.eq_zero_of_le_zero ((Finset.le_sup hα).trans hp)))
    rw [Finsupp.single_eq_of_ne h, Finsupp.notMem_support_iff.mp hm]

theorem mulOp_commute {g k : Field n} (hg : Smooth g) (hk : Smooth k) :
    ⁅mulOp g hg, mulOp k hk⁆ = 0 := by
  ext φ x
  change g x * (k x * φ.val x) - k x * (g x * φ.val x) = 0
  ring

namespace Model

variable (S : Model n m)

theorem coefficients_exist (P : S.algebra) : ∃ D : DiffOp n, evalDiffOp D = P.1 :=
  estimationAlgebra_le_diffOpSubalgebra S.f S.hf S.h S.hh P.2

def coefficients : S.algebra →ₗ[ℝ] DiffOp n where
  toFun P := (S.coefficients_exist P).choose
  map_add' P Q := by
    apply evalDiffOp_injective
    rw [evalDiffOp_add, (S.coefficients_exist P).choose_spec,
      (S.coefficients_exist Q).choose_spec, (S.coefficients_exist (P + Q)).choose_spec]
    rfl
  map_smul' t P := by
    apply evalDiffOp_injective
    rw [RingHom.id_apply, evalDiffOp_smul, (S.coefficients_exist P).choose_spec,
      (S.coefficients_exist (t • P)).choose_spec]
    rfl

@[simp] theorem eval_coefficients (P : S.algebra) : evalDiffOp (S.coefficients P) = P.val :=
  (S.coefficients_exist P).choose_spec

theorem coeff_bracket (P Q : S.algebra) :
    S.coefficients ⁅P, Q⁆ = bracketDiffOp (S.coefficients P) (S.coefficients Q) := by
  apply evalDiffOp_injective
  rw [evalDiffOp_bracketDiffOp, eval_coefficients, eval_coefficients, eval_coefficients]
  rfl

theorem coeff_generator :
    S.coefficients S.generator = zakaiDiffOp S.f S.hf S.h S.hh := by
  apply evalDiffOp_injective
  rw [eval_coefficients, evalDiffOp_zakaiDiffOp]
  rfl

theorem coeff_mul {P : S.algebra} {g : Field n} {hg : Smooth g} (h : P.val = mulOp g hg) :
    S.coefficients P = mulDiffOp0 g hg := by
  apply evalDiffOp_injective
  rw [eval_coefficients, evalDiffOp_mulDiffOp0, h]

def degree (P : S.algebra) : ℕ := diffOpOrder (S.coefficients P)

def filtration (d : ℕ) : Submodule ℝ S.algebra where
  carrier := {P | S.degree P ≤ d}
  zero_mem' := by simp [degree, diffOpOrder_zero]
  add_mem' := by
    intro P Q hP hQ
    change diffOpOrder (S.coefficients (P + Q)) ≤ d
    rw [map_add]
    exact (diffOpOrder_add_le _ _).trans (max_le hP hQ)
  smul_mem' := by
    intro c P hP
    change diffOpOrder (S.coefficients (c • P)) ≤ d
    rw [map_smul]
    exact (diffOpOrder_smul_le _ _).trans hP

theorem mem_filtration {P : S.algebra} {d : ℕ} :
    P ∈ S.filtration d ↔ S.degree P ≤ d := Iff.rfl

theorem degree_bound (hS : S.finite) : ∃ K : ℕ, ∀ P : S.algebra, S.degree P ≤ K := by
  obtain ⟨K, hK⟩ := exists_order_bound S.f S.hf S.h S.hh hS
  exact ⟨K, fun P => hK (S.coefficients P) (by rw [S.eval_coefficients]; exact P.2)⟩

theorem degree_bracket {P Q : S.algebra} {a b : ℕ}
    (hp : S.degree P ≤ a) (hq : S.degree Q ≤ b) : S.degree ⁅P, Q⁆ ≤ a + b - 1 := by
  rw [degree, coeff_bracket]
  exact diffOpOrder_bracketDiffOp_le _ _ _ _ hp hq

theorem degree_generator : S.degree S.generator ≤ 2 := by
  rw [degree, coeff_generator]
  exact diffOpOrder_zakaiDiffOp_le _ _ _ _

theorem degree_mul {P : S.algebra} {g : Field n} {hg : Smooth g} (h : P.val = mulOp g hg) :
    S.degree P = 0 := by
  rw [degree, S.coeff_mul h, diffOpOrder_mulDiffOp0]

theorem multiplier {P : S.algebra} (hp : S.degree P ≤ 0) :
    ∃ (g : Field n) (hg : Smooth g), P.val = mulOp g hg := by
  refine ⟨_, mem_smoothFn.mp (S.coefficients P 0).2, ?_⟩
  have h := congrArg evalDiffOp (order_zero_mul hp)
  rwa [eval_coefficients, evalDiffOp_mulDiffOp0] at h

theorem commute_zero {P Q : S.algebra} (hp : S.degree P ≤ 0) (hq : S.degree Q ≤ 0) :
    ⁅P, Q⁆ = 0 := by
  obtain ⟨_, hg, he⟩ := S.multiplier hp
  obtain ⟨_, hk, hf⟩ := S.multiplier hq
  apply Subtype.ext
  change ⁅P.val, Q.val⁆ = (0 : Operator n)
  rw [he, hf, mulOp_commute]

theorem nilpotent_mul {e : S.algebra} (he : S.degree e ≤ 0) (z : S.algebra) :
    ∃ k : ℕ, (LieAlgebra.ad ℝ S.algebra e ^ k) z = 0 := by
  suffices H : ∀ d : ℕ, ∀ P : S.algebra, S.degree P ≤ d →
      (LieAlgebra.ad ℝ S.algebra e ^ (d + 1)) P = 0 from ⟨_, H _ z le_rfl⟩
  intro d
  induction d with
  | zero =>
    intro P hp
    rw [pow_one]
    exact S.commute_zero he hp
  | succ d ih =>
    intro P hp
    rw [pow_succ, mul_apply_eq_comp]
    exact ih ⁅e, P⁆ ((S.degree_bracket he hp).trans (by omega))

def sym (d : ℕ) : S.algebra →ₗ[ℝ] Phase n where
  toFun P := symbol (S.coefficients P) d
  map_add' P Q := by
    rw [map_add]
    funext x ξ
    exact symbol_add _ _ _ _ _
  map_smul' c P := by
    rw [map_smul, RingHom.id_apply]
    funext x ξ
    exact symbol_smul _ _ _ _ _

theorem sym_bracket {P Q : S.algebra} {a b : ℕ}
    (hp : S.degree P ≤ a) (hq : S.degree Q ≤ b) (h : 1 ≤ a + b) :
    S.sym (a + b - 1) ⁅P, Q⁆ = poisson (S.sym a P) (S.sym b Q) := by
  change symbol (S.coefficients _) _ = _
  rw [coeff_bracket]
  funext x ξ
  exact symbol_bracketDiffOp _ _ _ _ hp hq h _ _

theorem sym_generator : S.sym 2 S.generator = fun _ ξ => (1 / 2 : ℝ) * ∑ i, (ξ i)^2 := by
  change symbol (S.coefficients _) _ = _
  rw [coeff_generator]
  funext x ξ
  exact symbol_zakaiDiffOp_two _ _ _ _ _ _

theorem sym_mul {P : S.algebra} {g : Field n} {hg : Smooth g} (h : P.val = mulOp g hg) :
    S.sym 0 P = fun x _ => g x := by
  change symbol (S.coefficients _) _ = _
  rw [S.coeff_mul h]
  funext x ξ
  exact symbol_mulDiffOp0 _ _ _ _

theorem sym_zero {P : S.algebra} {d : ℕ} (h : S.degree P < d) : S.sym d P = 0 := by
  funext x ξ
  exact symbol_eq_zero_of_lt _ h x ξ

theorem degree_drop {P : S.algebra} {d : ℕ} (h : S.degree P ≤ d) (hz : S.sym d P = 0) :
    S.degree P ≤ d - 1 := by
  by_contra hn
  have he : S.degree P = d := by omega
  exact symbol_nonzero he (by omega) hz

theorem degree_exact {P : S.algebra} {d : ℕ} (h : S.degree P ≤ d) (hz : S.sym d P ≠ 0) :
    S.degree P = d :=
  le_antisymm h (le_of_not_gt fun h' => hz (S.sym_zero h'))

end Model

end WeakMitter
