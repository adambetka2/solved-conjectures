module

public import Conway99.BalancedLift
public import Conway99.SquareScalar

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Matrix TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X : Matrix V V ℚ} {T : Module.End ℚ (Matrix V V ℚ)}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V


def jaegerSchur {K : Type*} [Field K] (B : Matrix V V K) : Module.End K (Matrix V V K) where
  toFun := Matrix.hadamard B
  map_add' X Y := Matrix.hadamard_add B X Y
  map_smul' c X := Matrix.hadamard_smul B X c

def jaegerOver (K : Type*) [Field K] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Subalgebra K (Module.End K (Matrix V V K)) :=
  let B := G.adjMatrix K
  let F := Matrix.of (fun _ _ : V => (1 : K)) - 1 - B
  Algebra.adjoin K {LinearMap.mulLeft K 1, LinearMap.mulRight K 1, jaegerSchur 1,
    LinearMap.mulLeft K B, LinearMap.mulRight K B, jaegerSchur B,
    LinearMap.mulLeft K F, LinearMap.mulRight K F, jaegerSchur F}

def jaegerAlgebra (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Subalgebra ℚ (Module.End ℚ (Matrix V V ℚ)) :=
  jaegerOver ℚ G

def jaegerCast (K : Type*) [Field K] [CharZero K] (X : Matrix V V ℚ) : Matrix V V K :=
  X.map (algebraMap ℚ K)

variable {K : Type*} [Field K] [CharZero K] {U : Module.End K (Matrix V V K)}

local notation "B" => G.adjMatrix K
local notation "F" => Matrix.of (fun _ _ : V => (1 : K)) - 1 - B

private lemma jaeger_multipliers (h : G.IsSRGWith 99 14 1 2) (p : X ∈ farMode G 3) :
    B * jaegerCast K X = (3 : K) • jaegerCast K X ∧
    jaegerCast K X * B = (3 : K) • jaegerCast K X ∧
    F * jaegerCast K X = (-4 : K) • jaegerCast K X ∧
    jaegerCast K X * F = (-4 : K) • jaegerCast K X := by
  obtain ⟨s, _, _, e⟩ := far_mode_iff.mp p
  have a : jaegerCast K A = B := by
    ext i j
    simp [jaegerCast, _root_.SimpleGraph.adjMatrix_apply]
  have b : jaegerCast K (J - 1 - A) = F := by
    have j : jaegerCast K J = Matrix.of (fun _ _ : V => (1 : K)) := by
      ext i k
      simp [jaegerCast, TriangleForest.onesMatrix]
    unfold jaegerCast at a j ⊢
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _),
      Matrix.map_one _ (map_zero _) (map_one _), j, a]
  have f : X * (J - 1 - A) = (-4 : ℚ) • X := by
    rw [Matrix.mul_sub, Matrix.mul_sub, eigen_center h e (by norm_num), Matrix.mul_one, e]
    module
  have l := congrArg transpose e
  have m := congrArg transpose f
  rw [transpose_mul, TriangleForest.adjMatrix_transpose, s.eq, transpose_smul, s.eq] at l
  rw [transpose_mul, transpose_sub, transpose_sub, TriangleForest.onesMatrix_transpose, transpose_one,
    TriangleForest.adjMatrix_transpose, s.eq, transpose_smul, s.eq] at m
  rw [← b, ← a]
  unfold jaegerCast
  simp only [← Matrix.map_mul, l, e, m, f]
  constructor
  · ext i j
    simp [smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> simp [smul_eq_mul]

private lemma jaeger_masks (p : X ∈ farMode G 3) :
    jaegerSchur 1 (jaegerCast K X) = 0 ∧ jaegerSchur B (jaegerCast K X) = 0 ∧
    jaegerSchur F (jaegerCast K X) = jaegerCast K X := by
  obtain ⟨_, d, a, _⟩ := far_mode_iff.mp p
  refine ⟨Matrix.one_hadamard_eq_zero_iff.mpr ?_, ?_, ?_⟩
  · ext i
    simp [jaegerCast, Matrix.diag, d]
  · ext i j
    by_cases q : G.Adj i j
    · simp [jaegerSchur, jaegerCast, a q]
    · simp [jaegerSchur, jaegerCast, q]
  · ext i j
    by_cases r : i = j
    · subst j
      simp [jaegerSchur, jaegerCast, d]
    by_cases q : G.Adj i j
    · simp [jaegerSchur, jaegerCast, a q]
    · simp [jaegerSchur, jaegerCast, q, Matrix.one_apply_ne r]

theorem jaeger_scalar_over (h : G.IsSRGWith 99 14 1 2) (t : U ∈ jaegerOver K G) :
    ∃ c : K, ∀ X ∈ farMode G 3, U (jaegerCast K X) = c • jaegerCast K X := by
  unfold jaegerOver at t
  induction t using Algebra.adjoin_induction with
  | mem U t =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at t
    rcases t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, fun X _ => by rw [LinearMap.mulLeft_apply, Matrix.one_mul, one_smul]⟩
    · exact ⟨1, fun X _ => by rw [LinearMap.mulRight_apply, Matrix.mul_one, one_smul]⟩
    · exact ⟨0, fun X p => by rw [zero_smul]; exact (jaeger_masks p).1⟩
    · exact ⟨3, fun X p => (jaeger_multipliers h p).1⟩
    · exact ⟨3, fun X p => (jaeger_multipliers h p).2.1⟩
    · exact ⟨0, fun X p => by rw [zero_smul]; exact (jaeger_masks p).2.1⟩
    · exact ⟨-4, fun X p => (jaeger_multipliers h p).2.2.1⟩
    · exact ⟨-4, fun X p => (jaeger_multipliers h p).2.2.2⟩
    · exact ⟨1, fun X p => by rw [one_smul]; exact (jaeger_masks p).2.2⟩
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨r, fun X _ => rfl⟩
  | add T U _ _ a b =>
    obtain ⟨c, f⟩ := a
    obtain ⟨d, g⟩ := b
    exact ⟨c + d, fun X p => by rw [LinearMap.add_apply, f X p, g X p, add_smul]⟩
  | mul T U _ _ a b =>
    obtain ⟨c, f⟩ := a
    obtain ⟨d, g⟩ := b
    refine ⟨c * d, fun X p => ?_⟩
    rw [mul_apply_eq_comp, g X p, map_smul, f X p, smul_smul, mul_comm]

theorem jaeger_scalar (h : G.IsSRGWith 99 14 1 2) (t : T ∈ jaegerAlgebra G) :
    ∃ c : ℚ, ∀ X ∈ farMode G 3, T X = c • X := by
  exact jaeger_scalar_over h (K := ℚ) (U := T) t

theorem jaeger_sign_separation (h : G.IsSRGWith 99 14 1 2) (t : T ∈ jaegerAlgebra G) :
    ¬ ∀ X ∈ farMode G 3, T X = signProjection G X := by
  intro r
  obtain ⟨c, f⟩ := jaeger_scalar h t
  exact sign_not_scalar h ⟨c, fun X p => (r X p).symm.trans (f X p)⟩

private lemma exchange_not_scalar (h : G.IsSRGWith 99 14 1 2) :
    ¬ ∃ c : ℚ, ∀ X ∈ farMode G 3, exchangeDiagonals G X = c • X := by
  rintro ⟨c, f⟩
  refine sign_not_scalar h ⟨(1 - c) / 2, fun X p => ?_⟩
  have e := f X p
  change X - (2 : ℚ) • signProjection G X = c • X at e
  calc
    signProjection G X = (1 / 2 : ℚ) • (X - (X - (2 : ℚ) • signProjection G X)) := by module
    _ = _ := by rw [e]; module

theorem jaeger_exchange_separation (h : G.IsSRGWith 99 14 1 2) (t : T ∈ jaegerAlgebra G) :
    ¬ ∀ X ∈ farMode G 3, T X = exchangeDiagonals G X := by
  intro r
  obtain ⟨c, f⟩ := jaeger_scalar h t
  exact exchange_not_scalar h ⟨c, fun X p => (r X p).symm.trans (f X p)⟩

theorem sign_not_jaeger (h : G.IsSRGWith 99 14 1 2) :
    signProjection G ∉ jaegerAlgebra G := by
  exact fun t => jaeger_sign_separation h t (fun _ _ => rfl)

theorem exchange_not_jaeger (h : G.IsSRGWith 99 14 1 2) :
    exchangeDiagonals G ∉ jaegerAlgebra G := by
  exact fun t => jaeger_exchange_separation h t (fun _ _ => rfl)

private lemma jaeger_descend (h : G.IsSRGWith 99 14 1 2) (t : U ∈ jaegerOver K G)
    (r : ∀ X ∈ farMode G 3, U (jaegerCast K X) = jaegerCast K (T X)) :
    ∃ c : ℚ, ∀ X ∈ farMode G 3, T X = c • X := by
  obtain ⟨c, f⟩ := jaeger_scalar_over h t
  have v (X) (p : X ∈ farMode G 3) (i j : V) :
      algebraMap ℚ K (T X i j) = c * algebraMap ℚ K (X i j) :=
    congrArg (fun M : Matrix V V K => M i j) ((r X p).symm.trans (f X p))
  by_cases z : ∃ X ∈ farMode G 3, ∃ i j, X i j ≠ 0
  · obtain ⟨X, p, i, j, n⟩ := z
    have d : algebraMap ℚ K (T X i j / X i j) = c := by
      rw [map_div₀, v X p, mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr n)]
    refine ⟨T X i j / X i j, fun Y q => ?_⟩
    ext a b
    apply (algebraMap ℚ K).injective
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, d, v Y q]
  refine ⟨0, fun Y q => ?_⟩
  have y : Y = 0 := by
    ext i j
    exact by_contra fun n => z ⟨Y, q, i, j, n⟩
  rw [y, map_zero, zero_smul]

theorem jaeger_sign_separation_over (h : G.IsSRGWith 99 14 1 2) (t : U ∈ jaegerOver K G) :
    ¬ ∀ X ∈ farMode G 3, U (jaegerCast K X) = jaegerCast K (signProjection G X) := by
  exact fun r => sign_not_scalar h (jaeger_descend h t r)

theorem jaeger_exchange_separation_over (h : G.IsSRGWith 99 14 1 2) (t : U ∈ jaegerOver K G) :
    ¬ ∀ X ∈ farMode G 3, U (jaegerCast K X) = jaegerCast K (exchangeDiagonals G X) := by
  exact fun r => exchange_not_scalar h (jaeger_descend h t r)

end Conway99.Correspondence
