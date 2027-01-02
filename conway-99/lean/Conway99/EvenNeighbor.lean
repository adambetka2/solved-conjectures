module

public import Conway99.LatticeDescent
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Matrix

section Neighbor

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

noncomputable def nbB (Ω ℓ : κ → ℤ) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℚ :=
  fromBlocks 1 (of fun a _ => (Ω a : ℚ) / 2) (of fun _ b => -(ℓ b : ℚ)) (of fun _ _ => 1 / 2)

noncomputable def nbBinv (Ω ℓ : κ → ℤ) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℚ :=
  fromBlocks (1 - of fun a b => (Ω a : ℚ) / 2 * ℓ b) (of fun a _ => -(Ω a : ℚ) / 2)
    (of fun _ b => (ℓ b : ℚ)) 1

def nbG (G : Matrix κ κ ℤ) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℤ := fromBlocks G 0 0 1

def nbE (G : Matrix κ κ ℤ) (ℓ c : κ → ℤ) (d : ℤ) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℤ :=
  fromBlocks (G + vecMulVec ℓ ℓ) (of fun a _ => c a) (of fun _ b => c b) (of fun _ _ => d)

omit [DecidableEq κ] in
theorem sum_cast_dot {Ω ℓ : κ → ℤ} (h : ℓ ⬝ᵥ Ω = 1) : ∑ c, (ℓ c : ℚ) * Ω c = 1 := by
  have : ((ℓ ⬝ᵥ Ω : ℤ) : ℚ) = 1 := by rw [h]; rfl
  simpa [dotProduct] using this

theorem nbB_mul_inv {Ω ℓ : κ → ℤ} (h : ℓ ⬝ᵥ Ω = 1) : nbB Ω ℓ * nbBinv Ω ℓ = 1 := by
  have hq := sum_cast_dot h
  rw [nbB, nbBinv, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · ext a b
    simp [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
  · ext a b
    simp
    ring
  · ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.zero_apply, Fintype.sum_unique]
    have e : ∀ x, -(ℓ x : ℚ) * ((if x = b then 1 else 0) - (Ω x : ℚ) / 2 * ℓ b) =
        (ℓ x * Ω x) * (ℓ b / 2) - (if x = b then (ℓ b : ℚ) else 0) := by
      intro x
      split_ifs with hx
      · rw [hx]; ring
      · ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, ← Finset.sum_mul, hq,
      Finset.sum_ite_eq']
    simp
    ring
  · ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_unique]
    have : ∑ x, -(ℓ x : ℚ) * (-(Ω x : ℚ) / 2) = 1 / 2 := by
      rw [← hq, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [this]
    norm_num

theorem det_nbB {Ω ℓ : κ → ℤ} (h : ℓ ⬝ᵥ Ω = 1) : (nbB Ω ℓ).det = 1 := by
  have hq := sum_cast_dot h
  rw [nbB, Matrix.det_fromBlocks_one₁₁, Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
  have : ∑ x, -(ℓ x : ℚ) * ((Ω x : ℚ) / 2) = -(1 / 2) := by
    rw [← hq, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [this]
  norm_num

theorem nb_gram {G : Matrix κ κ ℤ} (hG : Gᵀ = G) {Ω ℓ c : κ → ℤ} {d : ℤ}
    (hc : ∀ a, 2 * c a = (G *ᵥ Ω) a - ℓ a) (hd : 4 * d = Ω ⬝ᵥ (G *ᵥ Ω) + 1) :
    (nbB Ω ℓ)ᵀ * (nbG G).map (Int.castRingHom ℚ) * nbB Ω ℓ =
      (nbE G ℓ c d).map (Int.castRingHom ℚ) := by
  have hGs : ∀ x y, G x y = G y x := fun x y => by
    have := congrFun (congrFun hG y) x
    simpa using this
  rw [nbB, nbG, nbE, fromBlocks_transpose, fromBlocks_map, fromBlocks_map, fromBlocks_multiply,
    fromBlocks_multiply]
  congr 1
  · ext a b
    simp [Matrix.mul_apply, vecMulVec_apply]
  · ext a b
    simp [Matrix.mul_apply]
    have h1 : ((2 * c a : ℤ) : ℚ) = (((G *ᵥ Ω) a - ℓ a : ℤ) : ℚ) := by rw [hc a]
    push_cast [Matrix.mulVec, dotProduct] at h1
    have h2 : ∑ j, (G a j : ℚ) * ((Ω j : ℚ) / 2) = (∑ j, (G a j : ℚ) * Ω j) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    linarith
  · ext a b
    simp [Matrix.mul_apply, Function.swap]
    have h1 : ((2 * c b : ℤ) : ℚ) = (((G *ᵥ Ω) b - ℓ b : ℤ) : ℚ) := by rw [hc b]
    push_cast [Matrix.mulVec, dotProduct] at h1
    have h2 : ∑ j, (Ω j : ℚ) / 2 * (G j b : ℚ) = (∑ j, (G b j : ℚ) * Ω j) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by rw [hGs j b]; ring
    rw [h2]
    linarith
  · ext a b
    simp [Matrix.mul_apply, Function.swap]
    have h1 : ((4 * d : ℤ) : ℚ) = ((Ω ⬝ᵥ (G *ᵥ Ω) + 1 : ℤ) : ℚ) := by rw [hd]
    push_cast [Matrix.mulVec, dotProduct] at h1
    have h2 : ∑ j, (∑ i, (Ω i : ℚ) / 2 * (G i j : ℚ)) * ((Ω j : ℚ) / 2) =
        (∑ i, (Ω i : ℚ) * ∑ j, (G i j : ℚ) * Ω j) / 4 := by
      simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    linarith

omit [DecidableEq κ] in
theorem nbE_transpose {G : Matrix κ κ ℤ} (hG : Gᵀ = G) (ℓ c : κ → ℤ) (d : ℤ) :
    (nbE G ℓ c d)ᵀ = nbE G ℓ c d := by
  rw [nbE, fromBlocks_transpose, transpose_add, hG]
  congr 1
  · ext a b
    simp [vecMulVec_apply]

theorem map_det_int {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    (M.map (Int.castRingHom ℚ)).det = (M.det : ℚ) := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

theorem quad_transform {ι : Type*} [Fintype ι] (A M : Matrix ι ι ℚ) (x : ι → ℚ) :
    x ⬝ᵥ ((Aᵀ * M * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (M *ᵥ (A *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem det_nbE {G : Matrix κ κ ℤ} (hG : Gᵀ = G) {Ω ℓ c : κ → ℤ} {d : ℤ} (h : ℓ ⬝ᵥ Ω = 1)
    (hc : ∀ a, 2 * c a = (G *ᵥ Ω) a - ℓ a) (hd : 4 * d = Ω ⬝ᵥ (G *ᵥ Ω) + 1) :
    (nbE G ℓ c d).det = G.det := by
  have h1 := congrArg Matrix.det (nb_gram hG hc hd)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_nbB h, map_det_int, map_det_int,
    nbG, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one] at h1
  have h2 : (G.det : ℚ) = ((nbE G ℓ c d).det : ℚ) := by rw [← h1]; ring
  exact_mod_cast h2.symm

def nbU (Ω ℓ : κ → ℤ) (v : κ ⊕ Unit → ℤ) : κ ⊕ Unit → ℤ :=
  Sum.elim (fun a => 2 * v (Sum.inl a) + Ω a * v (Sum.inr ()))
    (fun _ => -2 * ∑ a, ℓ a * v (Sum.inl a) + v (Sum.inr ()))

theorem nbU_cast (Ω ℓ : κ → ℤ) (v : κ ⊕ Unit → ℤ) :
    (fun i => (nbU Ω ℓ v i : ℚ)) = (2 : ℚ) • (nbB Ω ℓ *ᵥ fun i => (v i : ℚ)) := by
  funext i
  rcases i with a | u
  · simp [nbU, nbB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    ring
  · simp [nbU, nbB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    ring

omit [DecidableEq κ] in
theorem nbU_ne_zero {Ω ℓ : κ → ℤ} (h : ℓ ⬝ᵥ Ω = 1) {v : κ ⊕ Unit → ℤ} (hv : v ≠ 0) :
    nbU Ω ℓ v ≠ 0 := by
  intro h0
  apply hv
  have hL : -2 * ∑ a, ℓ a * v (Sum.inl a) + v (Sum.inr ()) = 0 := congrFun h0 (Sum.inr ())
  have hK : ∀ a, 2 * v (Sum.inl a) + Ω a * v (Sum.inr ()) = 0 := fun a => congrFun h0 (Sum.inl a)
  have h1 : ∑ a, ℓ a * (2 * v (Sum.inl a)) = ∑ a, ℓ a * (-(Ω a * v (Sum.inr ()))) :=
    Finset.sum_congr rfl fun a _ => by rw [show 2 * v (Sum.inl a) = -(Ω a * v (Sum.inr ())) by
      linarith [hK a]]
  have h2 : ∑ a, ℓ a * (-(Ω a * v (Sum.inr ()))) = -(ℓ ⬝ᵥ Ω) * v (Sum.inr ()) := by
    rw [dotProduct, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h3 : ∑ a, ℓ a * (2 * v (Sum.inl a)) = 2 * ∑ a, ℓ a * v (Sum.inl a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h2, h3, h] at h1
  have hu : v (Sum.inr ()) = 0 := by linarith
  funext i
  rcases i with a | u
  · have := hK a
    rw [hu, mul_zero, add_zero] at this
    simp only [Pi.zero_apply]
    linarith
  · exact hu

omit [DecidableEq κ] in
theorem nbG_pd {G : Matrix κ κ ℤ} (hpd : ∀ v : κ → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (G *ᵥ v))
    (u : κ ⊕ Unit → ℤ) (hu : u ≠ 0) : 0 < u ⬝ᵥ (nbG G *ᵥ u) := by
  have h1 : u ⬝ᵥ (nbG G *ᵥ u) = (fun a => u (Sum.inl a)) ⬝ᵥ (G *ᵥ fun a => u (Sum.inl a)) +
      u (Sum.inr ()) ^ 2 := by
    simp [nbG, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, sq]
  rw [h1]
  by_cases hk : (fun a => u (Sum.inl a)) = 0
  · have hr : u (Sum.inr ()) ≠ 0 := by
      intro hr
      apply hu
      funext i
      rcases i with a | t
      · exact congrFun hk a
      · exact hr
    rw [hk]
    simp only [Matrix.mulVec_zero, dotProduct_zero, zero_add]
    positivity
  · have := hpd _ hk
    positivity

theorem nbE_pd {G : Matrix κ κ ℤ} (hG : Gᵀ = G) (hpd : ∀ v : κ → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (G *ᵥ v))
    {Ω ℓ c : κ → ℤ} {d : ℤ} (h : ℓ ⬝ᵥ Ω = 1)
    (hc : ∀ a, 2 * c a = (G *ᵥ Ω) a - ℓ a) (hd : 4 * d = Ω ⬝ᵥ (G *ᵥ Ω) + 1)
    (v : κ ⊕ Unit → ℤ) (hv : v ≠ 0) : 0 < v ⬝ᵥ (nbE G ℓ c d *ᵥ v) := by
  have h1 := nbG_pd hpd _ (nbU_ne_zero h hv)
  have h2 : ((nbU Ω ℓ v ⬝ᵥ (nbG G *ᵥ nbU Ω ℓ v) : ℤ) : ℚ) =
      4 * ((v ⬝ᵥ (nbE G ℓ c d *ᵥ v) : ℤ) : ℚ) := by
    have e1 : ∀ (M : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℤ) (x : κ ⊕ Unit → ℤ),
        ((x ⬝ᵥ (M *ᵥ x) : ℤ) : ℚ) = (fun i => (x i : ℚ)) ⬝ᵥ
          (M.map (Int.castRingHom ℚ) *ᵥ fun i => (x i : ℚ)) := by
      intro M x
      simp [dotProduct, Matrix.mulVec]
    rw [e1, e1, ← nb_gram hG hc hd, quad_transform, nbU_cast, mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h3 : (0 : ℚ) < 4 * ((v ⬝ᵥ (nbE G ℓ c d *ᵥ v) : ℤ) : ℚ) := by
    rw [← h2]
    exact_mod_cast h1
  have h4 : (0 : ℚ) < ((v ⬝ᵥ (nbE G ℓ c d *ᵥ v) : ℤ) : ℚ) := by linarith
  exact_mod_cast h4

def nbC (Ω ℓ : κ → ℤ) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℤ :=
  fromBlocks (of fun a b => 2 * (if a = b then 1 else 0) - Ω a * ℓ b) (of fun a _ => -Ω a)
    (of fun _ b => 2 * ℓ b) (of fun _ _ => 2)

def nbR (R : Matrix κ κ ℤ) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℤ := fromBlocks R 0 0 (of fun _ _ => 7)

theorem nbC_map (Ω ℓ : κ → ℤ) : (nbC Ω ℓ).map (Int.castRingHom ℚ) = (2 : ℚ) • nbBinv Ω ℓ := by
  rw [nbC, nbBinv, fromBlocks_map, fromBlocks_smul]
  congr 1 <;> ext a b <;> simp [Matrix.one_apply] <;> (try split_ifs) <;> ring

theorem nbG_mul_nbR {G R : Matrix κ κ ℤ} (hGR : G * R = (7 : ℤ) • 1) :
    nbG G * nbR R = (7 : ℤ) • 1 := by
  have hab : ∀ a b, (G * R) a b = 7 * (if a = b then 1 else 0) := by
    intro a b
    rw [hGR]
    simp [Matrix.one_apply]
  ext i j
  rcases i with a | u <;> rcases j with b | v
  · have := hab a b
    simp only [Matrix.mul_apply] at this
    simp [nbG, nbR, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, this]
  · simp [nbG, nbR, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [nbG, nbR, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [nbG, nbR, Matrix.mul_apply, Fintype.sum_sum_type]

theorem map_seven_smul {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ((7 : ℤ) • (1 : Matrix ι ι ℤ)).map (Int.castRingHom ℚ) = (7 : ℚ) • 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem rat_int_of_coprime {x : ℚ} {k : ℕ} {a b : ℤ} (ha : 4 * x = a) (hb : 7 ^ k * x = b) :
    ∃ z : ℤ, x = z := by
  have hc : IsCoprime (4 : ℤ) (7 ^ k) :=
    IsCoprime.pow_right (by norm_num [Int.isCoprime_iff_gcd_eq_one])
  obtain ⟨α, β, hαβ⟩ := hc
  refine ⟨α * a + β * b, ?_⟩
  have h1 : ((α * 4 + β * 7 ^ k : ℤ) : ℚ) = 1 := by rw [hαβ]; rfl
  push_cast at h1 ⊢
  rw [← ha, ← hb]
  linear_combination (-x) * h1

theorem nbE_seven {G R : Matrix κ κ ℤ} (hG : Gᵀ = G) (hGR : G * R = (7 : ℤ) • 1) {k : ℕ} {D : ℤ}
    (hD : G.det * D = 7 ^ k) {Ω ℓ c : κ → ℤ} {d : ℤ} (h : ℓ ⬝ᵥ Ω = 1)
    (hc : ∀ a, 2 * c a = (G *ᵥ Ω) a - ℓ a) (hd : 4 * d = Ω ⬝ᵥ (G *ᵥ Ω) + 1) :
    ∃ RE : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℤ, nbE G ℓ c d * RE = (7 : ℤ) • 1 := by
  classical
  set f := Int.castRingHom ℚ
  set E := nbE G ℓ c d with hE
  set X := nbBinv Ω ℓ * (nbR R).map f * (nbBinv Ω ℓ)ᵀ with hX
  have hBB : nbB Ω ℓ * nbBinv Ω ℓ = 1 := nbB_mul_inv h
  have hBB' : nbBinv Ω ℓ * nbB Ω ℓ = 1 := mul_eq_one_comm.mp hBB
  have hGRq : (nbG G).map f * (nbR R).map f = (7 : ℚ) • 1 := by
    rw [← Matrix.map_mul, nbG_mul_nbR hGR, map_seven_smul]
  have hEX : E.map f * X = (7 : ℚ) • 1 := by
    rw [hE, ← nb_gram hG hc hd, hX]
    calc (nbB Ω ℓ)ᵀ * (nbG G).map f * nbB Ω ℓ * (nbBinv Ω ℓ * (nbR R).map f * (nbBinv Ω ℓ)ᵀ)
        = (nbB Ω ℓ)ᵀ * (nbG G).map f * (nbB Ω ℓ * nbBinv Ω ℓ) * (nbR R).map f *
            (nbBinv Ω ℓ)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (nbB Ω ℓ)ᵀ * ((nbG G).map f * (nbR R).map f) * (nbBinv Ω ℓ)ᵀ := by
          rw [hBB, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (7 : ℚ) • ((nbBinv Ω ℓ * nbB Ω ℓ)ᵀ) := by
          rw [hGRq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.transpose_mul]
      _ = (7 : ℚ) • 1 := by rw [hBB', Matrix.transpose_one]
  have h4 : ∀ i j, (4 : ℚ) * X i j = (((nbC Ω ℓ) * nbR R * (nbC Ω ℓ)ᵀ) i j : ℤ) := by
    intro i j
    have h1 : ((nbC Ω ℓ * nbR R * (nbC Ω ℓ)ᵀ).map f) = (4 : ℚ) • X := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, nbC_map, hX,
        Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      norm_num
    have := congrFun (congrFun h1 i) j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [← this]
    rfl
  have hdet : ∀ i j, (G.det : ℚ) * X i j = ((7 * E.adjugate i j : ℤ) : ℚ) := by
    intro i j
    have h1 : (E.map f).adjugate * (E.map f * X) = (E.map f).adjugate * ((7 : ℚ) • 1) := by
      rw [hEX]
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one] at h1
    have h2 := congrFun (congrFun h1 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at h2
    have h3 : (E.map f).det = (G.det : ℚ) := by
      rw [map_det_int, hE, det_nbE hG h hc hd]
    have h5 : (E.map f).adjugate i j = (E.adjugate i j : ℚ) := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
      rfl
    rw [h3, h5] at h2
    rw [h2]
    push_cast
    ring
  have hint : ∀ i j, ∃ z : ℤ, X i j = z := by
    intro i j
    refine rat_int_of_coprime (k := k) (h4 i j) (b := D * (7 * E.adjugate i j)) ?_
    have h1 : (7 : ℚ) ^ k = (G.det : ℚ) * (D : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) hD
      rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at this
      exact this.symm
    rw [h1, mul_comm (G.det : ℚ), mul_assoc, hdet i j]
    push_cast
    ring
  choose z hz using hint
  refine ⟨Matrix.of z, ?_⟩
  have h1 : (E * Matrix.of z).map f = ((7 : ℤ) • (1 : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℤ)).map f := by
    rw [Matrix.map_mul, map_seven_smul, ← hEX]
    congr 1
    ext i j
    simp [hz, f]
  ext i j
  have := congrFun (congrFun h1 i) j
  simp only [Matrix.map_apply] at this
  exact Int.cast_injective (α := ℚ) this

end Neighbor

section Reindex

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

theorem sevenData_reindex (e : ι ≃ Fin m) {E RE : Matrix ι ι ℤ} (hs : Eᵀ = E) (hdet : E.det ≠ 0)
    (hdiag : ∀ i, (2 : ℤ) ∣ E i i) (hpd : ∀ v : ι → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (E *ᵥ v))
    (hmul : E * RE = (7 : ℤ) • 1) : SevenData (reindex e e E) (reindex e e RE) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [transpose_reindex, hs]
  · rwa [det_reindex_self]
  · intro i
    exact hdiag _
  · intro v hv
    have h1 : reindex e e E *ᵥ v = (E *ᵥ (v ∘ e)) ∘ e.symm := by
      rw [reindex_apply, submatrix_mulVec_equiv]
      rfl
    rw [h1, dotProduct_comp_equiv_symm]
    refine hpd _ fun h0 => hv ?_
    funext i
    have := congrFun h0 (e.symm i)
    simpa using this
  · rw [reindex_apply, reindex_apply, submatrix_mul_equiv, hmul]
    ext i j
    simp only [submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      e.symm.injective.eq_iff]

end Reindex

section Specialize

variable {n : ℕ}

def nbG₀ (Q : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n ⊕ Fin 5) (Fin n ⊕ Fin 5) ℤ :=
  fromBlocks Q 0 0 1

theorem nbG₀_pd {Q : Matrix (Fin n) (Fin n) ℤ} (hpd : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v))
    (v : Fin n ⊕ Fin 5 → ℤ) (hv : v ≠ 0) : 0 < v ⬝ᵥ (nbG₀ Q *ᵥ v) := by
  have h1 : v ⬝ᵥ (nbG₀ Q *ᵥ v) = (fun a => v (Sum.inl a)) ⬝ᵥ (Q *ᵥ fun a => v (Sum.inl a)) +
      ∑ j, v (Sum.inr j) ^ 2 := by
    simp [nbG₀, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, sq, Matrix.one_apply]
  rw [h1]
  by_cases hk : (fun a => v (Sum.inl a)) = 0
  · obtain ⟨j, hj⟩ : ∃ j, v (Sum.inr j) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hv
      funext i
      rcases i with a | t
      · exact congrFun hk a
      · exact hcon t
    rw [hk]
    simp only [Matrix.mulVec_zero, dotProduct_zero, zero_add]
    have : 0 < v (Sum.inr j) ^ 2 := by positivity
    exact lt_of_lt_of_le this (Finset.single_le_sum (fun i _ => sq_nonneg (v (Sum.inr i)))
      (Finset.mem_univ j))
  · have := hpd _ hk
    have : 0 ≤ ∑ j, v (Sum.inr j) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith

theorem nbG₀_mul {Q R : Matrix (Fin n) (Fin n) ℤ} (hQR : Q * R = (7 : ℤ) • 1) :
    nbG₀ Q * fromBlocks R 0 0 ((7 : ℤ) • 1) = (7 : ℤ) • 1 := by
  rw [nbG₀, fromBlocks_multiply, hQR, ← fromBlocks_one, fromBlocks_smul]
  simp

theorem even_neighbor {Q R : Matrix (Fin n) (Fin n) ℤ} {ω : Fin n → ℤ} {m : ℤ} (h : SevenForm Q R)
    (hchar : ∀ x, (2 : ℤ) ∣ x ⬝ᵥ (Q *ᵥ x) - ω ⬝ᵥ (Q *ᵥ x))
    (hN : ω ⬝ᵥ (Q *ᵥ ω) = 8 * m + 2) :
    ∃ E RE : Matrix (Fin (n + 6)) (Fin (n + 6)) ℤ, SevenData E RE ∧ E.det = Q.det := by
  classical
  have hQs : ∀ a b, Q a b = Q b a := fun a b => by
    have := congrFun (congrFun h.symm b) a
    simpa using this
  set G := nbG₀ Q with hG
  set Ω : Fin n ⊕ Fin 5 → ℤ := Sum.elim ω fun _ => 1 with hΩ
  set ℓ : Fin n ⊕ Fin 5 → ℤ := Sum.elim (Q *ᵥ ω) fun j => if j = 0 then -8 * m - 5 else 1 with hℓ
  set c : Fin n ⊕ Fin 5 → ℤ := Sum.elim 0 fun j => if j = 0 then 4 * m + 3 else 0 with hc
  have hGs : Gᵀ = G := by
    rw [hG, nbG₀, fromBlocks_transpose, h.symm, transpose_one]
    simp only [transpose_zero]
  have hGΩ : G *ᵥ Ω = Sum.elim (Q *ᵥ ω) fun _ => 1 := by
    funext i
    rcases i with a | j
    · simp [hG, hΩ, nbG₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [hG, hΩ, nbG₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have hQω : (Q *ᵥ ω) ⬝ᵥ ω = 8 * m + 2 := by rw [dotProduct_comm, hN]
  have hℓΩ : ℓ ⬝ᵥ Ω = 1 := by
    simp only [hℓ, hΩ, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_one,
      Fin.sum_univ_five]
    rw [show ∑ x, (Q *ᵥ ω) x * ω x = (Q *ᵥ ω) ⬝ᵥ ω from rfl, hQω]
    simp
    ring
  have hcl : ∀ a, 2 * c a = (G *ᵥ Ω) a - ℓ a := by
    intro a
    rw [hGΩ]
    rcases a with a | j
    · simp [hc, hℓ]
    · by_cases hj : j = 0
      · simp [hc, hℓ, hj]
        ring
      · simp [hc, hℓ, hj]
  have hd : 4 * (2 * m + 2) = Ω ⬝ᵥ (G *ᵥ Ω) + 1 := by
    rw [hGΩ]
    simp only [hΩ, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_one,
      Fin.sum_univ_five]
    rw [show ∑ x, ω x * (Q *ᵥ ω) x = ω ⬝ᵥ (Q *ᵥ ω) from rfl, hN]
    ring
  set E := nbE G ℓ c (2 * m + 2) with hE
  have hdetG : G.det = Q.det := by
    rw [hG, nbG₀, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hD : G.det * R.det = 7 ^ n := by rw [hdetG, h.det_mul]
  obtain ⟨RE, hRE⟩ := nbE_seven hGs (nbG₀_mul h.mul) hD hℓΩ hcl hd
  have hdetE : E.det = Q.det := by rw [hE, det_nbE hGs hℓΩ hcl hd, hdetG]
  have hdiag : ∀ i, (2 : ℤ) ∣ E i i := by
    intro i
    rcases i with (a | j) | u
    · obtain ⟨t, ht⟩ := hchar (Pi.single a 1)
      have h1 : (Pi.single a 1 : Fin n → ℤ) ⬝ᵥ (Q *ᵥ Pi.single a 1) = Q a a := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have h2 : ω ⬝ᵥ (Q *ᵥ Pi.single a 1) = (Q *ᵥ ω) a := by
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun k _ => by rw [hQs k a, mul_comm]
      rw [h1, h2] at ht
      obtain ⟨r, hr | hr⟩ := Int.even_or_odd' ((Q *ᵥ ω) a)
      · refine ⟨t + r + 2 * r ^ 2, ?_⟩
        simp only [hE, nbE, hG, nbG₀, hℓ, fromBlocks_apply₁₁, Matrix.add_apply, vecMulVec_apply,
          Sum.elim_inl, fromBlocks_apply₁₁]
        rw [hr]
        rw [hr] at ht
        linarith
      · refine ⟨t + r + 1 + 2 * r ^ 2 + 2 * r, ?_⟩
        simp only [hE, nbE, hG, nbG₀, hℓ, fromBlocks_apply₁₁, Matrix.add_apply, vecMulVec_apply,
          Sum.elim_inl, fromBlocks_apply₁₁]
        rw [hr]
        rw [hr] at ht
        nlinarith
    · by_cases hj : j = 0
      · refine ⟨32 * m ^ 2 + 40 * m + 13, ?_⟩
        simp [hE, nbE, hG, nbG₀, hℓ, hj, vecMulVec_apply]
        ring
      · refine ⟨1, ?_⟩
        simp [hE, nbE, hG, nbG₀, hℓ, hj, vecMulVec_apply]
    · exact ⟨m + 1, by simp [hE, nbE]; ring⟩
  have hcard : Fintype.card ((Fin n ⊕ Fin 5) ⊕ Unit) = n + 6 := by simp
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨reindex e e E, reindex e e RE, ?_, ?_⟩
  · refine sevenData_reindex e (nbE_transpose hGs ℓ c _) ?_ hdiag
      (nbE_pd hGs (nbG₀_pd h.pd) hℓΩ hcl hd) hRE
    rw [hdetE]
    exact h.det_ne
  · rw [det_reindex_self, hdetE]

end Specialize

end Conway99
