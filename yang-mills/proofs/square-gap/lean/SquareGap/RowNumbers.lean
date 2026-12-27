module

public import SquareGap.RowCheck

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset

namespace Results.YMSquareBound

namespace Row

section Reals

lemma chain_cost {R W a b dj dk dl djk djl dkl x yj yk yl u z : ℝ} (R0 : 0 ≤ R) (W0 : 0 ≤ W)
    (yj0 : 0 ≤ yj) (yk0 : 0 ≤ yk) (yl0 : 0 ≤ yl) (hj : yj ≤ dj * x) (hk : yk ≤ dk * x) (hl : yl ≤ dl * x)
    (jk : 0 ≤ djk) (jl : 0 ≤ djl) (kl : 0 ≤ dkl) (hU : u ≤ yl ^ 2 + (a ^ 2 + b ^ 2) * x ^ 2)
    (hZ : z ≤ u - (yj ^ 2 + yk ^ 2 + yl ^ 2) + 2 * (djk * (yj * yk) + djl * (yj * yl) + dkl * (yk * yl))) :
    R * u + W * z ≤ ((R + W) * (a ^ 2 + b ^ 2) + R * dl ^ 2 + 2 * (W * (djk * (dj * dk) + djl * (dj * dl) + dkl * (dk * dl)))) *
      x ^ 2 - W * yj ^ 2 - W * yk ^ 2 := by
  have mix : ∀ {c p q s t : ℝ}, 0 ≤ c → 0 ≤ p → 0 ≤ q → p ≤ s * x → q ≤ t * x → c * (p * q) ≤ c * (s * t) * x ^ 2 :=
    fun {c p q s t} c0 p0 q0 hp hq => by
      calc c * (p * q) ≤ c * ((s * x) * (t * x)) := mul_le_mul_of_nonneg_left (mul_le_mul hp hq q0 (p0.trans hp)) c0
        _ = _ := by ring
  have t1 := mix jk yj0 yk0 hj hk
  have t2 := mix jl yj0 yl0 hj hl
  have t3 := mix kl yk0 yl0 hk hl
  have t4 : yl ^ 2 ≤ dl ^ 2 * x ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ yl0 hl 2
  have h1 := mul_le_mul_of_nonneg_left (hU.trans (add_le_add_left t4 _)) R0
  have h2 : z ≤ (a ^ 2 + b ^ 2) * x ^ 2 - yj ^ 2 - yk ^ 2 +
      2 * (djk * (dj * dk) + djl * (dj * dl) + dkl * (dk * dl)) * x ^ 2 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 W0
  linarith

lemma pair_cost {φ b dj dk dl dkl b' d' x yj yk yl α : ℝ} (φ0 : 0 ≤ φ) (yj0 : 0 ≤ yj) (yk0 : 0 ≤ yk)
    (yl0 : 0 ≤ yl) (hj : yj ≤ dj * x) (hk : yk ≤ dk * x) (hl : yl ≤ dl * x) (kl : 0 ≤ dkl)
    (h : α ≤ 21 / 20 * (b ^ 2 * x ^ 2 - yk ^ 2 + 2 * (dkl * (yk * yl))) + 21 * ((b' ^ 2 + d' ^ 2) * yj ^ 2)) :
    φ * α ≤ φ * (21 / 20 * (b ^ 2 + 2 * (dkl * (dk * dl))) + 21 * ((b' ^ 2 + d' ^ 2) * dj ^ 2)) * x ^ 2 -
      21 / 20 * φ * yk ^ 2 := by
  have t1 : dkl * (yk * yl) ≤ dkl * (dk * dl) * x ^ 2 := by
    calc dkl * (yk * yl) ≤ dkl * ((dk * x) * (dl * x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hk hl yl0 (yk0.trans hk)) kl
      _ = _ := by ring
  have t2 : (b' ^ 2 + d' ^ 2) * yj ^ 2 ≤ (b' ^ 2 + d' ^ 2) * (dj ^ 2 * x ^ 2) := by
    rw [← mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yj0 hj 2) (by positivity)
  have h1 : α ≤ (21 / 20 * (b ^ 2 + 2 * (dkl * (dk * dl))) + 21 * ((b' ^ 2 + d' ^ 2) * dj ^ 2)) * x ^ 2 - 21 / 20 * yk ^ 2 := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 φ0
  linarith

lemma last_of (i j k l : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    last i k l = j := by
  obtain ⟨-, -, -, all⟩ := last_spec i k l ik il kl
  rcases all j with h | h | h | h
  exacts [absurd h ij.symm, absurd h jk, absurd h jl, h.symm]

lemma others_sum {f : Fin 4 → ℝ} {i j k l : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (kl : k ≠ l) : ∑ m ∈ univ.erase i, f m = f j + f k + f l := by
  rw [Layers.erase_three ij ik il jk jl kl, sum_insert (by simp [jk, jl]), sum_insert (by simp [kl]), sum_singleton,
    add_assoc]

def chainReal (a d : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → Fin 4 → Fin 4 → ℝ) (R W : ℝ) (i j k l : Fin 4) : ℝ :=
  (R + W) * (a i j ^ 2 + b i k j ^ 2) + R * d i l ^ 2 +
    2 * (W * (d j k * (d i j * d i k) + d j l * (d i j * d i l) + d k l * (d i k * d i l)))

def pairReal (d : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → Fin 4 → Fin 4 → ℝ) (φ : ℝ) (i j k l : Fin 4) : ℝ :=
  φ * (21 / 20 * (b i k j ^ 2 + 2 * (d k l * (d i k * d i l))) + 21 * ((b j k i ^ 2 + d j l ^ 2) * d i j ^ 2))

lemma cost_row {a d : Fin 4 → Fin 4 → ℝ} {b : Fin 4 → Fin 4 → Fin 4 → ℝ} {R W : ℝ} {φ : Fin 4 → ℝ}
    (d0 : ∀ i j, 0 ≤ d i j) (R0 : 0 ≤ R) (W0 : 0 ≤ W) {i j k l kj lj kk lk kl ll : Fin 4} (φ0 : ∀ m, i ≠ m → 0 ≤ φ m)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl' : k ≠ l)
    (oj : kj = k ∧ lj = l ∨ kj = l ∧ lj = k) (ok : kk = j ∧ lk = l ∨ kk = l ∧ lk = j)
    (ol : kl = j ∧ ll = k ∨ kl = k ∧ ll = j) {K : ℝ} {Y : Fin 4 → ℝ}
    (hK : K = chainReal a d b R W i j k l +
      (pairReal d b (φ j) i j kj lj + pairReal d b (φ k) i k kk lk + pairReal d b (φ l) i l kl ll))
    (hY : ∀ y : Fin 4 → ℝ, ∑ m ∈ univ.erase i, Y m * y m ^ 2 = W * (y j ^ 2 + y k ^ 2) +
      21 / 20 * (φ j * y kj ^ 2 + φ k * y kk ^ 2 + φ l * y kl ^ 2)) :
    Layers.Cost a d (fun i j l => b i j (last i j l)) R W φ i K Y := by
  intro x u z y α _ y0 yd hU hZ hP
  have c := chain_cost R0 W0 (y0 j) (y0 k) (y0 l) (yd j ij.symm) (yd k ik.symm) (yd l il.symm)
    (d0 j k) (d0 j l) (d0 k l) (hU j k l ij ik il jk jl kl') (hZ j k l ij ik il jk jl kl')
  simp only [last_of i j k l ij ik il jk jl kl'] at c
  have one : ∀ {p q s : Fin 4}, i ≠ p → i ≠ q → i ≠ s → p ≠ q → p ≠ s → q ≠ s → φ p * α p ≤
      pairReal d b (φ p) i p q s * x ^ 2 - 21 / 20 * φ p * y q ^ 2 := fun {p q s} h1 h2 h3 h4 h5 h6 => by
    have base := hP p q s h1 h2 h3 h4 h5 h6
    simp only [last_of i p q s h1 h2 h3 h4 h5 h6, last_of p i q s h1.symm h4 h5 h2 h3 h6] at base
    exact pair_cost (φ0 p h1) (y0 p) (y0 q) (y0 s) (yd p h1.symm) (yd q h2.symm) (yd s h3.symm) (d0 q s) base
  have pj : φ j * α j ≤ pairReal d b (φ j) i j kj lj * x ^ 2 - 21 / 20 * φ j * y kj ^ 2 := by
    rcases oj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact one ij ik il jk jl kl'
    · exact one ij il ik jl jk kl'.symm
  have pk : φ k * α k ≤ pairReal d b (φ k) i k kk lk * x ^ 2 - 21 / 20 * φ k * y kk ^ 2 := by
    rcases ok with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact one ik ij il jk.symm kl' jl
    · exact one ik il ij kl' jk.symm jl.symm
  have pl : φ l * α l ≤ pairReal d b (φ l) i l kl ll * x ^ 2 - 21 / 20 * φ l * y kl ^ 2 := by
    rcases ol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact one il ij ik jl.symm kl'.symm jk
    · exact one il ik ij kl'.symm jl.symm jk.symm
  have c' : R * u + W * z ≤ chainReal a d b R W i j k l * x ^ 2 - W * y j ^ 2 - W * y k ^ 2 := c
  rw [others_sum ij ik il jk jl kl', hY, hK]
  linarith

lemma four_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

lemma erase_sum {f : Fin 4 → ℝ} : (∑ j ∈ univ.erase (0 : Fin 4), f j = f 1 + f 2 + f 3) ∧
    (∑ j ∈ univ.erase (1 : Fin 4), f j = f 0 + f 2 + f 3) ∧ (∑ j ∈ univ.erase (2 : Fin 4), f j = f 0 + f 1 + f 3) ∧
    ∑ j ∈ univ.erase (3 : Fin 4), f j = f 0 + f 1 + f 2 :=
  ⟨others_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    others_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    others_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    others_sum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end Reals

section Sound

variable {A D : Fin 4 → Fin 4 → ℕ} {B : Fin 4 → Fin 4 → Fin 4 → ℕ} {w : Fin 4 → ℕ} {g : ℕ}

lemma le_peak₂ (symm : ∀ i j, A i j = A j i) (i j : Fin 4) (h : i ≠ j) : A i j ≤ peak₂ A := by
  have key : ∀ i j : Fin 4, i < j → A i j ≤ peak₂ A := fun i j hij => by
    unfold peak₂
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (simp only [le_max_iff]; simp)
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact key i j h1
  · rw [symm]; exact key j i h1

lemma le_peak₃ (symm : ∀ i j k, B i j k = B j i k) (i j k : Fin 4) (h1 : i ≠ j) (h2 : k ≠ i) (h3 : k ≠ j) :
    B i j k ≤ peak₃ B := by
  have key : ∀ i j k : Fin 4, i < j → k ≠ i → k ≠ j → B i j k ≤ peak₃ B := fun i j k hij h2 h3 => by
    unfold peak₃
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | (fin_cases k <;> first
          | exact absurd rfl h2
          | exact absurd rfl h3
          | (simp only [le_max_iff]; simp))
  rcases lt_or_gt_of_ne h1 with h | h
  · exact key i j k h h2 h3
  · rw [symm]; exact key j i k h h3 h2

lemma tilt_le {r : ℕ} {G : Fin 4 → Fin 4 → ℕ} (i j : Fin 4) : G i j * tilt D g r G i j ≤ 10 * N * (g * r) := by
  unfold tilt; split_ifs with h
  · exact h
  · simp

theorem numbers_of {A D : Fin 4 → Fin 4 → ℕ} {B : Fin 4 → Fin 4 → Fin 4 → ℕ} {w W E K t v : Fin 4 → ℕ}
    {L G M C : Fin 4 → Fin 4 → ℕ} {g r pa pb : ℕ} (wN : ∀ i, w i ≤ N) (sA : ∀ i j, A i j = A j i)
    (sD : ∀ i j, D i j = D j i) (hpa : ∀ i j, i ≠ j → A i j ≤ pa) (hpb : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → B i j k ≤ pb)
    (paN : pa ≤ N) (r0 : 0 < r) (hr : r + (g * N + 2 * N ^ 2 + 2 * pa * N + 2 * pb * N) =
      (w 0 + w 1 + w 2 + w 3) * N + 2 * pa * pb)
    (hW : W = heavy A w) (hL : ∀ i j, i ≠ j → L i j = light A w i j) (hG : G = gain W L) (hM : M = tilt D g r G)
    (hC : ∀ i j, i ≠ j → C i j = pull D g r G M i j)
    (hE : E = bill A D B w r W L) (hK : K = load g r G M E) (ht : t = top w r) (v0 : ∀ i, 0 < v i)
    (fit : ∀ i, flow C v i + K i * v i ≤ t i * v i) :
    ∃ (a b r : ℝ) (K v : Fin 4 → ℝ) (Y μ : Fin 4 → Fin 4 → ℝ),
      Layers.Numbers (fun i j => (A i j : ℝ) / N) (fun i j => (D i j : ℝ) / N) (fun i j l => (B i j (last i j l) : ℝ) / N)
        a b r (g / N) (fun i => (w i : ℝ) / N) K v Y μ := by
  have n0 := N_pos
  have n1 : (N : ℝ) ≠ 0 := n0.ne'
  have ale : ∀ i j, i ≠ j → A i j ≤ N := fun i j hij => (hpa i j hij).trans paN
  have mle : ∀ i j, G i j * M i j ≤ 10 * N * (g * r) := fun i j => by rw [hM]; exact tilt_le i j
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (N : ℝ) := ⟨_, rfl⟩
  rw [← hn] at n0 n1 ⊢
  obtain ⟨a, ha⟩ : ∃ a : Fin 4 → Fin 4 → ℝ, a = fun i j => (A i j : ℝ) / n := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin 4 → Fin 4 → ℝ, d = fun i j => (D i j : ℝ) / n := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → Fin 4 → Fin 4 → ℝ, b = fun i j k => (B i j k : ℝ) / n := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : Fin 4 → ℝ, ω = fun i => (w i : ℝ) / n := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (r : ℝ) / n ^ 2 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (g : ℝ) / n := ⟨_, rfl⟩
  obtain ⟨Kr, hKr⟩ : ∃ Kr : Fin 4 → ℝ, Kr = fun i => (E i : ℝ) / (20 * n ^ 7) := ⟨_, rfl⟩
  obtain ⟨Yr, hYr⟩ : ∃ Yr : Fin 4 → Fin 4 → ℝ, Yr = fun i j => (G i j : ℝ) / (20 * n ^ 3) := ⟨_, rfl⟩
  obtain ⟨μr, hμr⟩ : ∃ μr : Fin 4 → Fin 4 → ℝ, μr = fun i j => (M i j : ℝ) / n := ⟨_, rfl⟩
  have eA : ∀ i j, (A i j : ℝ) = n * a i j := fun i j => by rw [ha]; field_simp
  have eD : ∀ i j, (D i j : ℝ) = n * d i j := fun i j => by rw [hd]; field_simp
  have eB : ∀ i j k, (B i j k : ℝ) = n * b i j k := fun i j k => by rw [hb]; field_simp
  have ew : ∀ i, (w i : ℝ) = n * ω i := fun i => by rw [hω]; field_simp
  have er : (r : ℝ) = n ^ 2 * ρ := by rw [hρ]; field_simp
  have eg : (g : ℝ) = n * γ := by rw [hγ]; field_simp
  have eE : ∀ i, (E i : ℝ) = 20 * n ^ 7 * Kr i := fun i => by rw [hKr]; field_simp
  have eG : ∀ i j, (G i j : ℝ) = 20 * n ^ 3 * Yr i j := fun i j => by rw [hYr]; field_simp
  have eM : ∀ i j, (M i j : ℝ) = n * μr i j := fun i j => by rw [hμr]; field_simp
  have a0 : ∀ i j, 0 ≤ a i j := fun i j => by rw [ha]; positivity
  have d0 : ∀ i j, 0 ≤ d i j := fun i j => by rw [hd]; positivity
  have ω0 : ∀ i, 0 ≤ ω i := fun i => by rw [hω]; positivity
  have ρ0 : 0 < ρ := by rw [hρ]; exact div_pos (Nat.cast_pos.mpr r0) (by positivity)
  obtain ⟨Wr, hWr⟩ : ∃ Wr : Fin 4 → ℝ, Wr = fun i => ω i ^ 2 + ∑ j ∈ univ.erase i, ω i * ω j * a i j := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ Lr : Fin 4 → Fin 4 → ℝ, Lr = fun i j => ω i * ω j * (1 - a i j) := ⟨_, rfl⟩
  have eW : ∀ i, (W i : ℝ) = n ^ 3 * Wr i := by
    obtain ⟨h0, h1, h2, h3⟩ := heavy_eq (A := A) (w := w)
    have one : ∀ {i j k l : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → heavy A w i = heavy' A w i j k l →
        (W i : ℝ) = n ^ 3 * Wr i := fun {i j k l} ij ik il jk jl kl h => by
      rw [hW, h, hWr]
      beta_reduce
      rw [others_sum ij ik il jk jl kl]
      unfold heavy'
      push_cast
      rw [← hn]; simp only [eA, ew]; ring
    intro i
    obtain rfl | rfl | rfl | rfl := four_cases i
    exacts [one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0,
      one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1,
      one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2,
      one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3]
  have eL : ∀ i j, i ≠ j → (L i j : ℝ) = n ^ 3 * Lr i j := fun i j hij => by
    rw [hL i j hij, hLr]
    unfold light
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (ale i j hij), ← hn, eA, ew, ew]; ring
  have W0 : ∀ i, 0 ≤ Wr i := fun i => by
    rw [hWr]; exact add_nonneg (sq_nonneg _) (sum_nonneg fun j _ => mul_nonneg (mul_nonneg (ω0 i) (ω0 j)) (a0 i j))
  have a1 : ∀ i j, i ≠ j → a i j ≤ 1 := fun i j hij => by
    rw [ha]; exact (div_le_one n0).mpr (by rw [hn]; exact Nat.cast_le.mpr (ale i j hij))
  have L0 : ∀ i j, i ≠ j → 0 ≤ Lr i j := fun i j hij => by
    rw [hLr]; exact mul_nonneg (mul_nonneg (ω0 i) (ω0 j)) (by linarith [a1 i j hij])
  have cost : ∀ (i j k l kj lj kk lk kl ll : Fin 4), i ≠ j → i ≠ k → i ≠ l →
      E i = chain A D B w r W i j k l + (pair D B L i j kj lj + pair D B L i k kk lk + pair D B L i l kl ll) →
      Kr i = chainReal a d b (ρ * ω i) (Wr i) i j k l +
        (pairReal d b (Lr i j) i j kj lj + pairReal d b (Lr i k) i k kk lk + pairReal d b (Lr i l) i l kl ll) := by
    intro i j k l kj lj kk lk kl ll ij ik il hE
    have h1 := eE i
    rw [hE] at h1
    unfold chain pair at h1
    push_cast at h1
    rw [← hn] at h1
    simp only [eA, eB, eD, ew, er, eW, eL i j ij, eL i k ik, eL i l il] at h1
    refine mul_left_cancel₀ (by positivity : 20 * n ^ 7 ≠ 0) (h1.symm.trans ?_)
    unfold chainReal pairReal
    ring
  have eC : ∀ i j, i ≠ j → (C i j : ℝ) = 20 * n ^ 5 * ((γ * ρ - Yr i j * μr i j - Yr j i * μr j i) * d i j) := fun i j hij => by
    have h3 : G i j * M i j + G j i * M j i ≤ 20 * N * (g * r) := by
      calc _ ≤ 10 * N * (g * r) + 10 * N * (g * r) := add_le_add (mle i j) (mle j i)
        _ = _ := by ring
    rw [hC i j hij]
    unfold pull
    rw [Nat.cast_mul, Nat.cast_sub h3]
    push_cast
    rw [← hn]
    simp only [eD, eG, eM, er, eg]
    ring
  have et : ∀ i, (t i : ℝ) = 20 * n ^ 7 * (ρ * ω i) := fun i => by
    rw [ht]; unfold top
    push_cast
    rw [← hn]; simp only [er, ew]; ring
  have row : ∀ {i j k l : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      load g r G M E i = 20 * N ^ 4 * (r * g) + E i + extra G M i j k l → flow C v i = flow' C v i j k l →
      ∑ j ∈ univ.erase i, (γ * ρ - Yr i j * μr i j - Yr j i * μr j i) * d i j * (v j : ℝ) ≤
        (ρ * (ω i - γ) - Kr i - ∑ j ∈ univ.erase i, Yr j i * μr j i ^ 2) * (v i : ℝ) := by
    intro i j k l ij ik il jk jl kl hKi hF
    have hle := fit i
    rw [hF, hK, hKi] at hle
    have cast := (Nat.cast_le (α := ℝ)).mpr hle
    unfold flow' extra at cast
    push_cast at cast
    rw [← hn, et] at cast
    simp only [eC i j ij, eC i k ik, eC i l il, eE, eG, eM, er, eg] at cast
    rw [others_sum ij ik il jk jl kl, others_sum ij ik il jk jl kl]
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 20 * n ^ 7)
    linarith
  refine ⟨(pa : ℝ) / n, (pb : ℝ) / n, ρ, Kr, fun i => (v i : ℝ), Yr, μr, ?_⟩
  rw [← ha, ← hd, ← hγ, ← hω]
  refine
    { A1 := (div_le_one n0).mpr (by rw [hn]; exact Nat.cast_le.mpr paN)
      a_le := fun i j hij => by rw [ha]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hpa i j hij)) n0.le
      b_le := fun i j l h1 h2 h3 => by
        obtain ⟨h4, h5, -, -⟩ := last_spec i j l h1 h2 h3
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hpb i j _ h1 h4 h5)) n0.le
      w0 := ω0
      w1 := fun i => by rw [hω]; exact (div_le_one n0).mpr (by rw [hn]; exact Nat.cast_le.mpr (wN i))
      r0 := ρ0
      room := by
        have cast := congrArg (Nat.cast (R := ℝ)) hr
        push_cast at cast
        rw [← hn] at cast
        simp only [ew, er, eg] at cast
        rw [Fin.sum_univ_four]
        obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (pa : ℝ) / n := ⟨_, rfl⟩
        obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (pb : ℝ) / n := ⟨_, rfl⟩
        have e1 : (pa : ℝ) = n * p := by rw [hp]; field_simp
        have e2 : (pb : ℝ) = n * q := by rw [hq]; field_simp
        rw [e1, e2] at cast
        rw [← hp, ← hq]
        refine le_of_mul_le_mul_left ?_ (by positivity : 0 < n ^ 2)
        linarith
      cost := fun i => ?_
      Y0 := fun i j => by rw [hYr]; positivity
      slope := fun i j _ => by
        have h1 := (Nat.cast_le (α := ℝ)).mpr (mle i j)
        push_cast at h1
        rw [← hn, eG, eM, eg, er] at h1
        refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 10 * n ^ 4)
        linarith
      v0 := fun i => Nat.cast_pos.mpr (v0 i)
      a_symm := fun i j => by rw [ha]; simp only [sA i j]
      d_symm := fun i j => by rw [hd]; simp only [sD i j]
      row := fun i => ?_ }
  · have R0 : ∀ i, 0 ≤ ρ * ω i := fun i => mul_nonneg ρ0.le (ω0 i)
    have y : ∀ {i j : Fin 4} {p q : ℝ}, (G i j : ℝ) = 20 * (n ^ 3 * p) + 21 * (n ^ 3 * q) → Yr i j = p + 21 / 20 * q :=
      fun {i j p q} h => by rw [hYr]; simp only; rw [h]; field_simp
    have z : ∀ {i j : Fin 4}, G i j = 0 → Yr i j = 0 := fun {i j} h => by rw [hYr]; simp only; rw [h]; simp
    have eb := bill_eq (A := A) (D := D) (B := B) (w := w) (r := r) (W := W) (L := L)
    rw [← hE] at eb
    obtain ⟨b0, b1, b2, b3⟩ := eb
    obtain ⟨g01, g02, g03⟩ := gain_zero (W := W) (L := L)
    obtain ⟨g10, g12, g13⟩ := gain_one (W := W) (L := L)
    obtain ⟨g20, g21, g23⟩ := gain_two (W := W) (L := L)
    obtain ⟨g30, g31, g32⟩ := gain_three (W := W) (L := L)
    rw [← hG] at g01 g02 g03 g10 g12 g13 g20 g21 g23 g30 g31 g32
    have y01 : Yr 0 1 = Wr 0 + 21 / 20 * (Lr 0 2 + Lr 0 3) := y (by
      rw [g01]; push_cast; rw [eW, eL 0 2 (by decide), eL 0 3 (by decide)]; ring)
    have y02 : Yr 0 2 = Wr 0 + 21 / 20 * Lr 0 1 := y (by rw [g02]; push_cast; rw [eW, eL 0 1 (by decide)])
    have y10 : Yr 1 0 = Wr 1 + 21 / 20 * (Lr 1 2 + Lr 1 3) := y (by
      rw [g10]; push_cast; rw [eW, eL 1 2 (by decide), eL 1 3 (by decide)]; ring)
    have y12 : Yr 1 2 = Wr 1 + 21 / 20 * Lr 1 0 := y (by rw [g12]; push_cast; rw [eW, eL 1 0 (by decide)])
    have y20 : Yr 2 0 = Wr 2 + 21 / 20 * Lr 2 1 := y (by rw [g20]; push_cast; rw [eW, eL 2 1 (by decide)])
    have y21 : Yr 2 1 = Wr 2 + 21 / 20 * (Lr 2 0 + Lr 2 3) := y (by
      rw [g21]; push_cast; rw [eW, eL 2 0 (by decide), eL 2 3 (by decide)]; ring)
    have y30 : Yr 3 0 = Wr 3 + 21 / 20 * 0 := y (by rw [g30]; push_cast; rw [eW]; ring)
    have y31 : Yr 3 1 = Wr 3 + 21 / 20 * Lr 3 2 := y (by rw [g31]; push_cast; rw [eW, eL 3 2 (by decide)])
    have y32 : Yr 3 2 = 0 + 21 / 20 * (Lr 3 0 + Lr 3 1) := y (by
      rw [g32]; push_cast; rw [eL 3 0 (by decide), eL 3 1 (by decide)]; ring)
    have eWr : ω i ^ 2 + ∑ j ∈ univ.erase i, ω i * ω j * a i j = Wr i := by rw [hWr]
    have eLr : (fun j => ω i * ω j * (1 - a i j)) = Lr i := by rw [hLr]
    have eb : (fun i j l => (B i j (last i j l) : ℝ) / n) = fun i j l => b i j (last i j l) := by rw [hb]
    rw [eWr, eLr, eb]
    obtain rfl | rfl | rfl | rfl := four_cases i
    · exact cost_row (kj := 2) (lj := 3) (kk := 1) (lk := 3) (kl := 1) (ll := 2) d0 (R0 0) (W0 0) (L0 0) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
        (cost 0 1 2 3 2 3 1 3 1 2 (by decide) (by decide) (by decide) b0)
        fun y => by rw [erase_sum.1, y01, y02, z g03]; ring
    · exact cost_row (kj := 2) (lj := 3) (kk := 0) (lk := 3) (kl := 0) (ll := 2) d0 (R0 1) (W0 1) (L0 1) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
        (cost 1 0 2 3 2 3 0 3 0 2 (by decide) (by decide) (by decide) b1)
        fun y => by rw [erase_sum.2.1, y10, y12, z g13]; ring
    · exact cost_row (kj := 1) (lj := 3) (kk := 0) (lk := 3) (kl := 1) (ll := 0) d0 (R0 2) (W0 2) (L0 2) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
        (cost 2 0 1 3 1 3 0 3 1 0 (by decide) (by decide) (by decide) b2)
        fun y => by rw [erase_sum.2.2.1, y20, y21, z g23]; ring
    · exact cost_row (kj := 2) (lj := 1) (kk := 2) (lk := 0) (kl := 1) (ll := 0) d0 (R0 3) (W0 3) (L0 3) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
        (cost 3 0 1 2 2 1 2 0 1 0 (by decide) (by decide) (by decide) b3)
        fun y => by rw [erase_sum.2.2.2, y30, y31, y32]; ring
  · obtain ⟨l0, l1, l2, l3⟩ := load_eq (g := g) (r := r) (G := G) (M := M) (E := E)
    obtain ⟨f0, f1, f2, f3⟩ := flow_eq (C := C) (v := v)
    obtain rfl | rfl | rfl | rfl := four_cases i
    · exact row (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) l0 f0
    · exact row (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) l1 f1
    · exact row (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) l2 f2
    · exact row (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) l3 f3

theorem numbers {A D : Fin 4 → Fin 4 → ℕ} {B : Fin 4 → Fin 4 → Fin 4 → ℕ} {w : Fin 4 → ℕ} {g : ℕ}
    (wN : ∀ i, w i ≤ N) (sA : ∀ i j, A i j = A j i) (sD : ∀ i j, D i j = D j i)
    (sB : ∀ i j k, B i j k = B j i k) (h : verdict A D B w g = true) :
    ∃ (a b r : ℝ) (K v : Fin 4 → ℝ) (Y μ : Fin 4 → Fin 4 → ℝ),
      Layers.Numbers (fun i j => (A i j : ℝ) / N) (fun i j => (D i j : ℝ) / N) (fun i j l => (B i j (last i j l) : ℝ) / N)
        a b r (g / N) (fun i => (w i : ℝ) / N) K v Y μ := by
  unfold verdict at h
  simp only [force_eq, store₁_eq, store₂_eq, store₆_eq, Bool.and_eq_true, fits, Nat.ble_eq, Nat.blt_eq] at h
  generalize hr : room w g (peak₂ A) (peak₃ B) = r at h
  generalize hW : heavy A w = W at h
  generalize hL : mirror (light A w) = L at h
  generalize hG : gain W L = G at h
  generalize hM : tilt D g r G = M at h
  generalize hC : mirror (pull D g r G M) = C at h
  generalize hE : bill A D B w r W L = E at h
  generalize hK : load g r G M E = K at h
  generalize ht : top w r = t at h
  generalize hv : step C K t (step C K t (step C K t fun _ => N)) = v at h
  obtain ⟨⟨r0, aN⟩, ⟨⟨f0, f1⟩, f2⟩, f3⟩ := h
  have full : r + (g * N + 2 * N ^ 2 + 2 * peak₂ A * N + 2 * peak₃ B * N) =
      (w 0 + w 1 + w 2 + w 3) * N + 2 * peak₂ A * peak₃ B := by
    rw [← hr] at r0 ⊢
    exact Nat.sub_add_cancel (le_of_lt (Nat.lt_of_sub_pos r0))
  have v0 : ∀ i, 0 < v i := fun i => by rw [← hv]; exact step_pos _ _ _ _ _
  have eL : ∀ i j, i ≠ j → L i j = light A w i j := fun i j hij => by
    rw [← hL]
    exact mirror_of (fun i j => by unfold light; rw [sA i j, Nat.mul_comm (w i)]) hij
  have eC : ∀ i j, i ≠ j → C i j = pull D g r G M i j := fun i j hij => by
    rw [← hC]
    exact mirror_of (fun i j => by unfold pull; rw [sD i j, Nat.add_comm (G i j * M i j)]) hij
  refine numbers_of wN sA sD (le_peak₂ sA) (le_peak₃ sB) aN r0 full hW.symm eL hG.symm hM.symm eC hE.symm hK.symm ht.symm v0
    fun i => ?_
  obtain rfl | rfl | rfl | rfl := four_cases i
  exacts [f0, f1, f2, f3]

end Sound

end Row

end Results.YMSquareBound
