module

public import SquareGap.FieldClasses

@[expose] public section
set_option autoImplicit false

open Finset

namespace Results.YMSquareBound

def N : ℕ := 1000000

lemma N_pos : (0 : ℝ) < N := by unfold N; norm_num

def pick {α : Type*} (x₀ x₁ x₂ x₃ : α) : Fin 4 → α
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃

def force (n : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun i _ => k (i + 1)) n

lemma force_eq (n : ℕ) (k : ℕ → Bool) : force n k = k n := by cases n <;> rfl

def store₁ (f : Fin 4 → ℕ) (k : (Fin 4 → ℕ) → Bool) : Bool :=
  force (f 0) fun x₀ => force (f 1) fun x₁ => force (f 2) fun x₂ => force (f 3) fun x₃ => k (pick x₀ x₁ x₂ x₃)

lemma store₁_eq (f : Fin 4 → ℕ) (k : (Fin 4 → ℕ) → Bool) : store₁ f k = k f := by
  unfold store₁
  simp only [force_eq]
  congr 1; funext i; fin_cases i <;> rfl

def store₂ (f : Fin 4 → Fin 4 → ℕ) (k : (Fin 4 → Fin 4 → ℕ) → Bool) : Bool :=
  store₁ (f 0) fun x₀ => store₁ (f 1) fun x₁ => store₁ (f 2) fun x₂ => store₁ (f 3) fun x₃ => k (pick x₀ x₁ x₂ x₃)

lemma store₂_eq (f : Fin 4 → Fin 4 → ℕ) (k : (Fin 4 → Fin 4 → ℕ) → Bool) : store₂ f k = k f := by
  unfold store₂
  simp only [store₁_eq]
  congr 1; funext i; fin_cases i <;> rfl

def mirror (f : Fin 4 → Fin 4 → ℕ) : Fin 4 → Fin 4 → ℕ := pick (pick 0 (f 0 1) (f 0 2) (f 0 3))
  (pick (f 0 1) 0 (f 1 2) (f 1 3)) (pick (f 0 2) (f 1 2) 0 (f 2 3)) (pick (f 0 3) (f 1 3) (f 2 3) 0)

def store₆ (f : Fin 4 → Fin 4 → ℕ) (k : (Fin 4 → Fin 4 → ℕ) → Bool) : Bool :=
  force (f 0 1) fun a => force (f 0 2) fun b => force (f 0 3) fun c => force (f 1 2) fun d => force (f 1 3) fun e =>
    force (f 2 3) fun g => k (pick (pick 0 a b c) (pick a 0 d e) (pick b d 0 g) (pick c e g 0))

lemma store₆_eq (f : Fin 4 → Fin 4 → ℕ) (k : (Fin 4 → Fin 4 → ℕ) → Bool) : store₆ f k = k (mirror f) := by
  unfold store₆ mirror; simp only [force_eq]

lemma mirror_comm (f : Fin 4 → Fin 4 → ℕ) (i j : Fin 4) : mirror f i j = mirror f j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma mirror_of {f : Fin 4 → Fin 4 → ℕ} (symm : ∀ i j, f i j = f j i) {i j : Fin 4} (h : i ≠ j) : mirror f i j = f i j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl | exact symm _ _

namespace Row

section Integers

variable (A D : Fin 4 → Fin 4 → ℕ) (B : Fin 4 → Fin 4 → Fin 4 → ℕ) (w : Fin 4 → ℕ) (g r : ℕ) (W : Fin 4 → ℕ)
  (L G M C : Fin 4 → Fin 4 → ℕ) (K t v : Fin 4 → ℕ)

def peak₂ : ℕ := max (max (max (A 0 1) (A 0 2)) (max (A 0 3) (A 1 2))) (max (A 1 3) (A 2 3))

def peak₃ : ℕ := max (max (max (max (B 0 1 2) (B 0 1 3)) (max (B 0 2 1) (B 0 2 3))) (max (max (B 0 3 1) (B 0 3 2))
  (max (B 1 2 0) (B 1 2 3)))) (max (max (B 1 3 0) (B 1 3 2)) (max (B 2 3 0) (B 2 3 1)))

def room (a b : ℕ) : ℕ := (w 0 + w 1 + w 2 + w 3) * N + 2 * a * b - (g * N + 2 * N ^ 2 + 2 * a * N + 2 * b * N)

def heavy' (i j k l : Fin 4) : ℕ := w i ^ 2 * N + (w i * w j * A i j + w i * w k * A i k + w i * w l * A i l)

def heavy : Fin 4 → ℕ := pick (heavy' A w 0 1 2 3) (heavy' A w 1 0 2 3) (heavy' A w 2 0 1 3) (heavy' A w 3 0 1 2)

def light (i j : Fin 4) : ℕ := w i * w j * (N - A i j)

def chain (i j k l : Fin 4) : ℕ :=
  20 * N * ((r * w i + W i) * ((A i j ^ 2 + B i k j ^ 2) * N) + r * w i * (D i l ^ 2 * N) +
    2 * (W i * (D j k * (D i j * D i k) + D j l * (D i j * D i l) + D k l * (D i k * D i l))))

def pair (i j k l : Fin 4) : ℕ :=
  L i j * (21 * N * (B i k j ^ 2 * N + 2 * (D k l * (D i k * D i l))) + 420 * ((B j k i ^ 2 + D j l ^ 2) * D i j ^ 2))

def bill : Fin 4 → ℕ := pick
  (chain A D B w r W 0 1 2 3 + (pair D B L 0 1 2 3 + pair D B L 0 2 1 3 + pair D B L 0 3 1 2))
  (chain A D B w r W 1 0 2 3 + (pair D B L 1 0 2 3 + pair D B L 1 2 0 3 + pair D B L 1 3 0 2))
  (chain A D B w r W 2 0 1 3 + (pair D B L 2 0 1 3 + pair D B L 2 1 0 3 + pair D B L 2 3 1 0))
  (chain A D B w r W 3 0 1 2 + (pair D B L 3 0 2 1 + pair D B L 3 1 2 0 + pair D B L 3 2 1 0))

def gain : Fin 4 → Fin 4 → ℕ := pick
  (pick 0 (20 * W 0 + 21 * (L 0 2 + L 0 3)) (20 * W 0 + 21 * L 0 1) 0)
  (pick (20 * W 1 + 21 * (L 1 2 + L 1 3)) 0 (20 * W 1 + 21 * L 1 0) 0)
  (pick (20 * W 2 + 21 * L 2 1) (20 * W 2 + 21 * (L 2 0 + L 2 3)) 0 0)
  (pick (20 * W 3) (20 * W 3 + 21 * L 3 2) (21 * (L 3 0 + L 3 1)) 0)

def tilt (i j : Fin 4) : ℕ := if G i j * D i j ≤ 10 * N * (g * r) then D i j else 0

def pull (i j : Fin 4) : ℕ := (20 * N * (g * r) - (G i j * M i j + G j i * M j i)) * D i j

def extra (i j k l : Fin 4) : ℕ := N ^ 2 * (G j i * M j i ^ 2 + G k i * M k i ^ 2 + G l i * M l i ^ 2)

def load (E : Fin 4 → ℕ) (i : Fin 4) : ℕ := 20 * N ^ 4 * (r * g) + E i +
  pick (extra G M 0 1 2 3) (extra G M 1 0 2 3) (extra G M 2 0 1 3) (extra G M 3 0 1 2) i

def top (i : Fin 4) : ℕ := 20 * N ^ 4 * (r * w i)

def flow' (i j k l : Fin 4) : ℕ := N ^ 2 * (C i j * v j + C i k * v k + C i l * v l)

def flow : Fin 4 → ℕ := pick (flow' C v 0 1 2 3) (flow' C v 1 0 2 3) (flow' C v 2 0 1 3) (flow' C v 3 0 1 2)

def step (i : Fin 4) : ℕ := v i / 2 + flow C v i / (t i - K i) + 1

lemma step_pos (i : Fin 4) : 0 < step C K t v i := Nat.succ_pos _

def fits (i : Fin 4) : Bool := Nat.ble (flow C v i + K i * v i) (t i * v i)

def verdict : Bool :=
  force (peak₂ A) fun a => force (peak₃ B) fun b => force (room w g a b) fun r =>
    store₁ (heavy A w) fun W => store₆ (light A w) fun L => store₂ (gain W L) fun G => store₂ (tilt D g r G) fun M =>
    store₆ (pull D g r G M) fun C => store₁ (load g r G M (bill A D B w r W L)) fun K => store₁ (top w r) fun t =>
    store₁ (step C K t fun _ => N) fun v₁ => store₁ (step C K t v₁) fun v₂ => store₁ (step C K t v₂) fun v =>
      Nat.blt 0 r && Nat.ble a N && (fits C K t v 0 && fits C K t v 1 && fits C K t v 2 && fits C K t v 3)

end Integers

section Unfold

variable {A D : Fin 4 → Fin 4 → ℕ} {B : Fin 4 → Fin 4 → Fin 4 → ℕ} {w : Fin 4 → ℕ} {g r : ℕ} {W : Fin 4 → ℕ}
  {L G M C : Fin 4 → Fin 4 → ℕ} {E v : Fin 4 → ℕ}

lemma heavy_eq : heavy A w 0 = heavy' A w 0 1 2 3 ∧ heavy A w 1 = heavy' A w 1 0 2 3 ∧
    heavy A w 2 = heavy' A w 2 0 1 3 ∧ heavy A w 3 = heavy' A w 3 0 1 2 := ⟨rfl, rfl, rfl, rfl⟩

lemma bill_eq :
    bill A D B w r W L 0 = chain A D B w r W 0 1 2 3 + (pair D B L 0 1 2 3 + pair D B L 0 2 1 3 + pair D B L 0 3 1 2) ∧
    bill A D B w r W L 1 = chain A D B w r W 1 0 2 3 + (pair D B L 1 0 2 3 + pair D B L 1 2 0 3 + pair D B L 1 3 0 2) ∧
    bill A D B w r W L 2 = chain A D B w r W 2 0 1 3 + (pair D B L 2 0 1 3 + pair D B L 2 1 0 3 + pair D B L 2 3 1 0) ∧
    bill A D B w r W L 3 = chain A D B w r W 3 0 1 2 + (pair D B L 3 0 2 1 + pair D B L 3 1 2 0 + pair D B L 3 2 1 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

lemma gain_zero : gain W L 0 1 = 20 * W 0 + 21 * (L 0 2 + L 0 3) ∧ gain W L 0 2 = 20 * W 0 + 21 * L 0 1 ∧ gain W L 0 3 = 0 :=
  ⟨rfl, rfl, rfl⟩

lemma gain_one : gain W L 1 0 = 20 * W 1 + 21 * (L 1 2 + L 1 3) ∧ gain W L 1 2 = 20 * W 1 + 21 * L 1 0 ∧ gain W L 1 3 = 0 :=
  ⟨rfl, rfl, rfl⟩

lemma gain_two : gain W L 2 0 = 20 * W 2 + 21 * L 2 1 ∧ gain W L 2 1 = 20 * W 2 + 21 * (L 2 0 + L 2 3) ∧ gain W L 2 3 = 0 :=
  ⟨rfl, rfl, rfl⟩

lemma gain_three : gain W L 3 0 = 20 * W 3 ∧ gain W L 3 1 = 20 * W 3 + 21 * L 3 2 ∧ gain W L 3 2 = 21 * (L 3 0 + L 3 1) :=
  ⟨rfl, rfl, rfl⟩

lemma load_eq : load g r G M E 0 = 20 * N ^ 4 * (r * g) + E 0 + extra G M 0 1 2 3 ∧
    load g r G M E 1 = 20 * N ^ 4 * (r * g) + E 1 + extra G M 1 0 2 3 ∧
    load g r G M E 2 = 20 * N ^ 4 * (r * g) + E 2 + extra G M 2 0 1 3 ∧
    load g r G M E 3 = 20 * N ^ 4 * (r * g) + E 3 + extra G M 3 0 1 2 := ⟨rfl, rfl, rfl, rfl⟩

lemma flow_eq : flow C v 0 = flow' C v 0 1 2 3 ∧ flow C v 1 = flow' C v 1 0 2 3 ∧ flow C v 2 = flow' C v 2 0 1 3 ∧
    flow C v 3 = flow' C v 3 0 1 2 := ⟨rfl, rfl, rfl, rfl⟩

end Unfold

end Row

end Results.YMSquareBound
