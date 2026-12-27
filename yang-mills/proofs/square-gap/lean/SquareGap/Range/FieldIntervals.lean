module

public import SquareGap.Range.OverlapCheck

@[expose] public section
set_option autoImplicit false

namespace Results.YMSquareBound.Range
namespace Grid

def step (s x : ℕ) : ℕ := (x + s / x) / 2

def floorRoot (s seed : ℕ) : ℕ :=
  let x := step s (step s (step s (step s (step s seed))))
  min x (step s x)

def hyp (s : ℕ) : ℕ := floorRoot (9 * N ^ 2 + s) (4 * N)

def factor (s : ℕ) : ℕ := floorRoot (N ^ 3 / (N + hyp (s ^ 2))) (N / 2) + 1

def ceilUnit (q : ℚ) : ℕ := (q * N).ceil.toNat

def coefficients (a e : ℚ) : ℕ :=
  ceilUnit a + N * ceilUnit e

def encode {n : ℕ} (width : ℕ) (f : Fin n → ℕ) : ℕ :=
  Nat.rec 0 (fun i a => if h : i < n then a * N ^ width + f ⟨i, h⟩ else a) n

def pack {n : ℕ} (f : Fin n → ℕ) : ℕ := encode 2 f

def matrix {n : ℕ} (f : Fin n → Fin n → ℕ) : ℕ := encode (2 * n) fun i => pack (f i)

def fetch {n : ℕ} (v : ℕ) (i : Fin n) : ℕ :=
  v / N ^ (2 * (n - 1 - i.val)) % (N ^ 2)

def entry {n : ℕ} (v : ℕ) (i j : Fin n) : ℕ :=
  v / N ^ (2 * ((n - 1 - i.val) * n + n - 1 - j.val)) % (N ^ 2)

structure Setup (n : ℕ) where
  b : ℕ
  g : ℕ
  T : ℕ
  U : ℕ
  l₀ : ℕ
  l₁ : ℕ
  cut : Fin (n + 1) → ℕ
  weight : ℕ
  two : ℕ
  three : ℕ
  four : ℕ
  singly : ℕ
  jointly : ℕ

namespace Setup

variable {n : ℕ} (s : Setup n)

def tableOf (w x y z a d : ℕ) : Table n :=
  ⟨s.b, s.g, s.T, s.U, s.l₀, s.l₁, s.cut, fetch w, fetch x, fetch y, fetch z,
    0, 0, 0, 0, 0, 0, fun i => fetch a i % N, fun i => fetch a i / N,
    fun i j => entry d i j % N, fun i j => entry d i j / N⟩

def table : Table n := s.tableOf s.weight s.two s.three s.four s.singly s.jointly

def test (i : Fin n) : Bool :=
  force s.weight fun w => force s.two fun x => force s.three fun y => force s.four fun z =>
  force s.singly fun a => force s.jointly fun d =>
    decide (∀ j k l, i ≤ j → j ≤ k → k ≤ l → Overlap.check (s.tableOf w x y z a d) ![i, j, k, l] = true)

theorem rows (h : ∀ i, s.test i = true) :
    ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → Overlap.check s.table ![i, j, k, l] = true := by
  intro i
  have t := h i
  simp only [test, force_eq] at t
  exact of_decide_eq_true t

end Setup

def build {n : ℕ} (b g T U l₀ l₁ : ℕ) (cut : Fin (n + 1) → ℕ) : Setup n :=
  let hi := fun i : Fin n => frac (cut i.succ)
  let a := pack fun i => coefficients (slope (frac b) (hi i)) (3/4 * charge₁ (frac b) (hi i))
  let grid := matrix fun i j =>
    coefficients (pairSlope (frac b) (hi i) (hi j)) (charge₂ (frac b) (frac T) (hi i) (hi j))
  let x := fun i : Fin n => cut i.castSucc
  let w := fun i => min N (((2 * g + l₀ - N) * N ^ 2 + l₁ * x i ^ 2) / (g * N))
  let factors := fun k => pack fun i => factor (x i - k)
  ⟨b, g, T, U, l₀, l₁, cut, pack w, factors b, factors T, factors U, a, grid⟩

def plan : Setup 16 :=
  build 631000 814655 365515 213603 162918 2298
    ![0, 772500, 1014000, 1218500, 1420500, 1630000, 1850500, 2078000, 2296000, 2495000,
      2666000, 2811500, 2928500, 3016000, 3080000, 3124000, 3155000]

def fields : Table 16 := plan.table

theorem fields_valid : Valid fields := by decide +kernel

theorem fields_rows : ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → Overlap.check fields ![i, j, k, l] = true := by
  apply plan.rows
  intro i
  fin_cases i <;> decide +kernel

end Grid
end Results.YMSquareBound.Range
