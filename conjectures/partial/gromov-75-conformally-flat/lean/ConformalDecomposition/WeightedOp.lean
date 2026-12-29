module

public import ConformalDecomposition.Statement
public import HigherOrderPDE.Engine.JetEstimates
public import HigherOrderPDE.Engine.GeneralizedNash
public import HigherOrderPDE.MongeAmpere.Identities

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set Metric
open Gromov.Targets Gromov.Nash HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.MongeAmpere
open Wave3.Pullbacks

namespace ConformalDecomposition

section Helpers

variable {n a d : ℕ}

def wVal (c : Assignment a d) (X : R n → R (a + d)) (r : Fin d) (x : R n) : ℝ :=
  match c r with
  | none => 1
  | some i => X x (Fin.castAdd d i)

def wVar (c : Assignment a d) (V : R n → R (a + d)) (r : Fin d) (x : R n) : ℝ :=
  match c r with
  | none => 0
  | some i => V x (Fin.castAdd d i)

def zDeriv (X : R n → R (a + d)) (r : Fin d) (i : Fin n) (x : R n) : ℝ :=
  d1 i X x (Fin.natAdd a r)

lemma wVal_add (c : Assignment a d) (X Y : R n → R (a + d)) (r : Fin d) (x : R n) :
    wVal c (X + Y) r x = wVal c X r x + wVar c Y r x := by
  unfold wVal wVar
  cases c r <;> simp

lemma wVar_sub (c : Assignment a d) (V Y : R n → R (a + d)) (r : Fin d) (x : R n) :
    wVar c (V - Y) r x = wVar c V r x - wVar c Y r x := by
  unfold wVar
  cases c r <;> simp

lemma zDeriv_add {X Y : R n → R (a + d)} {x : R n}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (r : Fin d) (i : Fin n) :
    zDeriv (X + Y) r i x = zDeriv X r i x + zDeriv Y r i x := by
  unfold zDeriv
  rw [d1_add hX hY, Pi.add_apply]

lemma zDeriv_sub {V Y : R n → R (a + d)} {x : R n}
    (hV : DifferentiableAt ℝ V x) (hY : DifferentiableAt ℝ Y x) (r : Fin d) (i : Fin n) :
    zDeriv (V - Y) r i x = zDeriv V r i x - zDeriv Y r i x := by
  unfold zDeriv
  rw [d1_sub hV hY, Pi.sub_apply]

lemma reg_wVal {c : Assignment a d} {X : R n → R (a + d)} {x : R n} (hX : Reg X x) (r : Fin d) :
    Reg (wVal c X r) x := by
  unfold wVal
  cases c r with
  | none => exact Filter.Eventually.of_forall fun _ => contDiffAt_const
  | some i => exact reg_coord hX (Fin.castAdd d i)

lemma reg_wVar {c : Assignment a d} {V : R n → R (a + d)} {x : R n} (hV : Reg V x) (r : Fin d) :
    Reg (wVar c V r) x := by
  unfold wVar
  cases c r with
  | none => exact Filter.Eventually.of_forall fun _ => contDiffAt_const
  | some i => exact reg_coord hV (Fin.castAdd d i)

lemma reg_zDeriv {X : R n → R (a + d)} {x : R n} (hX : Reg X x) (r : Fin d) (i : Fin n) :
    Reg (zDeriv X r i) x :=
  reg_coord (reg_d1 hX i) (Fin.natAdd a r)

lemma growth_const_one {k j : ℕ} {x : R n} {B t : ℝ} (hB : 1 ≤ B) (ht : 1 ≤ t) :
    Growth k j (fun _ : R n => (1 : ℝ)) x B t := by
  intro m _
  cases m with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_one]
    have hpow : 1 ≤ t ^ (0 - k) := one_le_pow₀ ht
    nlinarith
  | succ m =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), norm_zero]
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    positivity

lemma control_const_zero {k : ℕ} {x : R n} {C : ℝ} (hC : 0 ≤ C) :
    Control k (fun _ : R n => (0 : ℝ)) x C := by
  intro m _
  cases m with
  | zero => simpa using hC
  | succ m =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), norm_zero]
    exact hC

lemma growth_wVal {k j : ℕ} {c : Assignment a d} {X : R n → R (a + d)} {x : R n} {B t : ℝ}
    (hX : Reg X x) (hB : 1 ≤ B) (ht : 1 ≤ t) (h : Growth (k + 1) j X x B t) (r : Fin d) :
    Growth k j (wVal c X r) x B t := by
  unfold wVal
  cases c r with
  | none => exact growth_const_one hB ht
  | some i => exact growth_coord hX (h.mono ht (Nat.le_add_right k 1) (by omega) le_rfl) (Fin.castAdd d i)

lemma control_wVal {k : ℕ} {c : Assignment a d} {X : R n → R (a + d)} {x : R n} {B : ℝ}
    (hX : Reg X x) (hB : 1 ≤ B) (h : Control (k + 1) X x B) (r : Fin d) :
    Control k (wVal c X r) x B :=
  (growth_wVal hX hB le_rfl (h.growth (j := 0) le_rfl) r).low

lemma control_wVar {k : ℕ} {c : Assignment a d} {V : R n → R (a + d)} {x : R n} {C : ℝ}
    (hV : Reg V x) (h : Control (k + 1) V x C) (r : Fin d) :
    Control k (wVar c V r) x C := by
  unfold wVar
  cases c r with
  | none => exact control_const_zero h.nonneg
  | some i => exact control_coord hV (h.mono (Nat.le_add_right k 1) le_rfl) (Fin.castAdd d i)

lemma growth_zDeriv {k j : ℕ} {X : R n → R (a + d)} {x : R n} {B t : ℝ}
    (hX : Reg X x) (h : Growth (k + 1) j X x B t) (r : Fin d) (i : Fin n) :
    Growth k j (zDeriv X r i) x B t :=
  growth_coord (reg_d1 hX i) (growth_d1 hX h i) (Fin.natAdd a r)

lemma control_zDeriv {k : ℕ} {X : R n → R (a + d)} {x : R n} {B : ℝ}
    (hX : Reg X x) (h : Control (k + 1) X x B) (r : Fin d) (i : Fin n) :
    Control k (zDeriv X r i) x B :=
  control_coord (reg_d1 hX i) (control_d1 hX h i) (Fin.natAdd a r)

lemma growth_mul4 {k j : ℕ} {f₁ f₂ f₃ f₄ : R n → ℝ} {x : R n} {B₁ B₂ B₃ B₄ t : ℝ}
    (hf₁ : Reg f₁ x) (hf₂ : Reg f₂ x) (hf₃ : Reg f₃ x) (hf₄ : Reg f₄ x)
    (h₁ : Growth k j f₁ x B₁ t) (h₂ : Growth k j f₂ x B₂ t)
    (h₃ : Growth k j f₃ x B₃ t) (h₄ : Growth k j f₄ x B₄ t) (ht : 1 ≤ t) :
    Growth k j (fun y => f₁ y * f₂ y * (f₃ y * f₄ y)) x
      ((2 ^ (k + j)) ^ 3 * (B₁ * B₂ * B₃ * B₄)) t := by
  have h12 := growth_mul_real hf₁ hf₂ h₁ h₂ ht
  have h34 := growth_mul_real hf₃ hf₄ h₃ h₄ ht
  have h1234 := growth_mul_real (reg_mul_real hf₁ hf₂) (reg_mul_real hf₃ hf₄) h12 h34 ht
  exact h1234.mono ht le_rfl le_rfl (le_of_eq (by ring))

lemma control_mul4 {k : ℕ} {f₁ f₂ f₃ f₄ : R n → ℝ} {x : R n} {B₁ B₂ B₃ B₄ : ℝ}
    (hf₁ : Reg f₁ x) (hf₂ : Reg f₂ x) (hf₃ : Reg f₃ x) (hf₄ : Reg f₄ x)
    (h₁ : Control k f₁ x B₁) (h₂ : Control k f₂ x B₂)
    (h₃ : Control k f₃ x B₃) (h₄ : Control k f₄ x B₄) :
    Control k (fun y => f₁ y * f₂ y * (f₃ y * f₄ y)) x
      ((2 ^ k) ^ 3 * (B₁ * B₂ * B₃ * B₄)) := by
  have h := growth_mul4 hf₁ hf₂ hf₃ hf₄
    (h₁.growth (j := 0) le_rfl) (h₂.growth (j := 0) le_rfl)
    (h₃.growth (j := 0) le_rfl) (h₄.growth (j := 0) le_rfl) le_rfl
  simpa using h.low

end Helpers

section SquaredOp

variable {n a d : ℕ}

def sqPhi (c : Assignment a d) (X : R n → R (a + d)) (x : R n) : Mat n :=
  fun i j => ∑ r : Fin d, (wVal c X r x * wVal c X r x) * (zDeriv X r i x * zDeriv X r j x)

def sqVar (c : Assignment a d) (X V : R n → R (a + d)) (x : R n) : Mat n :=
  fun i j =>
    ∑ r : Fin d,
      (2 • (wVal c X r x * wVar c V r x * (zDeriv X r i x * zDeriv X r j x)) +
        wVal c X r x * wVal c X r x * (zDeriv X r i x * zDeriv V r j x) +
        wVal c X r x * wVal c X r x * (zDeriv V r i x * zDeriv X r j x))

def sqRemTerm (c : Assignment a d) (X Y : R n → R (a + d)) (r : Fin d) (i j : Fin n) (x : R n) : ℝ :=
  wVar c Y r x * wVar c Y r x * (zDeriv X r i x * zDeriv X r j x) +
  2 * (wVal c X r x * wVar c Y r x * (zDeriv X r i x * zDeriv Y r j x)) +
  2 * (wVal c X r x * wVar c Y r x * (zDeriv Y r i x * zDeriv X r j x)) +
  wVal c X r x * wVal c X r x * (zDeriv Y r i x * zDeriv Y r j x) +
  wVar c Y r x * wVar c Y r x * (zDeriv X r i x * zDeriv Y r j x) +
  wVar c Y r x * wVar c Y r x * (zDeriv Y r i x * zDeriv X r j x) +
  2 * (wVal c X r x * wVar c Y r x * (zDeriv Y r i x * zDeriv Y r j x)) +
  wVar c Y r x * wVar c Y r x * (zDeriv Y r i x * zDeriv Y r j x)

def sqRem (c : Assignment a d) (X Y : R n → R (a + d)) (x : R n) : Mat n :=
  fun i j => ∑ r : Fin d, sqRemTerm c X Y r i j x

lemma sqPhi_symm (c : Assignment a d) (X : R n → R (a + d)) (x : R n) :
    IsSymMat (sqPhi c X x) := by
  intro i j
  unfold sqPhi
  refine Finset.sum_congr rfl fun r _ => by ring

lemma sqVar_symm (c : Assignment a d) (X V : R n → R (a + d)) (x : R n) :
    IsSymMat (sqVar c X V x) := by
  intro i j
  unfold sqVar
  refine Finset.sum_congr rfl fun r _ => by simp only [nsmul_eq_mul]; ring

lemma reg_sqPhi {c : Assignment a d} {X : R n → R (a + d)} {x : R n} (hX : Reg X x) :
    Reg (sqPhi c X) x :=
  reg_pi fun i => reg_pi fun j => reg_finset_sum Finset.univ fun r _ =>
    reg_mul_real (reg_mul_real (reg_wVal hX r) (reg_wVal hX r))
      (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j))

lemma reg_sqVar {c : Assignment a d} {X V : R n → R (a + d)} {x : R n}
    (hX : Reg X x) (hV : Reg V x) : Reg (sqVar c X V) x :=
  reg_pi fun i => reg_pi fun j => reg_finset_sum Finset.univ fun r _ => by
    have h1 : Reg (fun y => 2 • (wVal c X r y * wVar c V r y * (zDeriv X r i y * zDeriv X r j y))) x := by
      have hm := reg_mul_real (reg_mul_real (reg_wVal hX r) (reg_wVar hV r))
        (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j))
      exact hm.mono fun _ hy => by simpa [nsmul_eq_mul] using contDiffAt_const.mul hy
    have h2 := reg_mul_real (reg_mul_real (reg_wVal hX r) (reg_wVal hX r))
      (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hV r j))
    have h3 := reg_mul_real (reg_mul_real (reg_wVal hX r) (reg_wVal hX r))
      (reg_mul_real (reg_zDeriv hV r i) (reg_zDeriv hX r j))
    exact (h1.add h2).add h3

lemma reg_sqRemTerm {c : Assignment a d} {X Y : R n → R (a + d)} {x : R n}
    (hX : Reg X x) (hY : Reg Y x) (r : Fin d) (i j : Fin n) :
    Reg (sqRemTerm c X Y r i j) x := by
  have hwX := reg_wVal (c := c) hX r
  have hwY := reg_wVar (c := c) hY r
  have hzXi := reg_zDeriv hX r i
  have hzXj := reg_zDeriv hX r j
  have hzYi := reg_zDeriv hY r i
  have hzYj := reg_zDeriv hY r j
  have t1 := reg_mul_real (reg_mul_real hwY hwY) (reg_mul_real hzXi hzXj)
  have t2 := reg_const_smul_fun 2 (reg_mul_real (reg_mul_real hwX hwY) (reg_mul_real hzXi hzYj))
  have t3 := reg_const_smul_fun 2 (reg_mul_real (reg_mul_real hwX hwY) (reg_mul_real hzYi hzXj))
  have t4 := reg_mul_real (reg_mul_real hwX hwX) (reg_mul_real hzYi hzYj)
  have t5 := reg_mul_real (reg_mul_real hwY hwY) (reg_mul_real hzXi hzYj)
  have t6 := reg_mul_real (reg_mul_real hwY hwY) (reg_mul_real hzYi hzXj)
  have t7 := reg_const_smul_fun 2 (reg_mul_real (reg_mul_real hwX hwY) (reg_mul_real hzYi hzYj))
  have t8 := reg_mul_real (reg_mul_real hwY hwY) (reg_mul_real hzYi hzYj)
  exact ((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).add t8

lemma reg_sqRem {c : Assignment a d} {X Y : R n → R (a + d)} {x : R n}
    (hX : Reg X x) (hY : Reg Y x) : Reg (sqRem c X Y) x :=
  reg_pi fun i => reg_pi fun j => reg_finset_sum Finset.univ fun r _ => reg_sqRemTerm hX hY r i j

lemma growth_sqPhi {k j : ℕ} {c : Assignment a d} {X : R n → R (a + d)} {x : R n} {B t : ℝ}
    (hX : Reg X x) (hB : 1 ≤ B) (ht : 1 ≤ t) (h : Growth (k + 1) j X x B t) :
    Growth k j (sqPhi c X) x ((d : ℝ) * ((2 ^ (k + j)) ^ 3 * B ^ 4)) t := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hM0 : 0 ≤ (d : ℝ) * ((2 ^ (k + j)) ^ 3 * B ^ 4) := by positivity
  refine growth_pi (reg_sqPhi hX) hM0 ht0 fun i =>
    growth_pi (reg_pi fun j' => reg_finset_sum Finset.univ fun r _ =>
      reg_mul_real (reg_mul_real (reg_wVal hX r) (reg_wVal hX r))
        (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j'))) hM0 ht0 fun j' => ?_
  have hsum := growth_finset_sum (B := (2 ^ (k + j)) ^ 3 * B ^ 4)
    (Finset.univ : Finset (Fin d))
    (fun r _ => reg_mul_real (reg_mul_real (reg_wVal hX r) (reg_wVal hX r))
      (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j')))
    (by positivity) ht0
    (fun r _ => by
      have hm := growth_mul4 (reg_wVal hX r) (reg_wVal hX r)
        (reg_zDeriv hX r i) (reg_zDeriv hX r j')
        (growth_wVal hX hB ht h r) (growth_wVal hX hB ht h r)
        (growth_zDeriv hX h r i) (growth_zDeriv hX h r j') ht
      exact hm.mono ht le_rfl le_rfl (le_of_eq (by ring)))
  simpa [sqPhi, Finset.card_fin] using hsum

lemma control_sqVar {k : ℕ} {c : Assignment a d} {X V : R n → R (a + d)} {x : R n} {B D : ℝ}
    (hX : Reg X x) (hV : Reg V x)
    (hB : Control (k + 1) X x B) (hD : Control (k + 1) V x D) :
    Control k (sqVar c X V) x ((d : ℝ) * (4 * (2 ^ k) ^ 3 * (max B 1) ^ 3) * D) := by
  let M := max B 1
  have hM1 : 1 ≤ M := le_max_right B 1
  have hBM : B ≤ M := le_max_left B 1
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hD0 : 0 ≤ D := hD.nonneg
  have hXM : Control (k + 1) X x M := hB.mono le_rfl hBM
  have hK0 : 0 ≤ (d : ℝ) * (4 * (2 ^ k) ^ 3 * M ^ 3) * D := by positivity
  refine control_pi (reg_sqVar hX hV) hK0 fun i =>
    control_pi (reg_pi fun j => reg_finset_sum Finset.univ fun r _ => by
      have h1 : Reg (fun y => 2 • (wVal c X r y * wVar c V r y * (zDeriv X r i y * zDeriv X r j y))) x :=
        (reg_mul_real (reg_mul_real (reg_wVal hX r) (reg_wVar hV r))
          (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j))).mono fun _ hy => by
          simpa [nsmul_eq_mul] using contDiffAt_const.mul hy
      exact (h1.add (reg_mul_real (reg_mul_real (reg_wVal hX r) (reg_wVal hX r))
        (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hV r j)))).add
        (reg_mul_real (reg_mul_real (reg_wVal hX r) (reg_wVal hX r))
          (reg_mul_real (reg_zDeriv hV r i) (reg_zDeriv hX r j)))) hK0 fun j => ?_
  have hsum := control_finset_sum (B := 4 * (2 ^ k) ^ 3 * M ^ 3 * D)
    (Finset.univ : Finset (Fin d))
    (fun r _ => by
      have h1 : Reg (fun y => 2 • (wVal c X r y * wVar c V r y * (zDeriv X r i y * zDeriv X r j y))) x :=
        (reg_mul_real (reg_mul_real (reg_wVal hX r) (reg_wVar hV r))
          (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j))).mono fun _ hy => by
          simpa [nsmul_eq_mul] using contDiffAt_const.mul hy
      exact (h1.add (reg_mul_real (reg_mul_real (reg_wVal hX r) (reg_wVal hX r))
        (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hV r j)))).add
        (reg_mul_real (reg_mul_real (reg_wVal hX r) (reg_wVal hX r))
          (reg_mul_real (reg_zDeriv hV r i) (reg_zDeriv hX r j))))
    (by positivity)
    (fun r _ => by
      have hwX := control_wVal hX hM1 hXM r
      have hwV := control_wVar hV hD r
      have hzXi := control_zDeriv hX hXM r i
      have hzXj := control_zDeriv hX hXM r j
      have hzVi := control_zDeriv hV hD r i
      have hzVj := control_zDeriv hV hD r j
      have r1 := reg_mul_real (reg_mul_real (reg_wVal hX r) (reg_wVar hV r))
        (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j))
      have r2 := reg_mul_real (reg_mul_real (reg_wVal hX r) (reg_wVal hX r))
        (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hV r j))
      have r3 := reg_mul_real (reg_mul_real (reg_wVal hX r) (reg_wVal hX r))
        (reg_mul_real (reg_zDeriv hV r i) (reg_zDeriv hX r j))
      have c1 := control_const_smul_fun (2 : ℝ) r1
        (control_mul4 (reg_wVal hX r) (reg_wVar hV r) (reg_zDeriv hX r i) (reg_zDeriv hX r j)
          hwX hwV hzXi hzXj)
      have c1' : Control k (fun y => 2 • (wVal c X r y * wVar c V r y *
          (zDeriv X r i y * zDeriv X r j y))) x (2 * ((2 ^ k) ^ 3 * (M * D * M * M))) := by
        simpa [nsmul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using c1
      have c2 := control_mul4 (reg_wVal hX r) (reg_wVal hX r) (reg_zDeriv hX r i) (reg_zDeriv hV r j)
        hwX hwX hzXi hzVj
      have c3 := control_mul4 (reg_wVal hX r) (reg_wVal hX r) (reg_zDeriv hV r i) (reg_zDeriv hX r j)
        hwX hwX hzVi hzXj
      have r1' : Reg (fun y => 2 • (wVal c X r y * wVar c V r y * (zDeriv X r i y * zDeriv X r j y))) x :=
        r1.mono fun _ hy => by simpa [nsmul_eq_mul] using contDiffAt_const.mul hy
      exact ((c1'.add c2 r1'.atPt r2.atPt).add c3 (r1'.add r2).atPt r3.atPt).mono le_rfl
        (le_of_eq (by ring)))
  refine hsum.mono le_rfl ?_
  rw [Finset.card_fin]
  exact le_of_eq (by ring)

lemma control_sqRem {k : ℕ} {c : Assignment a d} {X Y : R n → R (a + d)} {x : R n} {B C : ℝ}
    (hX : Reg X x) (hY : Reg Y x)
    (hB : Control (k + 1) X x B) (hC : Control (k + 1) Y x C) (hC1 : C ≤ 1) :
    Control k (sqRem c X Y) x ((d : ℝ) * (11 * (2 ^ k) ^ 3 * (max B 1) ^ 2) * C ^ 2) := by
  let M := max B 1
  have hM1 : 1 ≤ M := le_max_right B 1
  have hBM : B ≤ M := le_max_left B 1
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hC0 : 0 ≤ C := hC.nonneg
  have hXM : Control (k + 1) X x M := hB.mono le_rfl hBM
  have hK0 : 0 ≤ (d : ℝ) * (11 * (2 ^ k) ^ 3 * M ^ 2) * C ^ 2 := by positivity
  refine control_pi (reg_sqRem hX hY) hK0 fun i =>
    control_pi (reg_pi fun j => reg_finset_sum Finset.univ fun r _ => reg_sqRemTerm hX hY r i j)
      hK0 fun j => ?_
  have hsum := control_finset_sum (B := 11 * (2 ^ k) ^ 3 * M ^ 2 * C ^ 2)
    (Finset.univ : Finset (Fin d))
    (fun r _ => reg_sqRemTerm hX hY r i j) (by positivity)
    (fun r _ => by
      have hwX := control_wVal hX hM1 hXM r
      have hwY := control_wVar hY hC r
      have hzXi := control_zDeriv hX hXM r i
      have hzXj := control_zDeriv hX hXM r j
      have hzYi := control_zDeriv hY hC r i
      have hzYj := control_zDeriv hY hC r j
      have rwX := reg_wVal (c := c) hX r
      have rwY := reg_wVar (c := c) hY r
      have rzXi := reg_zDeriv hX r i
      have rzXj := reg_zDeriv hX r j
      have rzYi := reg_zDeriv hY r i
      have rzYj := reg_zDeriv hY r j
      have r1 := reg_mul_real (reg_mul_real rwY rwY) (reg_mul_real rzXi rzXj)
      have r2 := reg_const_smul_fun 2 (reg_mul_real (reg_mul_real rwX rwY) (reg_mul_real rzXi rzYj))
      have r3 := reg_const_smul_fun 2 (reg_mul_real (reg_mul_real rwX rwY) (reg_mul_real rzYi rzXj))
      have r4 := reg_mul_real (reg_mul_real rwX rwX) (reg_mul_real rzYi rzYj)
      have r5 := reg_mul_real (reg_mul_real rwY rwY) (reg_mul_real rzXi rzYj)
      have r6 := reg_mul_real (reg_mul_real rwY rwY) (reg_mul_real rzYi rzXj)
      have r7 := reg_const_smul_fun 2 (reg_mul_real (reg_mul_real rwX rwY) (reg_mul_real rzYi rzYj))
      have r8 := reg_mul_real (reg_mul_real rwY rwY) (reg_mul_real rzYi rzYj)
      have hCM : C ≤ M := hC1.trans hM1
      have hC3 : C ^ 3 ≤ M * C ^ 2 := by nlinarith [sq_nonneg C]
      have hC4 : C ^ 4 ≤ M ^ 2 * C ^ 2 := by
        have : C ^ 2 ≤ M ^ 2 := by nlinarith
        nlinarith [sq_nonneg C]
      have c1 := (control_mul4 rwY rwY rzXi rzXj hwY hwY hzXi hzXj).mono le_rfl
        (le_of_eq (by ring : (2 ^ k) ^ 3 * (C * C * M * M) = (2 ^ k) ^ 3 * M ^ 2 * C ^ 2))
      have c2 := (control_const_smul_fun 2 (reg_mul_real (reg_mul_real rwX rwY) (reg_mul_real rzXi rzYj))
        (control_mul4 rwX rwY rzXi rzYj hwX hwY hzXi hzYj)).mono le_rfl
        (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact le_of_eq (by ring))
      have c3 := (control_const_smul_fun 2 (reg_mul_real (reg_mul_real rwX rwY) (reg_mul_real rzYi rzXj))
        (control_mul4 rwX rwY rzYi rzXj hwX hwY hzYi hzXj)).mono le_rfl
        (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact le_of_eq (by ring))
      have c4 := (control_mul4 rwX rwX rzYi rzYj hwX hwX hzYi hzYj).mono le_rfl
        (le_of_eq (by ring : (2 ^ k) ^ 3 * (M * M * C * C) = (2 ^ k) ^ 3 * M ^ 2 * C ^ 2))
      have c5 := (control_mul4 rwY rwY rzXi rzYj hwY hwY hzXi hzYj).mono le_rfl
        (by
          have h1 : (2 ^ k) ^ 3 * (C * C * M * C) = (2 ^ k) ^ 3 * M * C ^ 3 := by ring
          rw [h1]
          have h2 : (2 ^ k) ^ 3 * M * C ^ 3 ≤ (2 ^ k) ^ 3 * M * (M * C ^ 2) :=
            mul_le_mul_of_nonneg_left hC3 (by positivity)
          linarith [h2])
      have c6 := (control_mul4 rwY rwY rzYi rzXj hwY hwY hzYi hzXj).mono le_rfl
        (by
          have h1 : (2 ^ k) ^ 3 * (C * C * C * M) = (2 ^ k) ^ 3 * M * C ^ 3 := by ring
          rw [h1]
          have h2 : (2 ^ k) ^ 3 * M * C ^ 3 ≤ (2 ^ k) ^ 3 * M * (M * C ^ 2) :=
            mul_le_mul_of_nonneg_left hC3 (by positivity)
          linarith [h2])
      have c7 := (control_const_smul_fun 2 (reg_mul_real (reg_mul_real rwX rwY) (reg_mul_real rzYi rzYj))
        (control_mul4 rwX rwY rzYi rzYj hwX hwY hzYi hzYj)).mono le_rfl
        (by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h1 : 2 * ((2 ^ k) ^ 3 * (M * C * C * C)) = 2 * (2 ^ k) ^ 3 * M * C ^ 3 := by ring
          rw [h1]
          have h2 : 2 * (2 ^ k) ^ 3 * M * C ^ 3 ≤ 2 * (2 ^ k) ^ 3 * M * (M * C ^ 2) :=
            mul_le_mul_of_nonneg_left hC3 (by positivity)
          linarith [h2])
      have c8 := (control_mul4 rwY rwY rzYi rzYj hwY hwY hzYi hzYj).mono le_rfl
        (by
          have h1 : (2 ^ k) ^ 3 * (C * C * C * C) = (2 ^ k) ^ 3 * C ^ 4 := by ring
          rw [h1]
          have h2 : (2 ^ k) ^ 3 * C ^ 4 ≤ (2 ^ k) ^ 3 * (M ^ 2 * C ^ 2) :=
            mul_le_mul_of_nonneg_left hC4 (by positivity)
          linarith [h2])
      have s12 := c1.add c2 r1.atPt r2.atPt
      have s123 := s12.add c3 (r1.add r2).atPt r3.atPt
      have s1234 := s123.add c4 ((r1.add r2).add r3).atPt r4.atPt
      have s5 := s1234.add c5 (((r1.add r2).add r3).add r4).atPt r5.atPt
      have s6 := s5.add c6 ((((r1.add r2).add r3).add r4).add r5).atPt r6.atPt
      have s7 := s6.add c7 (((((r1.add r2).add r3).add r4).add r5).add r6).atPt r7.atPt
      have s8 := s7.add c8 ((((((r1.add r2).add r3).add r4).add r5).add r6).add r7).atPt r8.atPt
      exact s8.mono le_rfl (le_of_eq (by ring)))
  refine hsum.mono le_rfl ?_
  rw [Finset.card_fin]
  exact le_of_eq (by ring)

lemma sqPhi_step_bound {k : ℕ} {c : Assignment a d} {X Y V : R n → R (a + d)} {h : R n → Mat n}
    {x : R n} {B C D : ℝ} (hX : Reg X x) (hY : Reg Y x) (hV : Reg V x)
    (heq : sqVar c X V =ᶠ[𝓝 x] h - sqPhi c X)
    (hXB : Control (k + 1) X x B) (hYC : Control (k + 1) Y x C) (hC1 : C ≤ 1)
    (hVD : Control (k + 1) (V - Y) x D) :
    Control k (h - sqPhi c (X + Y)) x
      (((d : ℝ) * (11 * (2 ^ k) ^ 3 * (max B 1) ^ 3)) * (D + C ^ 2)) := by
  have hM1 : 1 ≤ max B 1 := le_max_right B 1
  have hD0 : 0 ≤ D := hVD.nonneg
  have hC0 : 0 ≤ C := hYC.nonneg
  have hstep : h - sqPhi c (X + Y) =ᶠ[𝓝 x] sqVar c X (V - Y) - sqRem c X Y := by
    filter_upwards [hX, hY, hV, heq] with y hx hy hv hxy
    have hdX := hx.differentiableAt (by simp)
    have hdY := hy.differentiableAt (by simp)
    have hdV := hv.differentiableAt (by simp)
    funext i j
    have hxy' : sqVar c X V y i j = h y i j - sqPhi c X y i j :=
      congrFun (congrFun hxy i) j
    have hlin_sub : sqVar c X (V - Y) y i j = sqVar c X V y i j - sqVar c X Y y i j := by
      unfold sqVar
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [wVar_sub, zDeriv_sub hdV hdY, zDeriv_sub hdV hdY]
      simp only [nsmul_eq_mul]; ring
    have hexp : sqPhi c (X + Y) y i j = sqPhi c X y i j + sqVar c X Y y i j + sqRem c X Y y i j := by
      unfold sqPhi sqVar sqRem sqRemTerm
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [wVal_add, zDeriv_add hdX hdY, zDeriv_add hdX hdY]
      simp only [nsmul_eq_mul]; ring
    change h y i j - sqPhi c (X + Y) y i j = sqVar c X (V - Y) y i j - sqRem c X Y y i j
    rw [hexp, hlin_sub, hxy']
    ring
  have h1 := control_sqVar (c := c) hX (hV.sub hY) hXB hVD
  have h2 := control_sqRem (c := c) hX hY hXB hYC hC1
  have hsub := h1.sub h2 (reg_sqVar hX (hV.sub hY)).atPt (reg_sqRem hX hY).atPt
  refine (hsub.congr hstep.symm).mono le_rfl ?_
  have hM23 : (max B 1) ^ 2 ≤ (max B 1) ^ 3 := by
    have hM0 : 0 ≤ max B 1 := zero_le_one.trans hM1
    nlinarith
  have h1le : (d : ℝ) * (4 * (2 ^ k) ^ 3 * (max B 1) ^ 3) * D ≤
      (d : ℝ) * (11 * (2 ^ k) ^ 3 * (max B 1) ^ 3) * D := by gcongr; norm_num
  have h2le : (d : ℝ) * (11 * (2 ^ k) ^ 3 * (max B 1) ^ 2) * C ^ 2 ≤
      (d : ℝ) * (11 * (2 ^ k) ^ 3 * (max B 1) ^ 3) * C ^ 2 := by gcongr
  linarith

def sqOp (c : Assignment a d) : NonlinearOp n (a + d) 1 (Mat n) where
  phi := sqPhi c
  variation := sqVar c
  Valid := IsSymMat
  valid_sub := fun ha hb i j => by simp only [Pi.sub_apply, ha i j, hb i j]
  valid_add := fun ha hb i j => by simp only [Pi.add_apply, ha i j, hb i j]
  valid_phi := fun _ => sqPhi_symm c _ _
  reg_phi := fun hX => reg_sqPhi hX
  local_phi := fun {X Y x} hXY => by
    funext i j
    unfold sqPhi
    refine Finset.sum_congr rfl fun r _ => ?_
    have h0 : X x = Y x := hXY.eq_of_nhds
    have hw : wVal c X r x = wVal c Y r x := by
      unfold wVal; cases c r <;> simp [h0]
    have hzi : zDeriv X r i x = zDeriv Y r i x := by
      unfold zDeriv; rw [d1_congr hXY i]
    have hzj : zDeriv X r j x = zDeriv Y r j x := by
      unfold zDeriv; rw [d1_congr hXY j]
    rw [hw, hzi, hzj]
  growth_phi := fun k j B hB =>
    ⟨(d : ℝ) * ((2 ^ (k + j)) ^ 3 * B ^ 4), by have := zero_le_one.trans hB; positivity,
      fun hX ht hg => growth_sqPhi hX hB ht hg⟩
  step_bound := fun k B hB =>
    ⟨(d : ℝ) * (11 * (2 ^ k) ^ 3 * (max B 1) ^ 3), by positivity,
      fun hX hY hV heq hXB hYC hC1 hVD => sqPhi_step_bound hX hY hV heq hXB hYC hC1 hVD⟩
  limit_phi := fun {X u u_lim x} hX hu hulim htend => by
    have h0_tend (idx : Fin (a + d)) :
        Tendsto (fun m => (X + u m) x idx) atTop (𝓝 ((X + u_lim) x idx)) := by
      have hf0 := htend 0 (Nat.zero_le 1)
      have hconv : Tendsto (fun m => iteratedFDeriv ℝ 0 (u m) x 0 idx) atTop
          (𝓝 (iteratedFDeriv ℝ 0 u_lim x 0 idx)) :=
        ((continuous_apply idx).comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => R n) (R (a + d))
          0).continuous).continuousAt.tendsto.comp hf0
      simpa [iteratedFDeriv_zero_apply] using tendsto_const_nhds.add hconv
    have hw_tend (r : Fin d) :
        Tendsto (fun m => wVal c (X + u m) r x) atTop (𝓝 (wVal c (X + u_lim) r x)) := by
      unfold wVal
      cases c r with
      | none => exact tendsto_const_nhds
      | some i => exact h0_tend (Fin.castAdd d i)
    have hz_tend (r : Fin d) (l : Fin n) :
        Tendsto (fun m => zDeriv (X + u m) r l x) atTop (𝓝 (zDeriv (X + u_lim) r l x)) := by
      have hf1 := htend 1 le_rfl
      have hconv : Tendsto (fun m => iteratedFDeriv ℝ 1 (u m) x ![basisVector l] (Fin.natAdd a r)) atTop
          (𝓝 (iteratedFDeriv ℝ 1 u_lim x ![basisVector l] (Fin.natAdd a r))) :=
        ((continuous_apply (Fin.natAdd a r)).comp
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => R n) (R (a + d))
            ![basisVector l]).continuous).continuousAt.tendsto.comp hf1
      have heq (v : R n → R (a + d)) (hv : ContDiff ℝ ∞ v) :
          zDeriv (X + v) r l x = zDeriv X r l x +
            iteratedFDeriv ℝ 1 v x ![basisVector l] (Fin.natAdd a r) := by
        unfold zDeriv
        rw [d1_add (hX.atPt.differentiableAt (by simp)) (hv.contDiffAt.differentiableAt (by simp)),
          Pi.add_apply]
        congr 1
        unfold d1
        rw [iteratedFDeriv_one_apply]
      simpa only [heq _ (hu _), heq _ hulim] using tendsto_const_nhds.add hconv
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    unfold sqPhi
    exact tendsto_finset_sum Finset.univ fun r _ =>
      ((hw_tend r).mul (hw_tend r)).mul ((hz_tend r i).mul (hz_tend r j))

end SquaredOp

section Rescaling

variable {n a d : ℕ}

def rescaleMap (a d : ℕ) (r : ℝ) (X : R n → R (a + d)) (x : R n) : R (a + d) :=
  Fin.addCases
    (fun i => X (r • x) (Fin.castAdd d i))
    (fun k => r⁻¹ * X (r • x) (Fin.natAdd a k))

lemma rescaleMap_weight (r : ℝ) (X : R n → R (a + d)) (x : R n) (i : Fin a) :
    rescaleMap a d r X x (Fin.castAdd d i) = X (r • x) (Fin.castAdd d i) := by
  simp [rescaleMap]

lemma rescaleMap_potential (r : ℝ) (X : R n → R (a + d)) (x : R n) (k : Fin d) :
    rescaleMap a d r X x (Fin.natAdd a k) = r⁻¹ * X (r • x) (Fin.natAdd a k) := by
  simp [rescaleMap]

lemma contDiff_rescaleMap {r : ℝ} {X : R n → R (a + d)} (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (rescaleMap a d r X) := by
  refine contDiff_pi.mpr fun idx => ?_
  refine Fin.addCases (fun i => ?_) (fun k => ?_) idx
  · have h1 : (fun x : R n => rescaleMap a d r X x (Fin.castAdd d i)) =
        fun x => X (r • x) (Fin.castAdd d i) := funext fun x => rescaleMap_weight r X x i
    rw [h1]
    exact ((contDiff_apply ℝ ℝ (Fin.castAdd d i)).comp hX).comp (contDiff_const.smul contDiff_id)
  · have h1 : (fun x : R n => rescaleMap a d r X x (Fin.natAdd a k)) =
        fun x => r⁻¹ * X (r • x) (Fin.natAdd a k) := funext fun x => rescaleMap_potential r X x k
    rw [h1]
    exact contDiff_const.mul
      (((contDiff_apply ℝ ℝ (Fin.natAdd a k)).comp hX).comp (contDiff_const.smul contDiff_id))

lemma reg_rescaleMap {r : ℝ} {X : R n → R (a + d)} {x : R n} (hX : Reg X (r • x)) :
    Reg (rescaleMap a d r X) x := by
  have hcont : ContinuousAt (fun y : R n => r • y) x :=
    (continuous_const.smul continuous_id).continuousAt
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ X (r • y) := hcont.eventually hX
  filter_upwards [hev] with y hy
  refine contDiffAt_pi.mpr fun idx => ?_
  refine Fin.addCases (fun i => ?_) (fun k => ?_) idx
  · have h1 : (fun z : R n => rescaleMap a d r X z (Fin.castAdd d i)) =
        fun z => X (r • z) (Fin.castAdd d i) := funext fun z => rescaleMap_weight r X z i
    rw [h1]
    exact ((contDiffAt_pi.mp hy (Fin.castAdd d i)).comp y
      (contDiffAt_const.smul contDiffAt_id))
  · have h1 : (fun z : R n => rescaleMap a d r X z (Fin.natAdd a k)) =
        fun z => r⁻¹ * X (r • z) (Fin.natAdd a k) := funext fun z => rescaleMap_potential r X z k
    rw [h1]
    exact contDiffAt_const.mul ((contDiffAt_pi.mp hy (Fin.natAdd a k)).comp y
      (contDiffAt_const.smul contDiffAt_id))

lemma zDeriv_rescaleMap {r : ℝ} (hr : r ≠ 0) {X : R n → R (a + d)} {x : R n}
    (hX : ContDiffAt ℝ ∞ X (r • x)) (k : Fin d) (i : Fin n) :
    zDeriv (rescaleMap a d r X) k i x = zDeriv X k i (r • x) := by
  have hdiff : DifferentiableAt ℝ (rescaleMap a d r X) x := by
    have hsm : ContDiffAt ℝ ∞ (rescaleMap a d r X) x := by
      refine contDiffAt_pi.mpr fun idx => ?_
      refine Fin.addCases (fun a₀ => ?_) (fun b₀ => ?_) idx
      · have h1 : (fun z : R n => rescaleMap a d r X z (Fin.castAdd d a₀)) =
            fun z => X (r • z) (Fin.castAdd d a₀) := funext fun z => rescaleMap_weight r X z a₀
        rw [h1]
        exact (contDiffAt_pi.mp hX (Fin.castAdd d a₀)).comp x (contDiffAt_const.smul contDiffAt_id)
      · have h1 : (fun z : R n => rescaleMap a d r X z (Fin.natAdd a b₀)) =
            fun z => r⁻¹ * X (r • z) (Fin.natAdd a b₀) := funext fun z => rescaleMap_potential r X z b₀
        rw [h1]
        exact contDiffAt_const.mul
          ((contDiffAt_pi.mp hX (Fin.natAdd a b₀)).comp x (contDiffAt_const.smul contDiffAt_id))
    exact hsm.differentiableAt (by simp)
  have hdX : DifferentiableAt ℝ X (r • x) := hX.differentiableAt (by simp)
  have hdXk : DifferentiableAt ℝ (fun y => X y (Fin.natAdd a k)) (r • x) :=
    (contDiffAt_pi.mp hX (Fin.natAdd a k)).differentiableAt (by simp)
  unfold zDeriv
  rw [← d1_eval_coord hdiff i (Fin.natAdd a k), ← d1_eval_coord hdX i (Fin.natAdd a k)]
  have hfn : (fun y => rescaleMap a d r X y (Fin.natAdd a k)) =
      fun y => r⁻¹ • ((fun z => X z (Fin.natAdd a k)) ((r • ContinuousLinearMap.id ℝ (R n)) y)) := by
    funext y; simp [rescaleMap_potential]
  rw [hfn, d1]
  have hcomp : fderiv ℝ (fun y => (fun z => X z (Fin.natAdd a k)) ((r • ContinuousLinearMap.id ℝ (R n)) y)) x =
      (fderiv ℝ (fun z => X z (Fin.natAdd a k)) (r • x)).comp (r • ContinuousLinearMap.id ℝ (R n)) := by
    have hL := (r • ContinuousLinearMap.id ℝ (R n)).hasFDerivAt (x := x)
    have h1 := hdXk.hasFDerivAt.comp x hL
    exact h1.fderiv
  have hsmul : fderiv ℝ (fun y => r⁻¹ • ((fun z => X z (Fin.natAdd a k)) ((r • ContinuousLinearMap.id ℝ (R n)) y))) x =
      r⁻¹ • fderiv ℝ (fun y => (fun z => X z (Fin.natAdd a k)) ((r • ContinuousLinearMap.id ℝ (R n)) y)) x :=
    fderiv_const_smul (hdXk.comp x (r • ContinuousLinearMap.id ℝ (R n)).differentiableAt) _
  rw [hsmul, hcomp]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, d1]
  rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]

lemma sqPhi_rescaleMap {c : Assignment a d} {r : ℝ} (hr : r ≠ 0) {X : R n → R (a + d)} {x : R n}
    (hX : ContDiffAt ℝ ∞ X (r • x)) :
    sqPhi c (rescaleMap a d r X) x = sqPhi c X (r • x) := by
  funext i j
  unfold sqPhi
  refine Finset.sum_congr rfl fun k _ => ?_
  have hw : wVal c (rescaleMap a d r X) k x = wVal c X k (r • x) := by
    unfold wVal; cases c k <;> simp [rescaleMap_weight]
  rw [hw, zDeriv_rescaleMap hr hX k i, zDeriv_rescaleMap hr hX k j]

end Rescaling

section ExponentialOp

variable {n a d : ℕ}

def expVal (c : Assignment a d) (X : R n → R (a + d)) (r : Fin d) (x : R n) : ℝ :=
  match c r with
  | none => 1
  | some i => Real.exp (2 * X x (Fin.castAdd d i))

def expPhi (c : Assignment a d) (X : R n → R (a + d)) (x : R n) : Mat n :=
  fun i j => ∑ r : Fin d, expVal c X r x * (zDeriv X r i x * zDeriv X r j x)

def expVar (c : Assignment a d) (X V : R n → R (a + d)) (x : R n) : Mat n :=
  fun i j =>
    ∑ r : Fin d, expVal c X r x *
      (2 * wVar c V r x * (zDeriv X r i x * zDeriv X r j x) +
       (zDeriv X r i x * zDeriv V r j x + zDeriv X r j x * zDeriv V r i x))

lemma expPhi_symm (c : Assignment a d) (X : R n → R (a + d)) (x : R n) :
    IsSymMat (expPhi c X x) := by
  intro i j; unfold expPhi; exact Finset.sum_congr rfl fun r _ => by ring

lemma expVar_symm (c : Assignment a d) (X V : R n → R (a + d)) (x : R n) :
    IsSymMat (expVar c X V x) := by
  intro i j; unfold expVar; exact Finset.sum_congr rfl fun r _ => by ring

lemma reg_expVal {c : Assignment a d} {X : R n → R (a + d)} {x : R n} (hX : Reg X x) (r : Fin d) :
    Reg (expVal c X r) x := by
  unfold expVal
  cases c r with
  | none => exact Filter.Eventually.of_forall fun _ => contDiffAt_const
  | some i =>
    exact (reg_coord hX (Fin.castAdd d i)).mono fun _ hy =>
      Real.contDiff_exp.contDiffAt.comp _ (contDiffAt_const.mul hy)

lemma reg_expPhi {c : Assignment a d} {X : R n → R (a + d)} {x : R n} (hX : Reg X x) :
    Reg (expPhi c X) x :=
  reg_pi fun i => reg_pi fun j => reg_finset_sum Finset.univ fun r _ =>
    reg_mul_real (reg_expVal hX r) (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j))

lemma reg_expVar {c : Assignment a d} {X V : R n → R (a + d)} {x : R n}
    (hX : Reg X x) (hV : Reg V x) : Reg (expVar c X V) x :=
  reg_pi fun i => reg_pi fun j => reg_finset_sum Finset.univ fun r _ =>
    reg_mul_real (reg_expVal hX r)
      ((reg_mul_real (reg_const_smul_fun 2 (reg_wVar hV r))
          (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j))).add
        ((reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hV r j)).add
          (reg_mul_real (reg_zDeriv hX r j) (reg_zDeriv hV r i))))

def compConst : ℕ → ℝ
  | 0 => 1
  | m + 1 => 2 ^ m * compConst m

lemma one_le_compConst (m : ℕ) : 1 ≤ compConst m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    unfold compConst
    have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith

lemma compConst_mono {a b : ℕ} (h : a ≤ b) : compConst a ≤ compConst b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    unfold compConst
    have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ compConst m := zero_le_one.trans (one_le_compConst m)
    nlinarith

lemma norm_iteratedFDeriv_comp_real_growth {k j : ℕ} {f : R n → ℝ} {x : R n} {B t : ℝ}
    (hf : Reg f x) (hB : 1 ≤ B) (ht : 1 ≤ t) (h : Growth k j f x B t)
    (m : ℕ) (hm : m ≤ k + j) :
    ∀ {u : ℝ → ℝ} {C : ℝ}, ContDiff ℝ ∞ u → Control m u (f x) C →
      ‖iteratedFDeriv ℝ m (u ∘ f) x‖ ≤ compConst m * C * B ^ m * t ^ (m - k) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u C hu hC
    have hC0 : 0 ≤ C := hC.nonneg
    cases m with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Function.comp_apply, Nat.zero_sub, pow_zero, pow_zero,
        compConst, one_mul, mul_one, mul_one]
      simpa [norm_iteratedFDeriv_zero] using hC 0 le_rfl
    | succ m =>
      have hfd_eq : fderiv ℝ (u ∘ f) =ᶠ[𝓝 x] fun y => deriv u (f y) • fderiv ℝ f y := by
        filter_upwards [hf] with y hy
        have h1 : HasDerivAt u (deriv u (f y)) (f y) :=
          (hu.differentiable (by simp) (f y)).hasDerivAt
        have h2 : HasFDerivAt f (fderiv ℝ f y) y := (hy.differentiableAt (by simp)).hasFDerivAt
        exact (h1.comp_hasFDerivAt y h2).fderiv
      rw [← norm_iteratedFDeriv_fderiv, (hfd_eq.iteratedFDeriv ℝ m).eq_of_nhds]
      have hdu_sm : ContDiff ℝ ∞ (deriv u) := by
        have heq : deriv u = fun y => fderiv ℝ u y 1 := funext fun y => (fderiv_deriv (f := u) (x := y)).symm
        rw [heq]
        exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hu.fderiv_right (m := ∞) (by simp))
      let L : ℝ →L[ℝ] (R n →L[ℝ] ℝ) →L[ℝ] (R n →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
      have hL : ‖L‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg r) fun v => ?_
        change ‖r • v‖ ≤ ‖r‖ * ‖v‖
        rw [norm_smul]
      have hbil := L.norm_iteratedFDeriv_le_of_bilinear
        (hdu_sm.contDiffAt.comp x hf.atPt) (hf.atPt.fderiv_right (m := ∞) (by simp)) (n := m) (by simp)
      refine hbil.trans ?_
      have hdu_ctrl (a : ℕ) (ha : a ≤ m) : Control a (deriv u) (f x) C := by
        intro i hi
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ',
          ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hC (i + 1) (by omega)
      have hterm (a : ℕ) (ha : a ∈ Finset.range (m + 1)) :
          (m.choose a : ℝ) * ‖iteratedFDeriv ℝ a (deriv u ∘ f) x‖ *
            ‖iteratedFDeriv ℝ (m - a) (fderiv ℝ f) x‖ ≤
          (m.choose a : ℝ) * (compConst m * C * B ^ (m + 1) * t ^ (m + 1 - k)) := by
        have ha' : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have h1 := ih a (Nat.lt_succ_of_le ha') (by omega) hdu_sm (hdu_ctrl a ha')
        have h2 : ‖iteratedFDeriv ℝ (m - a) (fderiv ℝ f) x‖ ≤ B * t ^ (m - a + 1 - k) := by
          rw [norm_iteratedFDeriv_fderiv]
          exact h (m - a + 1) (by omega)
        have hcm : compConst a ≤ compConst m := compConst_mono ha'
        have hBp : B ^ (a + 1) ≤ B ^ (m + 1) := pow_le_pow_right₀ hB (by omega)
        have htp : t ^ ((a - k) + (m - a + 1 - k)) ≤ t ^ (m + 1 - k) :=
          pow_le_pow_right₀ ht (by omega)
        have hcm0 : 0 ≤ compConst a := zero_le_one.trans (one_le_compConst a)
        have hprod : ‖iteratedFDeriv ℝ a (deriv u ∘ f) x‖ *
            ‖iteratedFDeriv ℝ (m - a) (fderiv ℝ f) x‖ ≤
            compConst m * C * B ^ (m + 1) * t ^ (m + 1 - k) := by
          calc
            ‖iteratedFDeriv ℝ a (deriv u ∘ f) x‖ * ‖iteratedFDeriv ℝ (m - a) (fderiv ℝ f) x‖
                ≤ (compConst a * C * B ^ a * t ^ (a - k)) * (B * t ^ (m - a + 1 - k)) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = compConst a * C * B ^ (a + 1) * t ^ ((a - k) + (m - a + 1 - k)) := by
                  rw [pow_succ, pow_add]; ring
            _ ≤ compConst m * C * B ^ (m + 1) * t ^ (m + 1 - k) := by
                  gcongr
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
      calc
        ‖L‖ * ∑ a ∈ Finset.range (m + 1), (m.choose a : ℝ) *
            ‖iteratedFDeriv ℝ a (deriv u ∘ f) x‖ * ‖iteratedFDeriv ℝ (m - a) (fderiv ℝ f) x‖
            ≤ 1 * ∑ a ∈ Finset.range (m + 1),
                (m.choose a : ℝ) * (compConst m * C * B ^ (m + 1) * t ^ (m + 1 - k)) := by
              refine mul_le_mul hL (Finset.sum_le_sum hterm)
                (Finset.sum_nonneg fun _ _ => by positivity) zero_le_one
        _ = compConst (m + 1) * C * B ^ (m + 1) * t ^ (m + 1 - k) := by
              rw [one_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
                Nat.cast_pow, Nat.cast_ofNat, compConst]
              ring

lemma growth_comp_real {k j : ℕ} {u : ℝ → ℝ} {f : R n → ℝ} {x : R n} {B C t : ℝ}
    (hu : ContDiff ℝ ∞ u) (hf : Reg f x) (hB : 1 ≤ B) (ht : 1 ≤ t)
    (hC : Control (k + j) u (f x) C) (h : Growth k j f x B t) :
    Growth k j (u ∘ f) x (compConst (k + j) * C * B ^ (k + j)) t := by
  intro m hm
  have h1 := norm_iteratedFDeriv_comp_real_growth hf hB ht h m hm hu (hC.mono hm le_rfl)
  have hcm : compConst m ≤ compConst (k + j) := compConst_mono hm
  have hBp : B ^ m ≤ B ^ (k + j) := pow_le_pow_right₀ hB hm
  have hC0 : 0 ≤ C := hC.nonneg
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hcm0 : 0 ≤ compConst m := zero_le_one.trans (one_le_compConst m)
  refine h1.trans ?_
  gcongr

lemma exp2_control (m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y : ℝ, ‖y‖ ≤ B → Control m (fun u : ℝ => Real.exp (2 * u)) y C := by
  have hK : IsCompact (Metric.closedBall (0 : ℝ) B) := isCompact_closedBall 0 B
  obtain ⟨C, hC, H⟩ := compact_control hK
    (fun y _ => (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt) m
  exact ⟨C, hC, fun y hy => H y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)⟩

def exp2Quad : ℝ → ℝ :=
  fun v => ∑' m : ℕ, (4 * (2 : ℝ) ^ m / ((m + 2).factorial : ℝ)) * v ^ m

lemma hasFPowerSeriesOnBall_exp2Quad :
    HasFPowerSeriesOnBall exp2Quad
      (FormalMultilinearSeries.ofScalars ℝ (fun m : ℕ => 4 * (2 : ℝ) ^ m / ((m + 2).factorial : ℝ)))
      0 ⊤ := by
  refine ⟨?_, ENNReal.top_pos, ?_⟩
  · refine le_antisymm le_top ?_
    refine le_of_forall_pos_lt_add fun r _ => ?_
    refine FormalMultilinearSeries.le_radius_of_bound_nnreal _
      ⟨Real.exp (2 * r) * 4, by positivity⟩ fun m => ?_
    rw [FormalMultilinearSeries.norm_ofScalars]
    simp only [Real.norm_eq_abs]
    have hfac : ((2 * r) ^ m / (m.factorial : ℝ)) ≤ Real.exp (2 * r) :=
      Real.pow_div_factorial_le_exp (2 * r) (by positivity) m
    have hle : (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    rw [abs_of_nonneg (by positivity)]
    calc
      4 * (2 : ℝ) ^ m / ((m + 2).factorial : ℝ) * r ^ m
          = 4 * ((2 * r) ^ m / ((m + 2).factorial : ℝ)) := by rw [mul_pow]; ring
      _ ≤ 4 * ((2 * r) ^ m / (m.factorial : ℝ)) := by
            gcongr
      _ ≤ 4 * Real.exp (2 * r) := by gcongr
      _ = Real.exp (2 * r) * 4 := by ring
  · intro y _
    have hsum : HasSum (fun m : ℕ => (4 * (2 : ℝ) ^ m / ((m + 2).factorial : ℝ)) * y ^ m)
        (exp2Quad y) := by
      unfold exp2Quad
      refine Summable.hasSum ?_
      have hdom : Summable (fun m : ℕ => 4 * ((2 * |y|) ^ m / (m.factorial : ℝ))) :=
        (Real.summable_pow_div_factorial (2 * |y|)).mul_left 4
      refine Summable.of_norm_bounded hdom fun m => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by positivity)]
      have hle : (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      calc
        4 * 2 ^ m / ((m + 2).factorial : ℝ) * |y| ^ m
            = 4 * ((2 * |y|) ^ m / ((m + 2).factorial : ℝ)) := by rw [mul_pow]; ring
        _ ≤ 4 * ((2 * |y|) ^ m / (m.factorial : ℝ)) := by gcongr
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hsum

lemma contDiff_exp2Quad : ContDiff ℝ ∞ exp2Quad :=
  hasFPowerSeriesOnBall_exp2Quad.analyticOnNhd.contDiffOn.contDiff (by simp)

lemma exp2_taylor_eq (v : ℝ) : Real.exp (2 * v) - 1 - 2 * v = v ^ 2 * exp2Quad v := by
  have hexp : HasSum (fun m : ℕ => (2 * v) ^ m / (m.factorial : ℝ)) (Real.exp (2 * v)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (2 * v)
  have hshift := (hasSum_nat_add_iff' 2).mpr hexp
  have hfin : ∑ i ∈ Finset.range 2, (2 * v) ^ i / (i.factorial : ℝ) = 1 + 2 * v := by
    simp [Finset.sum_range_succ]
  rw [hfin] at hshift
  have hterm (m : ℕ) : (2 * v) ^ (m + 2) / ((m + 2).factorial : ℝ) =
      v ^ 2 * ((4 * (2 : ℝ) ^ m / ((m + 2).factorial : ℝ)) * v ^ m) := by
    rw [mul_pow, pow_add, pow_add]
    ring
  have hsum' : HasSum (fun m : ℕ => v ^ 2 * ((4 * (2 : ℝ) ^ m / ((m + 2).factorial : ℝ)) * v ^ m))
      (Real.exp (2 * v) - (1 + 2 * v)) := by
    simpa only [hterm] using hshift
  have hq : HasSum (fun m : ℕ => (4 * (2 : ℝ) ^ m / ((m + 2).factorial : ℝ)) * v ^ m) (exp2Quad v) := by
    have h1 := hasFPowerSeriesOnBall_exp2Quad.hasSum (y := v) (by simp)
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using h1
  have hmul := hq.mul_left (v ^ 2)
  have heq := hsum'.unique hmul
  linarith

def expRemTerm (c : Assignment a d) (X Y : R n → R (a + d)) (r : Fin d) (i j : Fin n) (x : R n) : ℝ :=
  expVal c X r x *
    ((wVar c Y r x * wVar c Y r x) * exp2Quad (wVar c Y r x) * (zDeriv X r i x * zDeriv X r j x) +
     (2 * wVar c Y r x + (wVar c Y r x * wVar c Y r x) * exp2Quad (wVar c Y r x)) *
       (zDeriv X r i x * zDeriv Y r j x + zDeriv Y r i x * zDeriv X r j x) +
     (1 + 2 * wVar c Y r x + (wVar c Y r x * wVar c Y r x) * exp2Quad (wVar c Y r x)) *
       (zDeriv Y r i x * zDeriv Y r j x))

def expRem (c : Assignment a d) (X Y : R n → R (a + d)) (x : R n) : Mat n :=
  fun i j => ∑ r : Fin d, expRemTerm c X Y r i j x

lemma exp_add_decomp (c : Assignment a d) (X Y : R n → R (a + d)) (r : Fin d) (x : R n) :
    expVal c (X + Y) r x =
      expVal c X r x * (1 + 2 * wVar c Y r x + (wVar c Y r x * wVar c Y r x) * exp2Quad (wVar c Y r x)) := by
  unfold expVal wVar
  cases c r with
  | none => simp
  | some i =>
    simp only [Pi.add_apply]
    have h1 : Real.exp (2 * (X x (Fin.castAdd d i) + Y x (Fin.castAdd d i))) =
        Real.exp (2 * X x (Fin.castAdd d i)) * Real.exp (2 * Y x (Fin.castAdd d i)) := by
      rw [mul_add, Real.exp_add]
    rw [h1]
    have h2 := exp2_taylor_eq (Y x (Fin.castAdd d i))
    have h3 : Real.exp (2 * Y x (Fin.castAdd d i)) =
        1 + 2 * Y x (Fin.castAdd d i) + (Y x (Fin.castAdd d i) * Y x (Fin.castAdd d i)) *
          exp2Quad (Y x (Fin.castAdd d i)) := by
      linarith [sq (Y x (Fin.castAdd d i))]
    rw [h3]

lemma reg_expRemTerm {c : Assignment a d} {X Y : R n → R (a + d)} {x : R n}
    (hX : Reg X x) (hY : Reg Y x) (r : Fin d) (i j : Fin n) :
    Reg (expRemTerm c X Y r i j) x := by
  have heX := reg_expVal (c := c) hX r
  have hwY := reg_wVar (c := c) hY r
  have hqY : Reg (fun y => exp2Quad (wVar c Y r y)) x :=
    hwY.mono fun _ hy => contDiff_exp2Quad.contDiffAt.comp _ hy
  have hzXi := reg_zDeriv hX r i
  have hzXj := reg_zDeriv hX r j
  have hzYi := reg_zDeriv hY r i
  have hzYj := reg_zDeriv hY r j
  have hq2 := reg_mul_real (reg_mul_real hwY hwY) hqY
  have h1 := reg_mul_real hq2 (reg_mul_real hzXi hzXj)
  have h2 := reg_mul_real ((reg_const_smul_fun 2 hwY).add hq2)
    ((reg_mul_real hzXi hzYj).add (reg_mul_real hzYi hzXj))
  have h3 := reg_mul_real
    (((Filter.Eventually.of_forall fun _ => contDiffAt_const).add (reg_const_smul_fun 2 hwY)).add hq2)
    (reg_mul_real hzYi hzYj)
  exact reg_mul_real heX ((h1.add h2).add h3)

lemma reg_expRem {c : Assignment a d} {X Y : R n → R (a + d)} {x : R n}
    (hX : Reg X x) (hY : Reg Y x) : Reg (expRem c X Y) x :=
  reg_pi fun i => reg_pi fun j => reg_finset_sum Finset.univ fun r _ => reg_expRemTerm hX hY r i j

lemma control_comp_real {k : ℕ} {u : ℝ → ℝ} {f : R n → ℝ} {x : R n} {B C : ℝ}
    (hu : ContDiff ℝ ∞ u) (hf : Reg f x) (hB : 1 ≤ B)
    (hC : Control k u (f x) C) (h : Control k f x B) :
    Control k (u ∘ f) x (compConst k * C * B ^ k) := by
  have hg := growth_comp_real (j := 0) hu hf hB le_rfl (by simpa using hC) (h.growth (j := 0) le_rfl)
  simpa using hg.low

lemma growth_expVal {k j : ℕ} {c : Assignment a d} {X : R n → R (a + d)} {x : R n} {B C t : ℝ}
    (hX : Reg X x) (hB : 1 ≤ B) (ht : 1 ≤ t)
    (hC : ∀ y : ℝ, ‖y‖ ≤ B → Control (k + j) (fun u : ℝ => Real.exp (2 * u)) y C) (hC1 : 1 ≤ C)
    (h : Growth (k + 1) j X x B t) (r : Fin d) :
    Growth k j (expVal c X r) x (compConst (k + j) * C * B ^ (k + j)) t := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hfac : (1 : ℝ) ≤ compConst (k + j) := one_le_compConst (k + j)
  have hbig : 1 ≤ compConst (k + j) * C * B ^ (k + j) := by
    have hpow : 1 ≤ B ^ (k + j) := one_le_pow₀ hB
    nlinarith
  unfold expVal
  cases c r with
  | none => exact growth_const_one hbig ht
  | some i =>
    have hf := growth_coord hX (h.mono ht (Nat.le_add_right k 1) (by omega) le_rfl) (Fin.castAdd d i)
    have hnorm : ‖X x (Fin.castAdd d i)‖ ≤ B := by
      have h0 := hf.low 0 (Nat.zero_le k)
      simpa [norm_iteratedFDeriv_zero] using h0
    exact growth_comp_real (u := fun u : ℝ => Real.exp (2 * u))
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
      (reg_coord hX (Fin.castAdd d i)) hB ht (hC _ hnorm) hf

def expOp (c : Assignment a d) : NonlinearOp n (a + d) 1 (Mat n) where
  phi := expPhi c
  variation := expVar c
  Valid := IsSymMat
  valid_sub := fun ha hb i j => by simp only [Pi.sub_apply, ha i j, hb i j]
  valid_add := fun ha hb i j => by simp only [Pi.add_apply, ha i j, hb i j]
  valid_phi := fun _ => expPhi_symm c _ _
  reg_phi := fun hX => reg_expPhi hX
  local_phi := fun {X Y x} hXY => by
    funext i j
    unfold expPhi
    refine Finset.sum_congr rfl fun r _ => ?_
    have h0 : X x = Y x := hXY.eq_of_nhds
    have he : expVal c X r x = expVal c Y r x := by
      unfold expVal; cases c r <;> simp [h0]
    have hzi : zDeriv X r i x = zDeriv Y r i x := by unfold zDeriv; rw [d1_congr hXY i]
    have hzj : zDeriv X r j x = zDeriv Y r j x := by unfold zDeriv; rw [d1_congr hXY j]
    rw [he, hzi, hzj]
  growth_phi := fun k j B hB => by
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    obtain ⟨Ce, hCe1, hCe⟩ := exp2_control (k + j) B hB0
    let M0 : ℝ := compConst (k + j) * Ce * B ^ (k + j)
    let M : ℝ := (d : ℝ) * (2 ^ (k + j) * M0 * (2 ^ (k + j) * B * B))
    have hM0 : 0 ≤ M := by
      have : 0 ≤ Ce := zero_le_one.trans hCe1
      have : 0 ≤ compConst (k + j) := zero_le_one.trans (one_le_compConst _)
      dsimp only [M, M0]; positivity
    refine ⟨M, hM0, fun {X x t} hX ht hg => ?_⟩
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    refine growth_pi (reg_expPhi hX) hM0 ht0 fun i =>
      growth_pi (reg_pi fun j' => reg_finset_sum Finset.univ fun r _ =>
        reg_mul_real (reg_expVal hX r) (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j')))
        hM0 ht0 fun j' => ?_
    have hsum := growth_finset_sum (B := 2 ^ (k + j) * M0 * (2 ^ (k + j) * B * B))
      (Finset.univ : Finset (Fin d))
      (fun r _ => reg_mul_real (reg_expVal hX r)
        (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j')))
      (by have : 0 ≤ Ce := zero_le_one.trans hCe1; have : 0 ≤ compConst (k + j) := zero_le_one.trans (one_le_compConst _); dsimp only [M0]; positivity) ht0
      (fun r _ => growth_mul_real (reg_expVal hX r)
        (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j'))
        (growth_expVal hX hB ht hCe hCe1 hg r)
        (growth_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j')
          (growth_zDeriv hX hg r i) (growth_zDeriv hX hg r j') ht) ht)
    simpa [expPhi, M, Finset.card_fin] using hsum
  step_bound := fun k B hB => by
    let B1 : ℝ := max B 1
    have hB1 : 1 ≤ B1 := le_max_right B 1
    have hB10 : 0 ≤ B1 := zero_le_one.trans hB1
    obtain ⟨Ce, hCe1, hCe⟩ := exp2_control k B1 hB10
    have hK1 : IsCompact (Metric.closedBall (0 : ℝ) 1) := isCompact_closedBall 0 1
    obtain ⟨Cq, hCq1, hCq⟩ := compact_control hK1 (fun y _ => contDiff_exp2Quad.contDiffAt) k
    have hCe0 : 0 ≤ Ce := zero_le_one.trans hCe1
    have hCq0 : 0 ≤ Cq := zero_le_one.trans hCq1
    have hcc0 : 0 ≤ compConst k := zero_le_one.trans (one_le_compConst k)
    let Ee : ℝ := compConst k * Ce * B1 ^ k
    let Eq : ℝ := compConst k * Cq * (1 : ℝ) ^ k
    have hEe0 : 0 ≤ Ee := by positivity
    have hEq0 : 0 ≤ Eq := by positivity
    let K1 : ℝ := (d : ℝ) * (2 ^ k * Ee * (2 * (2 ^ k) ^ 2 * B1 ^ 2 + 2 * (2 ^ k * B1)))
    let K2 : ℝ := (d : ℝ) * (2 ^ k * Ee *
      ((2 ^ k) ^ 3 * Eq * B1 ^ 2 +
       2 ^ k * (2 + 2 ^ k * (2 ^ k * 1 * 1) * Eq) * (2 * (2 ^ k * B1)) +
       2 ^ k * (1 + 2 + 2 ^ k * (2 ^ k * 1 * 1) * Eq) * (2 ^ k)))
    let M : ℝ := max K1 K2
    refine ⟨M, le_trans (by positivity) (le_max_left K1 K2), ?_⟩
    intro X Y V h x C D hX hY hV heq hXB hYC hC1 hVD
    have hC0 : 0 ≤ C := hYC.nonneg
    have hD0 : 0 ≤ D := hVD.nonneg
    have hXB1 : Control (k + 1) X x B1 := hXB.mono le_rfl (le_max_left B 1)
    have hstep : h - expPhi c (X + Y) =ᶠ[𝓝 x] expVar c X (V - Y) - expRem c X Y := by
      filter_upwards [hX, hY, hV, heq] with y hx hy hv hxy
      have hdX := hx.differentiableAt (by simp)
      have hdY := hy.differentiableAt (by simp)
      have hdV := hv.differentiableAt (by simp)
      funext i j
      have hxy' : expVar c X V y i j = h y i j - expPhi c X y i j :=
        congrFun (congrFun hxy i) j
      have hlin_sub : expVar c X (V - Y) y i j = expVar c X V y i j - expVar c X Y y i j := by
        unfold expVar
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [wVar_sub, zDeriv_sub hdV hdY, zDeriv_sub hdV hdY]; ring
      have hexp : expPhi c (X + Y) y i j = expPhi c X y i j + expVar c X Y y i j + expRem c X Y y i j := by
        unfold expPhi expVar expRem expRemTerm
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [exp_add_decomp, zDeriv_add hdX hdY, zDeriv_add hdX hdY]; ring
      change h y i j - expPhi c (X + Y) y i j = expVar c X (V - Y) y i j - expRem c X Y y i j
      rw [hexp, hlin_sub, hxy']; ring
    have heX (r : Fin d) : Control k (expVal c X r) x Ee := by
      have hg := growth_expVal (j := 0) hX hB1 le_rfl (by simpa using hCe) hCe1
        (hXB1.growth (j := 0) le_rfl) r
      simpa [Ee] using hg.low
    have hvar : Control k (expVar c X (V - Y)) x (K1 * D) := by
      refine control_pi (reg_expVar hX (hV.sub hY)) (by positivity) fun i =>
        control_pi (reg_pi fun j => reg_finset_sum Finset.univ fun r _ =>
          reg_mul_real (reg_expVal hX r)
            ((reg_mul_real (reg_const_smul_fun 2 (reg_wVar (hV.sub hY) r))
                (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j))).add
              ((reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv (hV.sub hY) r j)).add
                (reg_mul_real (reg_zDeriv hX r j) (reg_zDeriv (hV.sub hY) r i)))))
          (by positivity) fun j => ?_
      have hsum := control_finset_sum
        (B := 2 ^ k * Ee * (2 * (2 ^ k) ^ 2 * B1 ^ 2 + 2 * (2 ^ k * B1)) * D)
        (Finset.univ : Finset (Fin d))
        (fun r _ => reg_mul_real (reg_expVal hX r)
          ((reg_mul_real (reg_const_smul_fun 2 (reg_wVar (hV.sub hY) r))
              (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j))).add
            ((reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv (hV.sub hY) r j)).add
              (reg_mul_real (reg_zDeriv hX r j) (reg_zDeriv (hV.sub hY) r i)))))
        (by positivity)
        (fun r _ => by
          have hw := control_const_smul_fun 2 (reg_wVar (hV.sub hY) r)
            (control_wVar (hV.sub hY) hVD r)
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hw
          have hzz := control_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j)
            (control_zDeriv hX hXB1 r i) (control_zDeriv hX hXB1 r j)
          have t1 := control_mul_real (reg_const_smul_fun 2 (reg_wVar (hV.sub hY) r))
            (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j)) hw hzz
          have t2 := control_mul_real (reg_zDeriv hX r i) (reg_zDeriv (hV.sub hY) r j)
            (control_zDeriv hX hXB1 r i) (control_zDeriv (hV.sub hY) hVD r j)
          have t3 := control_mul_real (reg_zDeriv hX r j) (reg_zDeriv (hV.sub hY) r i)
            (control_zDeriv hX hXB1 r j) (control_zDeriv (hV.sub hY) hVD r i)
          have rt1 := reg_mul_real (reg_const_smul_fun 2 (reg_wVar (hV.sub hY) r))
            (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j))
          have rt2 := reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv (hV.sub hY) r j)
          have rt3 := reg_mul_real (reg_zDeriv hX r j) (reg_zDeriv (hV.sub hY) r i)
          have t23 := t2.add t3 rt2.atPt rt3.atPt
          have tall := t1.add t23 rt1.atPt (rt2.add rt3).atPt
          have hmul := control_mul_real (reg_expVal hX r) (rt1.add (rt2.add rt3)) (heX r) tall
          exact hmul.mono le_rfl (le_of_eq (by ring)))
      refine hsum.mono le_rfl ?_
      rw [Finset.card_fin]; dsimp only [K1]; exact le_of_eq (by ring)
    have hrem : Control k (expRem c X Y) x (K2 * C ^ 2) := by
      refine control_pi (reg_expRem hX hY) (by positivity) fun i =>
        control_pi (reg_pi fun j => reg_finset_sum Finset.univ fun r _ => reg_expRemTerm hX hY r i j)
          (by positivity) fun j => ?_
      have hsum := control_finset_sum
        (B := 2 ^ k * Ee *
          ((2 ^ k) ^ 3 * Eq * B1 ^ 2 +
           2 ^ k * (2 + 2 ^ k * (2 ^ k * 1 * 1) * Eq) * (2 * (2 ^ k * B1)) +
           2 ^ k * (1 + 2 + 2 ^ k * (2 ^ k * 1 * 1) * Eq) * (2 ^ k)) * C ^ 2)
        (Finset.univ : Finset (Fin d))
        (fun r _ => reg_expRemTerm hX hY r i j) (by positivity)
        (fun r _ => by
          have rwY := reg_wVar (c := c) hY r
          have hwY := control_wVar hY hYC r
          have hwY1 : Control k (wVar c Y r) x 1 := hwY.mono le_rfl hC1
          have hnormY : ‖wVar c Y r x‖ ≤ 1 := by
            have h0 := hwY1 0 (Nat.zero_le k)
            simpa [norm_iteratedFDeriv_zero] using h0
          have hqY : Control k (fun y => exp2Quad (wVar c Y r y)) x Eq :=
            control_comp_real contDiff_exp2Quad rwY le_rfl
              (hCq _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hnormY)) hwY1
          have rqY : Reg (fun y => exp2Quad (wVar c Y r y)) x :=
            rwY.mono fun _ hy => contDiff_exp2Quad.contDiffAt.comp _ hy
          have rsq := reg_mul_real rwY rwY
          have csq := control_mul_real rwY rwY hwY hwY
          have rq2 := reg_mul_real rsq rqY
          have cq2 := control_mul_real rsq rqY csq hqY
          have cq2_1 : Control k (fun y => (wVar c Y r y * wVar c Y r y) * exp2Quad (wVar c Y r y)) x
              (2 ^ k * (2 ^ k * 1 * 1) * Eq * C) := by
            refine cq2.mono le_rfl ?_
            have hCsq : C * C ≤ C := by nlinarith
            have : 2 ^ k * (2 ^ k * C * C) * Eq = 2 ^ k * (2 ^ k * 1 * 1) * Eq * (C * C) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hCsq (by positivity)
          have cq2_0 : Control k (fun y => (wVar c Y r y * wVar c Y r y) * exp2Quad (wVar c Y r y)) x
              (2 ^ k * (2 ^ k * 1 * 1) * Eq) := by
            refine cq2_1.mono le_rfl ?_
            have := mul_le_mul_of_nonneg_left hC1 (show 0 ≤ 2 ^ k * (2 ^ k * 1 * 1) * Eq by positivity)
            linarith
          have rzXi := reg_zDeriv hX r i
          have rzXj := reg_zDeriv hX r j
          have rzYi := reg_zDeriv hY r i
          have rzYj := reg_zDeriv hY r j
          have czXi := control_zDeriv hX hXB1 r i
          have czXj := control_zDeriv hX hXB1 r j
          have czYi := control_zDeriv hY hYC r i
          have czYj := control_zDeriv hY hYC r j
          have r1 := reg_mul_real rq2 (reg_mul_real rzXi rzXj)
          have c1 := (control_mul_real rq2 (reg_mul_real rzXi rzXj) cq2
            (control_mul_real rzXi rzXj czXi czXj)).mono le_rfl (le_of_eq (by ring))
          have r2a := (reg_const_smul_fun 2 rwY).add rq2
          have c2a := ((control_const_smul_fun 2 rwY hwY).mono le_rfl
            (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)])).add cq2_1
              (reg_const_smul_fun 2 rwY).atPt rq2.atPt
          have r2b := (reg_mul_real rzXi rzYj).add (reg_mul_real rzYi rzXj)
          have c2b := (control_mul_real rzXi rzYj czXi czYj).add
            (control_mul_real rzYi rzXj czYi czXj)
            (reg_mul_real rzXi rzYj).atPt (reg_mul_real rzYi rzXj).atPt
          have r2 := reg_mul_real r2a r2b
          have c2 := (control_mul_real r2a r2b c2a c2b).mono le_rfl (le_of_eq (by ring))
          have r1const : Reg (fun _ : R n => (1 : ℝ)) x :=
            Filter.Eventually.of_forall fun _ => contDiffAt_const
          have c1const : Control k (fun _ : R n => (1 : ℝ)) x 1 :=
            (growth_const_one (j := 0) le_rfl le_rfl).low
          have r3a := (r1const.add (reg_const_smul_fun 2 rwY)).add rq2
          have c3a := (c1const.add ((control_const_smul_fun 2 rwY hwY1).mono le_rfl
            (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]))
            r1const.atPt (reg_const_smul_fun 2 rwY).atPt).add cq2_0
            (r1const.add (reg_const_smul_fun 2 rwY)).atPt rq2.atPt
          have r3b := reg_mul_real rzYi rzYj
          have c3b := control_mul_real rzYi rzYj czYi czYj
          have r3 := reg_mul_real r3a r3b
          have c3 := (control_mul_real r3a r3b c3a c3b).mono le_rfl (le_of_eq (by ring))
          have tall := (c1.add c2 r1.atPt r2.atPt).add c3 (r1.add r2).atPt r3.atPt
          have hmul := control_mul_real (reg_expVal hX r) ((r1.add r2).add r3) (heX r) tall
          exact hmul.mono le_rfl (le_of_eq (by ring)))
      refine hsum.mono le_rfl ?_
      rw [Finset.card_fin]; dsimp only [K2]; exact le_of_eq (by ring)
    have hsub := hvar.sub hrem (reg_expVar hX (hV.sub hY)).atPt (reg_expRem hX hY).atPt
    refine (hsub.congr hstep.symm).mono le_rfl ?_
    have hm1 : K1 * D ≤ M * D := mul_le_mul_of_nonneg_right (le_max_left K1 K2) hD0
    have hm2 : K2 * C ^ 2 ≤ M * C ^ 2 := mul_le_mul_of_nonneg_right (le_max_right K1 K2) (sq_nonneg C)
    linarith
  limit_phi := fun {X u u_lim x} hX hu hulim htend => by
    have h0_tend (idx : Fin (a + d)) :
        Tendsto (fun m => (X + u m) x idx) atTop (𝓝 ((X + u_lim) x idx)) := by
      have hf0 := htend 0 (Nat.zero_le 1)
      have hconv : Tendsto (fun m => iteratedFDeriv ℝ 0 (u m) x 0 idx) atTop
          (𝓝 (iteratedFDeriv ℝ 0 u_lim x 0 idx)) :=
        ((continuous_apply idx).comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => R n) (R (a + d))
          0).continuous).continuousAt.tendsto.comp hf0
      simpa [iteratedFDeriv_zero_apply] using tendsto_const_nhds.add hconv
    have he_tend (r : Fin d) :
        Tendsto (fun m => expVal c (X + u m) r x) atTop (𝓝 (expVal c (X + u_lim) r x)) := by
      unfold expVal
      cases c r with
      | none => exact tendsto_const_nhds
      | some i =>
        exact Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul (h0_tend (Fin.castAdd d i)))
    have hz_tend (r : Fin d) (l : Fin n) :
        Tendsto (fun m => zDeriv (X + u m) r l x) atTop (𝓝 (zDeriv (X + u_lim) r l x)) := by
      have hf1 := htend 1 le_rfl
      have hconv : Tendsto (fun m => iteratedFDeriv ℝ 1 (u m) x ![basisVector l] (Fin.natAdd a r)) atTop
          (𝓝 (iteratedFDeriv ℝ 1 u_lim x ![basisVector l] (Fin.natAdd a r))) :=
        ((continuous_apply (Fin.natAdd a r)).comp
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => R n) (R (a + d))
            ![basisVector l]).continuous).continuousAt.tendsto.comp hf1
      have heq (v : R n → R (a + d)) (hv : ContDiff ℝ ∞ v) :
          zDeriv (X + v) r l x = zDeriv X r l x +
            iteratedFDeriv ℝ 1 v x ![basisVector l] (Fin.natAdd a r) := by
        unfold zDeriv
        rw [d1_add (hX.atPt.differentiableAt (by simp)) (hv.contDiffAt.differentiableAt (by simp)),
          Pi.add_apply]
        congr 1; unfold d1; rw [iteratedFDeriv_one_apply]
      simpa only [heq _ (hu _), heq _ hulim] using tendsto_const_nhds.add hconv
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    unfold expPhi
    exact tendsto_finset_sum Finset.univ fun r _ =>
      (he_tend r).mul ((hz_tend r i).mul (hz_tend r j))

end ExponentialOp

end ConformalDecomposition
end
