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
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    positivity

lemma control_const_zero {k : ℕ} {x : R n} {C : ℝ} (hC : 0 ≤ C) :
    Control k (fun _ : R n => (0 : ℝ)) x C := by
  intro m _
  cases m with
  | zero => simpa using hC
  | succ m =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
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
    reg_mul_real (reg_mul_real (reg_wVal (c := c) hX r) (reg_wVal (c := c) hX r))
      (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j))

lemma reg_sqVar {c : Assignment a d} {X V : R n → R (a + d)} {x : R n}
    (hX : Reg X x) (hV : Reg V x) : Reg (sqVar c X V) x :=
  reg_pi fun i => reg_pi fun j => reg_finset_sum Finset.univ fun r _ => by
    have h1 : Reg (fun y => 2 • (wVal c X r y * wVar c V r y * (zDeriv X r i y * zDeriv X r j y))) x := by
      have hm := reg_mul_real (reg_mul_real (reg_wVal (c := c) hX r) (reg_wVar (c := c) hV r))
        (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j))
      exact hm.mono fun _ hy => by simpa [nsmul_eq_mul] using contDiffAt_const.mul hy
    have h2 := reg_mul_real (reg_mul_real (reg_wVal (c := c) hX r) (reg_wVal (c := c) hX r))
      (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hV r j))
    have h3 := reg_mul_real (reg_mul_real (reg_wVal (c := c) hX r) (reg_wVal (c := c) hX r))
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
      reg_mul_real (reg_mul_real (reg_wVal (c := c) hX r) (reg_wVal (c := c) hX r))
        (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j'))) hM0 ht0 fun j' => ?_
  have hsum := growth_finset_sum (B := (2 ^ (k + j)) ^ 3 * B ^ 4)
    (Finset.univ : Finset (Fin d))
    (fun r _ => reg_mul_real (reg_mul_real (reg_wVal (c := c) hX r) (reg_wVal (c := c) hX r))
      (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j')))
    (by positivity) ht0
    (fun r _ => by
      have hm := growth_mul4 (reg_wVal (c := c) hX r) (reg_wVal (c := c) hX r)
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
        (reg_mul_real (reg_mul_real (reg_wVal (c := c) hX r) (reg_wVar (c := c) hV r))
          (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j))).mono fun _ hy => by
          simpa [nsmul_eq_mul] using contDiffAt_const.mul hy
      exact (h1.add (reg_mul_real (reg_mul_real (reg_wVal (c := c) hX r) (reg_wVal (c := c) hX r))
        (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hV r j)))).add
        (reg_mul_real (reg_mul_real (reg_wVal (c := c) hX r) (reg_wVal (c := c) hX r))
          (reg_mul_real (reg_zDeriv hV r i) (reg_zDeriv hX r j)))) hK0 fun j => ?_
  have hsum := control_finset_sum (B := 4 * (2 ^ k) ^ 3 * M ^ 3 * D)
    (Finset.univ : Finset (Fin d))
    (fun r _ => by
      have h1 : Reg (fun y => 2 • (wVal c X r y * wVar c V r y * (zDeriv X r i y * zDeriv X r j y))) x :=
        (reg_mul_real (reg_mul_real (reg_wVal (c := c) hX r) (reg_wVar (c := c) hV r))
          (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j))).mono fun _ hy => by
          simpa [nsmul_eq_mul] using contDiffAt_const.mul hy
      exact (h1.add (reg_mul_real (reg_mul_real (reg_wVal (c := c) hX r) (reg_wVal (c := c) hX r))
        (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hV r j)))).add
        (reg_mul_real (reg_mul_real (reg_wVal (c := c) hX r) (reg_wVal (c := c) hX r))
          (reg_mul_real (reg_zDeriv hV r i) (reg_zDeriv hX r j))))
    (by positivity)
    (fun r _ => by
      have hwX := control_wVal (c := c) hX hM1 hXM r
      have hwV := control_wVar (c := c) hV hD r
      have hzXi := control_zDeriv hX hXM r i
      have hzXj := control_zDeriv hX hXM r j
      have hzVi := control_zDeriv hV hD r i
      have hzVj := control_zDeriv hV hD r j
      have r1 := reg_mul_real (reg_mul_real (reg_wVal (c := c) hX r) (reg_wVar (c := c) hV r))
        (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hX r j))
      have r2 := reg_mul_real (reg_mul_real (reg_wVal (c := c) hX r) (reg_wVal (c := c) hX r))
        (reg_mul_real (reg_zDeriv hX r i) (reg_zDeriv hV r j))
      have r3 := reg_mul_real (reg_mul_real (reg_wVal (c := c) hX r) (reg_wVal (c := c) hX r))
        (reg_mul_real (reg_zDeriv hV r i) (reg_zDeriv hX r j))
      have c1 := control_const_smul_fun (2 : ℝ) r1
        (control_mul4 (reg_wVal (c := c) hX r) (reg_wVar (c := c) hV r) (reg_zDeriv hX r i) (reg_zDeriv hX r j)
          hwX hwV hzXi hzXj)
      have c1' : Control k (fun y => 2 • (wVal c X r y * wVar c V r y *
          (zDeriv X r i y * zDeriv X r j y))) x (2 * ((2 ^ k) ^ 3 * (M * D * M * M))) := by
        simpa [nsmul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using c1
      have c2 := control_mul4 (reg_wVal (c := c) hX r) (reg_wVal (c := c) hX r) (reg_zDeriv hX r i) (reg_zDeriv hV r j)
        hwX hwX hzXi hzVj
      have c3 := control_mul4 (reg_wVal (c := c) hX r) (reg_wVal (c := c) hX r) (reg_zDeriv hV r i) (reg_zDeriv hX r j)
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
      have hwX := control_wVal (c := c) hX hM1 hXM r
      have hwY := control_wVar (c := c) hY hC r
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
        (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)])
      have c3 := (control_const_smul_fun 2 (reg_mul_real (reg_mul_real rwX rwY) (reg_mul_real rzYi rzXj))
        (control_mul4 rwX rwY rzYi rzXj hwX hwY hzYi hzXj)).mono le_rfl
        (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)])
      have c4 := (control_mul4 rwX rwX rzYi rzYj hwX hwX hzYi hzYj).mono le_rfl
        (le_of_eq (by ring : (2 ^ k) ^ 3 * (M * M * C * C) = (2 ^ k) ^ 3 * M ^ 2 * C ^ 2))
      have c5 := (control_mul4 rwY rwY rzXi rzYj hwY hwY hzXi hzYj).mono le_rfl
        (show _ ≤ (2 ^ k) ^ 3 * M ^ 2 * C ^ 2 from by
          have h1 : (2 ^ k) ^ 3 * (C * C * M * C) = (2 ^ k) ^ 3 * M * C ^ 3 := by ring
          rw [h1]
          have h2 : (2 ^ k) ^ 3 * M * C ^ 3 ≤ (2 ^ k) ^ 3 * M * (M * C ^ 2) :=
            mul_le_mul_of_nonneg_left hC3 (by positivity)
          linarith [h2])
      have c6 := (control_mul4 rwY rwY rzYi rzXj hwY hwY hzYi hzXj).mono le_rfl
        (show _ ≤ (2 ^ k) ^ 3 * M ^ 2 * C ^ 2 from by
          have h1 : (2 ^ k) ^ 3 * (C * C * C * M) = (2 ^ k) ^ 3 * M * C ^ 3 := by ring
          rw [h1]
          have h2 : (2 ^ k) ^ 3 * M * C ^ 3 ≤ (2 ^ k) ^ 3 * M * (M * C ^ 2) :=
            mul_le_mul_of_nonneg_left hC3 (by positivity)
          linarith [h2])
      have c7 := (control_const_smul_fun 2 (reg_mul_real (reg_mul_real rwX rwY) (reg_mul_real rzYi rzYj))
        (control_mul4 rwX rwY rzYi rzYj hwX hwY hzYi hzYj)).mono le_rfl
        (show _ ≤ 2 * (2 ^ k) ^ 3 * M ^ 2 * C ^ 2 from by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h1 : 2 * ((2 ^ k) ^ 3 * (M * C * C * C)) = 2 * (2 ^ k) ^ 3 * M * C ^ 3 := by ring
          rw [h1]
          have h2 : 2 * (2 ^ k) ^ 3 * M * C ^ 3 ≤ 2 * (2 ^ k) ^ 3 * M * (M * C ^ 2) :=
            mul_le_mul_of_nonneg_left hC3 (by positivity)
          linarith [h2])
      have c8 := (control_mul4 rwY rwY rzYi rzYj hwY hwY hzYi hzYj).mono le_rfl
        (show _ ≤ (2 ^ k) ^ 3 * M ^ 2 * C ^ 2 from by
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
        rw [iteratedFDeriv_one_apply]; rfl
      simpa only [heq _ (hu _), heq _ hulim] using tendsto_const_nhds.add hconv
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    unfold sqPhi
    exact tendsto_finsetSum Finset.univ fun r _ =>
      ((hw_tend r).mul (hw_tend r)).mul ((hz_tend r i).mul (hz_tend r j))

end SquaredOp

end ConformalDecomposition
end
