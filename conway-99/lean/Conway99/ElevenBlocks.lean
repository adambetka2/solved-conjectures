module

public import Conway99.ShiftTrace
public import Mathlib.Data.ZMod.Basic

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module

lemma three_natural : ∀ {c a b : ℕ}, a^2 + b^2 = 3 * c^2 → c = 0 := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro a b e
    by_contra n
    have z : ∀ x y : ZMod 3, x^2 + y^2 = 0 → x = 0 ∧ y = 0 := by decide
    have t := congrArg (Nat.cast : ℕ → ZMod 3) e
    have three : (3 : ZMod 3) = 0 := rfl
    push_cast at t
    rw [three,zero_mul] at t
    obtain ⟨i,j⟩ := z _ _ t
    obtain ⟨u,rfl⟩ := (ZMod.natCast_eq_zero_iff _ 3).mp i
    obtain ⟨v,rfl⟩ := (ZMod.natCast_eq_zero_iff _ 3).mp j
    have k : c^2 = 3 * (u^2 + v^2) := by nlinarith
    obtain ⟨w,rfl⟩ := (show Nat.Prime 3 by norm_num).dvd_of_dvd_pow (Dvd.intro _ k.symm)
    have l : u^2 + v^2 = 3 * w^2 := by nlinarith
    have m := ih w (by omega) l
    omega

lemma three_rational {p q r s : ℚ} (e : p^2 + q^2 = 3 * (r^2 + s^2)) : r = 0 ∧ s = 0 := by
  by_contra n
  have d : 0 < r^2 + s^2 := by
    by_contra! d
    exact n ⟨by nlinarith [sq_nonneg r,sq_nonneg s],by nlinarith [sq_nonneg r,sq_nonneg s]⟩
  let a := (p * r + q * s) / (r^2 + s^2)
  let b := (p * s - q * r) / (r^2 + s^2)
  have g : a^2 + b^2 = 3 := by
    simp only [a,b]
    field_simp
    linear_combination (r^2 + s^2) * e
  have k : (a.num * b.den)^2 + (b.num * a.den)^2 = 3 * ((a.den * b.den : ℕ) : ℤ)^2 := by
    have i := Rat.num_div_den a
    have j := Rat.num_div_den b
    have x : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    have y : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
    rw [← i,← j] at g
    field_simp at g
    have w : ((a.num * b.den)^2 + (b.num * a.den)^2 : ℚ) = 3 * (a.den * b.den)^2 := by
      linear_combination g
    exact_mod_cast w
  have l : (a.num * b.den).natAbs^2 + (b.num * a.den).natAbs^2 = 3 * (a.den * b.den)^2 := by
    zify
    simpa only [sq_abs,Nat.cast_mul] using k
  exact (Nat.mul_ne_zero a.den_ne_zero b.den_ne_zero) (three_natural l)

lemma drop_one {W : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
    (U : Submodule ℚ W) (y : W →ₗ[ℚ] ℚ) :
    finrank ℚ U ≤ finrank ℚ ↥(U ⊓ LinearMap.ker y) + 1 := by
  have a := restrict_rank U y
  have b := (U.map y).finrank_le
  rw [finrank_self] at b
  omega

lemma eliminate {W : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W] (n : ℕ) :
    ∀ {Z : Type} [AddCommGroup Z] [Module ℚ Z] (y l : Fin n → W →ₗ[ℚ] ℚ) (r : W →ₗ[ℚ] Z),
      (∀ w, (∀ i, y i w = 0) → r w = 0 → w = 0) →
      ∃ U : Submodule ℚ W, finrank ℚ W ≤ finrank ℚ U + n ∧
        (∀ w ∈ U, ∀ i, (y i w)^2 = (l i w)^2) ∧ ∀ w ∈ U, r w = 0 → w = 0 := by
  induction n with
  | zero =>
    intro Z _ _ y l r e
    exact ⟨⊤,by rw [finrank_top]; omega,fun _ _ i => i.elim0,fun w _ q => e w (fun i => i.elim0) q⟩
  | succ n ih =>
    intro Z _ _ y l r e
    obtain ⟨U,a,b,c⟩ := ih (fun i => y i.succ) (fun i => l i.succ) (r.prod (y 0)) (by
      intro w i q
      have t := Prod.mk.inj (show (r w,y 0 w) = (0,0) from q)
      exact e w (Fin.cases t.2 i) t.1)
    have pick : ∃ s : ℚ, s^2 = 1 ∧ ∀ w ∈ U, y 0 w = s * l 0 w → r w = 0 → w = 0 := by
      by_contra! t
      obtain ⟨w,wu,wy,wr,wn⟩ := t 1 (by norm_num)
      obtain ⟨v,vu,vy,vr,vn⟩ := t (-1) (by norm_num)
      have nw : y 0 w ≠ 0 := fun q => wn (c w wu (Prod.ext wr q))
      have nv : y 0 v ≠ 0 := fun q => vn (c v vu (Prod.ext vr q))
      have z := c (y 0 v • w - y 0 w • v) (U.sub_mem (U.smul_mem _ wu) (U.smul_mem _ vu))
        (Prod.ext (by simp [wr,vr]) (by simp [mul_comm]))
      have k := congrArg (l 0) z
      simp only [map_sub,map_smul,smul_eq_mul,map_zero] at k
      have o : 2 * (y 0 v * y 0 w) = 0 := by linear_combination k + y 0 v * wy + y 0 w * vy
      exact (mul_ne_zero nv nw) (by linarith)
    obtain ⟨s,ss,sr⟩ := pick
    refine ⟨U ⊓ LinearMap.ker (y 0 - s • l 0),?_,?_,?_⟩
    · have d := drop_one U (y 0 - s • l 0)
      omega
    · rintro w ⟨wu,q⟩
      have t : y 0 w = s * l 0 w := by
        have k : y 0 w - s * l 0 w = 0 := q
        linarith
      refine Fin.cases ?_ (b w wu)
      rw [t,mul_pow,ss,one_mul]
    rintro w ⟨wu,q⟩
    have t : y 0 w = s * l 0 w := by
      have k : y 0 w - s * l 0 w = 0 := q
      linarith
    exact sr w wu t

abbrev BlockSpace := (Fin 11 → Fin 3 → ℚ) × ℚ

def entry (b : Fin 11) (i : Fin 3) : BlockSpace →ₗ[ℚ] ℚ where
  toFun w := w.1 b i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extra : BlockSpace →ₗ[ℚ] ℚ := LinearMap.snd ℚ _ _

def blockSum (b : Fin 11) : BlockSpace →ₗ[ℚ] ℚ := entry b 0 + entry b 1 + entry b 2

def blockGap (b : Fin 11) : BlockSpace →ₗ[ℚ] ℚ := entry b 0 - entry b 1

def blockRest (b : Fin 11) : BlockSpace →ₗ[ℚ] ℚ := entry b 0 + entry b 1 - (2 : ℚ) • entry b 2

def quad (a : Fin 4 → BlockSpace →ₗ[ℚ] ℚ) : Fin 4 → BlockSpace →ₗ[ℚ] ℚ :=
  ![a 0 + a 1 + a 2,a 0 - a 1 + a 3,a 0 - a 2 - a 3,a 1 - a 2 + a 3]

lemma quad_sum (a : Fin 4 → BlockSpace →ₗ[ℚ] ℚ) (w : BlockSpace) :
    ∑ i, (quad a i w)^2 = 3 * ∑ i, (a i w)^2 := by
  simp only [Fin.sum_univ_four,quad]
  simp
  ring

abbrev Slots := (Fin 11 ⊕ Unit) ⊕ (Fin 11 ⊕ (Fin 4 ⊕ (Fin 4 ⊕ Unit)))

def gapIndex : Fin 4 ⊕ (Fin 4 ⊕ Fin 3) → Fin 11
  | .inl i => ⟨i,by omega⟩
  | .inr (.inl i) => ⟨i + 4,by omega⟩
  | .inr (.inr i) => ⟨i + 8,by omega⟩

def slots : Slots → BlockSpace →ₗ[ℚ] ℚ
  | .inl (.inl b) => blockSum b + extra
  | .inl (.inr _) => extra - ∑ b, blockSum b
  | .inr (.inl b) => blockRest b
  | .inr (.inr (.inl i)) => quad (fun j => blockGap (gapIndex (.inl j))) i
  | .inr (.inr (.inr (.inl i))) => quad (fun j => blockGap (gapIndex (.inr (.inl j)))) i
  | .inr (.inr (.inr (.inr _))) => blockGap 8

lemma gap_total (w : BlockSpace) : ∑ b, (blockGap b w)^2 =
    ∑ i : Fin 4, (blockGap (gapIndex (.inl i)) w)^2 +
      ∑ i : Fin 4, (blockGap (gapIndex (.inr (.inl i))) w)^2 +
        ((blockGap 8 w)^2 + (blockGap 9 w)^2 + (blockGap 10 w)^2) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,gapIndex]
  simp only [add_zero]
  norm_num [Fin.succ]
  ring_nf

lemma block_total (w : BlockSpace) :
    (∑ b, blockSum b w)^2 + ∑ b, (6 * ∑ i, (entry b i w)^2 - (blockSum b w)^2) +
      12 * (extra w)^2 = ∑ b, (blockSum b w + extra w)^2 + (extra w - ∑ b, blockSum b w)^2 +
        ∑ b, (blockRest b w)^2 + 3 * ∑ b, (blockGap b w)^2 := by
  have a (b : Fin 11) : 6 * ∑ i, (entry b i w)^2 - (blockSum b w)^2 =
      (blockSum b w)^2 + (blockRest b w)^2 + 3 * (blockGap b w)^2 := by
    simp only [Fin.sum_univ_three,blockSum,blockRest,blockGap,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    ring
  have c : ∑ b, (blockSum b w + extra w)^2 =
      ∑ b, (blockSum b w)^2 + 2 * extra w * ∑ b, blockSum b w + 11 * (extra w)^2 := by
    simp only [add_sq,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_sum]
    push_cast
    congr 2
    exact sum_congr rfl fun _ _ => by ring
  simp only [a,sum_add_distrib,← mul_sum,c]
  ring

theorem eleven_blocks (l : Fin 33 → (Fin 11 → Fin 3 → ℚ) →ₗ[ℚ] ℚ)
    (e : ∀ x, ∑ j, (l j x)^2 = (∑ b, ∑ i, x b i)^2 +
      ∑ b, (6 * ∑ i, (x b i)^2 - (∑ i, x b i)^2)) : False := by
  let k : Slots ≃ Fin 32 := Fintype.equivFinOfCardEq (by simp [Slots])
  let q (i : Fin 31) : Fin 33 := ⟨i,by omega⟩
  let m : {s : Slots // s ≠ .inr (.inr (.inr (.inr ())))} ≃ Fin 31 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl]; simp [Slots])
  let t (s : Slots) : BlockSpace →ₗ[ℚ] ℚ :=
    if o : s ≠ .inr (.inr (.inr (.inr ()))) then
      (l (q (m ⟨s,o⟩))).comp (LinearMap.fst ℚ _ _) else (2 : ℚ) • extra
  obtain ⟨U,a,b,c⟩ := eliminate 32 (fun i => slots (k.symm i)) (fun i => t (k.symm i))
    ((blockGap 9).prod (blockGap 10)) (by
      intro w y z
      have y (s : Slots) : slots s w = 0 := by simpa using y (k s)
      have g9 : blockGap 9 w = 0 := congrArg Prod.fst z
      have g10 : blockGap 10 w = 0 := congrArg Prod.snd z
      have g8 : blockGap 8 w = 0 := y (.inr (.inr (.inr (.inr ()))))
      have u (a : Fin 4 → BlockSpace →ₗ[ℚ] ℚ) (o : ∀ i, quad a i w = 0) :
          ∑ i, (a i w)^2 = 0 := by
        have s := quad_sum a w
        simp only [o] at s
        norm_num at s
        linarith
      have g := gap_total w
      rw [u _ fun i => y (.inr (.inr (.inl i))),u _ fun i => y (.inr (.inr (.inr (.inl i)))),g8,g9,
        g10] at g
      norm_num at g
      have gz (b : Fin 11) : blockGap b w = 0 := by
        have n := (sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (blockGap b w)).mp g b (mem_univ b)
        exact pow_eq_zero_iff (by norm_num) |>.mp n
      have sz (b : Fin 11) : blockSum b w = -extra w := by
        have o : blockSum b w + extra w = 0 := y (.inl (.inl b))
        linarith
      have ez : extra w = 0 := by
        have o : extra w - (∑ b, blockSum b) w = 0 := y (.inl (.inr ()))
        rw [LinearMap.sum_apply] at o
        simp only [sz,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at o
        push_cast at o
        linarith
      refine Prod.ext (funext fun b => funext fun i => ?_) ez
      have o1 := sz b
      have o2 := gz b
      have o3 : blockRest b w = 0 := y (.inr (.inl b))
      rw [ez,neg_zero] at o1
      change w.1 b 0 + w.1 b 1 + w.1 b 2 = 0 at o1
      change w.1 b 0 - w.1 b 1 = 0 at o2
      change w.1 b 0 + w.1 b 1 - 2 * w.1 b 2 = 0 at o3
      change w.1 b i = 0
      fin_cases i
      · change w.1 b 0 = 0; linarith
      · change w.1 b 1 = 0; linarith
      change w.1 b 2 = 0
      linarith)
  have d : finrank ℚ BlockSpace = 34 := by
    rw [finrank_prod,finrank_pi_fintype]
    simp
  have p : 0 < finrank ℚ U := by omega
  obtain ⟨⟨w,wu⟩,wn⟩ := (finrank_pos_iff_exists_ne_zero (R := ℚ) (M := U)).mp p
  have wn : w ≠ 0 := fun o => wn (Subtype.ext o)
  have b (s : Slots) : (slots s w)^2 = (t s w)^2 := by simpa using b w wu (k s)
  have sum1 : ∑ s, (slots s w)^2 = ∑ s, (t s w)^2 := sum_congr rfl fun s _ => b s
  have sum2 : ∑ s, (t s w)^2 = ∑ i : Fin 31, (l (q i) w.1)^2 + (2 * extra w)^2 := by
    rw [← sum_filter_add_sum_filter_not univ
      (fun s : Slots => s ≠ .inr (.inr (.inr (.inr ()))))]
    congr 1
    · rw [← Equiv.sum_comp m fun i => (l (q i) w.1)^2]
      rw [sum_filter,← sum_filter,← sum_subtype_eq_sum_filter]
      refine sum_congr (by ext; simp) fun s _ => ?_
      simp only [t,dite_true,s.property,ne_eq,not_false_eq_true]
      rfl
    rw [show (univ.filter fun s : Slots => ¬s ≠ .inr (.inr (.inr (.inr ())))) =
      {.inr (.inr (.inr (.inr ())))} by ext; simp,sum_singleton]
    simp [t]
  have last := b (.inr (.inr (.inr (.inr ()))))
  have lt : (blockGap 8 w)^2 = (2 * extra w)^2 := by simpa [t,slots] using last
  have full := e w.1
  have split : ∑ j, (l j w.1)^2 = ∑ i : Fin 31, (l (q i) w.1)^2 + (l 31 w.1)^2 + (l 32 w.1)^2 := by
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    rfl
  have total := block_total w
  have slot : ∑ s, (slots s w)^2 = ∑ b, (blockSum b w + extra w)^2 +
      (extra w - ∑ b, blockSum b w)^2 + (∑ b, (blockRest b w)^2 +
        (3 * ∑ i : Fin 4, (blockGap (gapIndex (.inl i)) w)^2 +
          (3 * ∑ i : Fin 4, (blockGap (gapIndex (.inr (.inl i))) w)^2 + (blockGap 8 w)^2))) := by
    rw [← quad_sum,← quad_sum]
    simp only [Slots,Fintype.sum_sum_type,univ_unique,sum_singleton,slots,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.sum_apply]
  have shape : (∑ b, ∑ i, w.1 b i)^2 + ∑ b, (6 * ∑ i, (w.1 b i)^2 - (∑ i, w.1 b i)^2) =
      (∑ b, blockSum b w)^2 + ∑ b, (6 * ∑ i, (entry b i w)^2 - (blockSum b w)^2) := by
    have o (b : Fin 11) : blockSum b w = ∑ i, w.1 b i := by
      rw [Fin.sum_univ_three]; rfl
    simp only [o]
    rfl
  have g := gap_total w
  have final : (l 31 w.1)^2 + (l 32 w.1)^2 = 3 * ((blockGap 9 w)^2 + (blockGap 10 w)^2) := by
    rw [shape] at full
    rw [g] at total
    linarith
  obtain ⟨r,s⟩ := three_rational final
  exact wn (c w wu (Prod.ext r s))

end Conway99.Correspondence
