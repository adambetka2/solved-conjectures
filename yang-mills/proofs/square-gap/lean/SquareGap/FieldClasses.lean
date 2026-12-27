module

public import SquareGap.FibreLoss
public import SquareGap.SquareLevels

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open scoped RealInnerProductSpace
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

namespace Results.YMSquareBound

section Scalars

lemma cap_le {k c : ℝ} (hc : 0 < c) (h : (1 / c - 1) ^ 2 ≤ 9 + k ^ 2) : cap k ≤ c := by
  have h1 : 1 / c - 1 ≤ √(9 + k ^ 2) := (le_abs_self _).trans (Real.abs_le_sqrt h)
  unfold cap
  rw [div_le_iff₀ (by positivity)]
  have h2 : c * (1 / c) = 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]

lemma root_le {k s : ℝ} (hs : 0 < s) (h : (1 / s ^ 2 - 1) ^ 2 ≤ 9 + k ^ 2) : root k ≤ s := by
  unfold root
  rw [Real.sqrt_le_left hs.le]
  exact cap_le (by positivity) h

lemma root_half {k : ℝ} (hk : 0 ≤ k) : root k ≤ 1 / 2 := by
  unfold root
  rw [Real.sqrt_le_left (by norm_num)]
  have := cap_anti le_rfl hk
  rw [cap_zero] at this
  linarith

lemma drop_nonneg {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) : 0 ≤ drop b r := by
  unfold drop psiSU2'
  rcases (Real.sqrt_nonneg (r ^ 2 + b ^ 2)).eq_or_lt with h | h
  · rw [← h]; simp
  · have := mean_nonneg h; positivity

lemma drop_le {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) : drop b r ≤ b * r * cap √(r ^ 2 + b ^ 2) := by
  unfold drop psiSU2'
  rcases (Real.sqrt_nonneg (r ^ 2 + b ^ 2)).eq_or_lt with h | h
  · rw [← h]
    have := (cap_pos 0).le
    simp only [mul_zero, div_zero]; positivity
  · set k := √(r ^ 2 + b ^ 2)
    have h1 := mean_le h
    have h2 : su2Mean k / (2 * k) ≤ cap k / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hb hr)]

lemma cap_sqrt {x y : ℝ} : cap √(x ^ 2 + y ^ 2) = 1 / (1 + √(9 + (x ^ 2 + y ^ 2))) := by
  unfold cap; rw [Real.sq_sqrt (by positivity)]

lemma mul_cap_mono {x X y : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) : x * cap √(x ^ 2 + y ^ 2) ≤ X * cap √(X ^ 2 + y ^ 2) := by
  rw [cap_sqrt, cap_sqrt, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : x * √(9 + (X ^ 2 + y ^ 2)) ≤ X * √(9 + (x ^ 2 + y ^ 2)) := by
    have h0 : 0 ≤ X := hx.trans hX
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have : x ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hx hX 2
    nlinarith [sq_nonneg y, mul_nonneg (sub_nonneg.mpr this) (sq_nonneg y)]
  linarith

lemma drop_bound {B R T c : ℝ} (hc : 0 < c) (h : (1 / c - 1) ^ 2 ≤ 9 + (R ^ 2 + B ^ 2))
    (hT : B * R * c ≤ T) {b r : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hr : 0 ≤ r) (hrR : r ≤ R) : drop b r ≤ T := by
  have hB := hb.trans hbB
  have hR := hr.trans hrR
  refine (drop_le hb hr).trans (le_trans ?_ hT)
  have h1 : r * cap √(r ^ 2 + b ^ 2) ≤ R * cap √(R ^ 2 + b ^ 2) := mul_cap_mono hr hrR
  have h2 : b * cap √(b ^ 2 + R ^ 2) ≤ B * cap √(B ^ 2 + R ^ 2) := mul_cap_mono hb hbB
  have h3 : cap √(R ^ 2 + B ^ 2) ≤ c := by
    refine cap_le hc ?_
    rwa [Real.sq_sqrt (by positivity)]
  calc b * r * cap √(r ^ 2 + b ^ 2) = b * (r * cap √(r ^ 2 + b ^ 2)) := by ring
    _ ≤ b * (R * cap √(R ^ 2 + b ^ 2)) := mul_le_mul_of_nonneg_left h1 hb
    _ = R * (b * cap √(b ^ 2 + R ^ 2)) := by rw [add_comm]; ring
    _ ≤ R * (B * cap √(B ^ 2 + R ^ 2)) := mul_le_mul_of_nonneg_left h2 hR
    _ = B * R * cap √(R ^ 2 + B ^ 2) := by rw [add_comm]; ring
    _ ≤ B * R * c := mul_le_mul_of_nonneg_left h3 (mul_nonneg hB hR)

lemma turn_bound {R c : ℝ} (hc : 0 < c) (h : (1 / c - 1) ^ 2 ≤ 9 + R ^ 2) {θ r : ℝ} (hθ : 0 ≤ θ) (hr : 0 ≤ r)
    (hrR : r ≤ R) : drop θ r ≤ θ * (R * c) := by
  have h1 : cap √(r ^ 2 + θ ^ 2) ≤ cap r :=
    cap_anti hr (by rw [show r = √(r ^ 2) from (Real.sqrt_sq hr).symm]; exact Real.sqrt_le_sqrt (by
      rw [Real.sqrt_sq hr]; linarith [sq_nonneg θ]))
  have h2 : r * cap r ≤ R * cap R := by
    have := mul_cap_mono (y := 0) hr hrR
    simpa [Real.sqrt_sq hr, Real.sqrt_sq (hr.trans hrR)] using this
  calc drop θ r ≤ θ * r * cap √(r ^ 2 + θ ^ 2) := drop_le hθ hr
    _ ≤ θ * r * cap r := mul_le_mul_of_nonneg_left h1 (mul_nonneg hθ hr)
    _ = θ * (r * cap r) := by ring
    _ ≤ θ * (R * c) := mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left (cap_le hc h) (hr.trans hrR))) hθ

lemma bend_le {s w : ℝ} (hw : 0 ≤ w) (h : w ^ 2 ≤ 9 + s) : bend s ≤ 1 / (2 * (w + 3) * (1 + w) ^ 2) := by
  have h1 : w ≤ √(9 + s) := (le_abs_self w).trans (Real.abs_le_sqrt h)
  unfold bend
  gcongr

lemma bend_shift {x w b B r : ℝ} (hw : 0 ≤ w) (h : w ^ 2 ≤ 9 + max (x - B) 0 ^ 2) (hb : b ≤ B) (hx : x ≤ r) :
    bend ((r - b) ^ 2) ≤ 1 / (2 * (w + 3) * (1 + w) ^ 2) := by
  refine bend_le hw (h.trans ?_)
  have : max (x - B) 0 ^ 2 ≤ (r - b) ^ 2 := by
    rcases le_total (x - B) 0 with h1 | h1
    · rw [max_eq_right h1, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [max_eq_left h1]; exact pow_le_pow_left₀ h1 (by linarith) 2
  linarith

lemma sag_le {x u w b B r : ℝ} (x0 : 0 ≤ x) (hu : 0 ≤ u) (hw : 0 ≤ w) (h0 : u ^ 2 ≤ 9 + x ^ 2)
    (h : w ^ 2 ≤ 9 + max (x - B) 0 ^ 2) (hb : b ≤ B) (hx : x ≤ r) :
    sag b r ≤ 2 / 3 * (1 / (2 * (u + 3) * (1 + u) ^ 2)) + 1 / 3 * (1 / (2 * (w + 3) * (1 + w) ^ 2)) := by
  have h1 : bend (r ^ 2 + b ^ 2) ≤ 1 / (2 * (u + 3) * (1 + u) ^ 2) :=
    bend_le hu (h0.trans (by linarith [pow_le_pow_left₀ x0 hx 2, sq_nonneg b]))
  have h2 := bend_shift hw h hb hx
  unfold sag
  linarith

lemma wide_bound {t y : ℝ} (hy : 0 ≤ y) (h : 4 + t ^ 2 ≤ y ^ 2) : 1 / 4 + 3 / 4 * M2UB t ≤ 1 - 3 / (2 + y) := by
  have h1 : √(4 + t ^ 2) ≤ y := (Real.sqrt_le_left hy).mpr h
  have h2 : 4 / (2 + y) ≤ 4 / (2 + √(4 + t ^ 2)) := by gcongr
  unfold M2UB
  have h3 : 3 / (2 + y) = 3 / 4 * (4 / (2 + y)) := by ring
  rw [h3]; linarith

lemma gate {x b T r : ℝ} (hb : b ≤ T) (hx : x ≤ r) : max (x - T) 0 = 0 ∨ max (x - T) 0 + b ≤ r := by
  rcases le_total (x - T) 0 with h | h
  · exact Or.inl (max_eq_right h)
  · refine Or.inr ?_
    rw [max_eq_left h]; linarith

lemma root_lt {b x y : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) : b * (root (max x 0) * root (max y 0)) < 1 := by
  have h1 := root_half (le_max_right x 0)
  have h2 := root_half (le_max_right y 0)
  have p1 := root_pos (max x 0)
  have p2 := root_pos (max y 0)
  have h3 : root (max x 0) * root (max y 0) ≤ 1 / 2 * (1 / 2) := mul_le_mul h1 h2 p2.le (by norm_num)
  nlinarith [mul_pos p1 p2]

lemma prod_le {b β x y s t : ℝ} (hb : 0 ≤ b) (hbβ : b ≤ β) (hx : root x ≤ s) (hy : root y ≤ t) :
    b * (root x * root y) ≤ β * (s * t) :=
  mul_le_mul hbβ (mul_le_mul hx hy (root_pos y).le ((root_pos x).le.trans hx)) (mul_pos (root_pos _) (root_pos _)).le
    (hb.trans hbβ)

end Scalars

section Grades

structure Grade (β T U lo hi s₂ s₃ s₄ t mb e ww mm : ℝ) : Prop where
  root₂ : root (max (lo - β) 0) ≤ s₂
  root₃ : root (max (lo - T) 0) ≤ s₃
  root₄ : root (max (lo - U) 0) ≤ s₄
  drop₁ : ∀ b r, 0 ≤ b → b ≤ β → 0 ≤ r → r ≤ hi → drop b r ≤ t
  t_le : t ≤ T
  turn : ∀ θ r, 0 ≤ θ → 0 ≤ r → r ≤ hi → drop θ r ≤ θ * mb
  mb0 : 0 ≤ mb
  bend₁ : ∀ b r, 0 ≤ b → b ≤ β → 0 ≤ r → lo ≤ r → r ≤ hi → sag b r * (b * r) ^ 2 ≤ e
  bend₂ : ∀ θ r, 0 ≤ θ → θ ≤ T → 0 ≤ r → lo ≤ r → r ≤ hi → sag θ r * r ^ 2 ≤ ww
  ww0 : 0 ≤ ww
  wide : 1 / 4 + 3 / 4 * M2UB (hi + T) ≤ mm

def last (i j l : Fin 4) : Fin 4 := 2 - i - j - l

def fst (i j : Fin 4) : Fin 4 := if 0 ≠ i ∧ 0 ≠ j then 0 else if 1 ≠ i ∧ 1 ≠ j then 1 else 2

def snd (i j : Fin 4) : Fin 4 := if 3 ≠ i ∧ 3 ≠ j then 3 else if 2 ≠ i ∧ 2 ≠ j then 2 else 1

lemma last_spec : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l → last i j l ≠ i ∧ last i j l ≠ j ∧ last i j l ≠ l ∧
    ∀ e, e = i ∨ e = j ∨ e = l ∨ e = last i j l := by decide

lemma rest_spec : ∀ i j : Fin 4, i ≠ j → fst i j ≠ snd i j ∧ fst i j ≠ i ∧ fst i j ≠ j ∧ snd i j ≠ i ∧ snd i j ≠ j ∧
    ∀ e, e = i ∨ e = j ∨ e = fst i j ∨ e = snd i j := by decide

variable {β T U : ℝ} {lo hi s₂ s₃ s₄ t mb e ww mm : Fin 4 → ℝ}

def twice (s₄ t mb e ww mm : Fin 4 → ℝ) (i j k l : Fin 4) : ℝ :=
  blur (t k * mb l * (s₄ i * s₄ j)) (e k * mm l + t k ^ 2 * ww l)

theorem pairs_of_grades (g : ∀ i, Grade β T U (lo i) (hi i) (s₂ i) (s₃ i) (s₄ i) (t i) (mb i) (e i) (ww i) (mm i))
    (β1 : β ≤ 1) (T1 : T ≤ 1) (U1 : U ≤ 1) (U_ge : ∀ k l, t k * mb l ≤ U) (tiny₁ : ∀ k, e k + e k ^ 2 < 1)
    (tiny₂ : ∀ k l, (e k * mm l + t k ^ 2 * ww l) + (e k * mm l + t k ^ 2 * ww l) ^ 2 < 1)
    {b : ℝ} {h : Fin 4 → Fin 4 → ℝ} (hb : 0 ≤ b) (hbβ : b ≤ β) (low : ∀ i, lo i ≤ size h i) (high : ∀ i, size h i ≤ hi i) :
    (layers (squareAction b h)).Pairs (fun i j => β * (s₂ i * s₂ j))
      (fun i j => min (twice s₄ t mb e ww mm i j (fst i j) (snd i j)) (twice s₄ t mb e ww mm i j (snd i j) (fst i j)))
      (fun i j l => blur (t (last i j l) * (s₃ i * s₃ j)) (e (last i j l))) := by
  have z0 : ∀ i, 0 ≤ size h i := fun i => Real.sqrt_nonneg _
  have θ0 : ∀ k, 0 ≤ drop b (size h k) := fun k => drop_nonneg hb (z0 k)
  have θ1 : ∀ k, drop b (size h k) ≤ t k := fun k => (g k).drop₁ _ _ hb hbβ (z0 k) (high k)
  have θT : ∀ k, drop b (size h k) ≤ T := fun k => (θ1 k).trans (g k).t_le
  have t0 : ∀ k, 0 ≤ t k := fun k => (θ0 k).trans (θ1 k)
  have φ0 : ∀ k l, 0 ≤ drop (drop b (size h k)) (size h l) := fun k l => drop_nonneg (θ0 k) (z0 l)
  have φ1 : ∀ k l, drop (drop b (size h k)) (size h l) ≤ t k * mb l := fun k l =>
    ((g l).turn _ _ (θ0 k) (z0 l) (high l)).trans (mul_le_mul_of_nonneg_right (θ1 k) (g l).mb0)
  have p2 : ∀ i, 0 ≤ s₂ i := fun i => (root_pos _).le.trans (g i).root₂
  have p3 : ∀ i, 0 ≤ s₃ i := fun i => (root_pos _).le.trans (g i).root₃
  have p4 : ∀ i, 0 ≤ s₄ i := fun i => (root_pos _).le.trans (g i).root₄
  have ε0 : ∀ k, 0 ≤ sag b (size h k) * (b * size h k) ^ 2 := fun k => mul_nonneg (sag_nonneg _ _) (sq_nonneg _)
  have ε1 : ∀ k, sag b (size h k) * (b * size h k) ^ 2 ≤ e k := fun k =>
    (g k).bend₁ _ _ hb hbβ (z0 k) (low k) (high k)
  have e0 : ∀ k, 0 ≤ e k := fun k => (ε0 k).trans (ε1 k)
  have m0 : ∀ l, 0 ≤ mm l := fun l => le_trans (by have := M2UB_nonneg (h := hi l + T); positivity) (g l).wide
  have E0 : ∀ k l, 0 ≤ e k * mm l + t k ^ 2 * ww l := fun k l =>
    add_nonneg (mul_nonneg (e0 k) (m0 l)) (mul_nonneg (sq_nonneg _) (g l).ww0)
  have blur0 : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → y + y ^ 2 < 1 → 0 ≤ blur x y := fun {x y} hx hy h1 => by
    unfold blur; exact div_nonneg (by positivity) (by linarith)
  have once : ∀ i j k l : Fin 4, i ≠ j → k ≠ l → k ≠ i → k ≠ j → l ≠ i → l ≠ j →
      (∀ e, e = i ∨ e = j ∨ e = k ∨ e = l) →
      (layers (squareAction b h)).Bound ∅ i j (twice s₄ t mb e ww mm i j k l) := fun i j k l hij hkl hki hkj hli hlj all => by
    have h1 := bound_none (h := h) hb hij hkl hki hkj hli hlj all (θ0 k) (φ0 k l)
      (q := fun i => max (lo i - U) 0) (fun i => le_max_right _ _)
      (root_lt (φ0 k l) (((φ1 k l).trans (U_ge k l)).trans U1)) (fun i => gate ((φ1 k l).trans (U_ge k l)) (low i))
      (t := hi l + T) (add_le_add (high l) (θT k)) (e := e k * mm l + t k ^ 2 * ww l) (by
        refine add_le_add ?_ ?_
        · exact mul_le_mul (ε1 k) (g l).wide (by have := M2UB_nonneg (h := hi l + T); positivity) (e0 k)
        · have h2 := (g l).bend₂ _ _ (θ0 k) (θT k) (z0 l) (low l) (high l)
          have h3 : drop b (size h k) ^ 2 ≤ t k ^ 2 := pow_le_pow_left₀ (θ0 k) (θ1 k) 2
          calc _ = drop b (size h k) ^ 2 * (sag (drop b (size h k)) (size h l) * size h l ^ 2) := by ring
            _ ≤ _ := mul_le_mul h3 h2 (mul_nonneg (sag_nonneg _ _) (sq_nonneg _)) (sq_nonneg _)) (tiny₂ k l)
    exact h1.weaken (blur_mono (mul_nonneg (φ0 k l) (mul_pos (root_pos _) (root_pos _)).le)
      (prod_le (φ0 k l) (φ1 k l) (g i).root₄ (g j).root₄) (E0 k l) le_rfl (tiny₂ k l))
  refine ⟨fun i j => mul_nonneg (hb.trans hbβ) (mul_nonneg (p2 i) (p2 j)),
    fun i j l => blur0 (mul_nonneg (t0 _) (mul_nonneg (p3 i) (p3 j))) (e0 _) (tiny₁ _),
    fun i j => le_min (blur0 (mul_nonneg (mul_nonneg (t0 _) (g _).mb0) (mul_nonneg (p4 i) (p4 j))) (E0 _ _) (tiny₂ _ _))
      (blur0 (mul_nonneg (mul_nonneg (t0 _) (g _).mb0) (mul_nonneg (p4 i) (p4 j))) (E0 _ _) (tiny₂ _ _)), ?_, ?_, ?_⟩
  · intro i j hij
    refine (bound_two hb (k := fun i => max (lo i - β) 0) (fun i => le_max_right _ _) (fun i => gate hbβ (low i)) hij
      (root_lt hb (hbβ.trans β1))).weaken ?_
    exact prod_le hb hbβ (g i).root₂ (g j).root₂
  · intro i j l hij hil hjl
    obtain ⟨hki, hkj, hkl, all⟩ := last_spec i j l hij hil hjl
    set k := last i j l
    have sm : sag b (size h k) * (b * size h k) ^ 2 + (sag b (size h k) * (b * size h k) ^ 2) ^ 2 < 1 := by
      have := pow_le_pow_left₀ (ε0 k) (ε1 k) 2
      linarith [ε1 k, tiny₁ k]
    refine (bound_one (h := h) hb hij hil hjl hki hkj hkl all (θ0 k) (q := fun i => max (lo i - T) 0)
      (fun i => le_max_right _ _) (root_lt (θ0 k) ((θT k).trans T1)) (fun i => gate (θT k) (low i)) sm).weaken ?_
    exact blur_mono (mul_nonneg (θ0 k) (mul_pos (root_pos _) (root_pos _)).le)
      (prod_le (θ0 k) (θ1 k) (g i).root₃ (g j).root₃) (ε0 k) (ε1 k) (tiny₁ k)
  · intro i j hij
    obtain ⟨hkl, hki, hkj, hli, hlj, all⟩ := rest_spec i j hij
    rcases min_choice (twice s₄ t mb e ww mm i j (fst i j) (snd i j)) (twice s₄ t mb e ww mm i j (snd i j) (fst i j))
      with h1 | h1 <;> rw [h1]
    · exact once i j _ _ hij hkl hki hkj hli hlj all
    · exact once i j _ _ hij hkl.symm hli hlj hki hkj fun e => by rcases all e with h | h | h | h <;> simp [h]

end Grades

section Gap

lemma energy_lift (S : Fun (Fin 4)) (w : Fin 4 → ℝ) (F : State S) :
    (layers S).energy w (liftMap S F) = ∑ e, w e * (heatBath S).energy e F.un := by
  refine sum_congr rfl fun e _ => ?_
  have p : (layers S).P (Layers.others e) (liftMap S F) = liftMap S (show State S from avg S e F.un) := by
    refine proj_eq (fun d hd => ?_) fun W hW => ?_
    · have : d = e := by simpa [Layers.others] using hd
      rw [this]; exact avg_update _ _ _
    · have zero : (heatBath S).rest e W.un = 0 := by
        rw [HeatBath.rest_apply]
        exact sub_eq_zero.mpr (avg_of_indep _ (hW e (by simp [Layers.others]))).symm
      change (heatBath S).form ((heatBath S).rest e F.un) W.un = 0
      rw [HeatBath.rest_symm, zero, map_zero]
  rw [p, ← map_sub, ← real_inner_self_eq_norm_sq, inner_lift]; rfl

theorem weighted_of_pairs {S : Fun (Fin 4)} {a d : Fin 4 → Fin 4 → ℝ} {b : Fin 4 → Fin 4 → Fin 4 → ℝ}
    {A B r g : ℝ} {w K v : Fin 4 → ℝ} {Y μ : Fin 4 → Fin 4 → ℝ} (h : (layers S).Pairs a d b) (σ : Equiv.Perm (Fin 4))
    (num : Layers.Numbers (fun i j => a (σ i) (σ j)) (fun i j => d (σ i) (σ j)) (fun i j l => b (σ i) (σ j) (σ l))
      A B r g (fun i => w (σ i)) K v Y μ) (g0 : 0 ≤ g) : Weighted S g w := fun F => by
  have main := Layers.gap_of_pairs (h.relabel σ) num g0 (liftMap S (show State S from F))
  rw [Layers.energy_relabel, energy_lift, ← real_inner_self_eq_norm_sq] at main
  change g * (⟪liftMap S (show State S from F), liftMap S (show State S from F)⟫ -
    ⟪liftMap S (show State S from F), liftMap S (show State S from (1 : Fun (Fin 4)))⟫ ^ 2) ≤ _ at main
  rw [inner_lift, inner_lift] at main
  exact main

end Gap

end Results.YMSquareBound
