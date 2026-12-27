module

public import SquareGap.Range.OverlapCheck
public import SquareGap.Range.Statement
public import SquareGap.FrozenCube
public import SquareGap.TimePrice

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

namespace Results.YMSquareBound.Range

theorem range_of_prices {B l₀ l₁ t₀ t₁ : ℝ} (p : Prices B l₀ l₁ t₀ t₁) : WilsonRange B :=
  fun hβ hB ha => volume_gap_of_near_cube hβ (near_cube_mono (frozen_near_cube p) hB) ha

namespace Grid

variable {n : ℕ} {τ : Table n}

def Rows (τ : Table n) : Prop :=
  ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → Overlap.check τ ![i, j, k, l] = true

lemma relabel_six {u v : Fin 4 → Fin 4 → ℕ} (a : ∀ i j, u i j = u j i) (d : ∀ i j, v i j = v j i)
    (σ : Equiv.Perm (Fin 4)) (h : ∀ i j, i ≠ j → u i j = v (σ i) (σ j)) (i j : Fin 4) :
    mirror u i j = mirror v (σ i) (σ j) := by
  by_cases ij : i = j
  · subst j
    have diag : ∀ (f : Fin 4 → Fin 4 → ℕ) k, mirror f k k = 0 := by
      intro f k
      fin_cases k <;> rfl
    rw [diag, diag]
  rw [mirror_of a ij, mirror_of d (σ.injective.ne ij), h _ _ ij]

lemma Rows.test {c : Fin 4 → Fin n} (r : Rows τ) (hc : Monotone c) :
    Overlap.verdict (mirror (τ.a c)) (mirror (τ.d c)) (τ.b c) (τ.w ∘ c) τ.g = true := by
  have t := r (c 0) (c 1) (c 2) (c 3) (hc (by decide)) (hc (by decide)) (hc (by decide))
  have e : ![c 0, c 1, c 2, c 3] = c := by funext i; fin_cases i <;> rfl
  rw [e] at t
  simp only [Overlap.check, store₁_eq, store₆_eq] at t
  exact t

lemma Rows.weighted {S : Fun (Fin 4)} (r : Rows τ) (w : ∀ i, τ.w i ≤ N)
    (c : Fin 4 → Fin n)
    (pairs : (layers S).Pairs (fun i j => unitRate (mirror (τ.a c) i j))
      (fun i j => unitRate (mirror (τ.d c) i j)) (fun i j l => unitRate (τ.b c i j (last i j l)))) :
    Weighted S (unitRate τ.g) (fun i => unitRate (τ.w (c i))) := by
  let σ := Tuple.sort c
  have good := r.test (show Monotone (c ∘ σ) from Tuple.monotone_sort c)
  obtain ⟨P, num⟩ := Overlap.sound (fun i => w ((c ∘ σ) i)) (mirror_comm _) (mirror_comm _)
    (τ.b_comm _) good
  refine Overlap.weighted pairs σ (P := P) (num.transport ?_ ?_ ?_)
  · funext i j
    exact congrArg unitRate (relabel_six (τ.a_comm (c ∘ σ)) (τ.a_comm c) σ (fun _ _ _ => rfl) i j)
  · funext i j
    refine congrArg unitRate (relabel_six (τ.d_comm (c ∘ σ)) (τ.d_comm c) σ (fun u z uz => ?_) i j)
    unfold Table.d Table.twin
    simp only [Function.comp_apply]
    rcases Table.rest_perm σ uz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    exact min_comm _ _
  · intro i j l ij il jl
    unfold Table.b
    simp only [Function.comp_apply, Table.last_perm σ ij il jl]

theorem Valid.loss (v : Valid τ) (r : Rows τ) (hn : 0 < n) (bot : τ.cut 0 = 0)
    (top : 5 * τ.β ≤ τ.cut (Fin.last n)) {h : Fin 4 → Fin 4 → ℝ} {b : ℝ} (hb : 0 ≤ b) (hbB : b ≤ unitRate τ.β)
    (hh : ∀ i, size h i ≤ 5 * unitRate τ.β) :
    HasLoss (squareAction b h) fun i => unitRate τ.l₀ + unitRate τ.l₁ * qnormSq (h i) := by
  have full : 5 * unitRate τ.β ≤ ((frac (τ.cut (Fin.last n)) : ℚ) : ℝ) := by
    rw [cast_unit]
    unfold unitRate
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast top) N_pos.le
  have existsIndex (i : Fin 4) := τ.exists_class bot (Real.sqrt_nonneg (qnormSq (h i))) ((hh i).trans full) hn
  choose c lo hi using existsIndex
  have cells := v.2.2.2.1
  have p := r.weighted (fun i => (cells i).1) c (v.ratings.pairs hb hbB lo hi)
  refine (p.loss (unitRate_nonneg _)).mono fun i => ?_
  have step : 1 - unitRate τ.g * (2 - unitRate (τ.w (c i))) ≤
      unitRate τ.l₀ + unitRate τ.l₁ * ((τ.lo (c i) : ℚ) : ℝ) ^ 2 := by
    simp only [← cast_unit]
    exact_mod_cast (cells (c i)).2.1
  have x0 : (0 : ℝ) ≤ (τ.lo (c i) : ℚ) := by exact_mod_cast Table.frac_nonneg _
  refine step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (unitRate_nonneg _)))
  exact (pow_le_pow_left₀ x0 (lo i) 2).trans_eq (Real.sq_sqrt (qnormSq_nonneg _))

theorem Valid.range (v : Valid τ) (r : Rows τ) (hn : 0 < n) (bot : τ.cut 0 = 0)
    (top : 5 * τ.β ≤ τ.cut (Fin.last n)) {t₀ t₁ : ℚ} {m : ℕ} (hm : 0 < m)
    (ht : 0 ≤ t₁) (hr : 5 * t₁ ≤ 7 * frac τ.l₁) (grid : GridOk (frac τ.β) t₀ t₁ m)
    (budget : 4 * (frac τ.l₀ + 25 * frac τ.l₁ * frac τ.β ^ 2) + 2 * (t₀ - 25 * t₁ * frac τ.β ^ 2) < 1) :
    WilsonRange (unitRate τ.β) := by
  apply range_of_prices (l₀ := unitRate τ.l₀) (l₁ := unitRate τ.l₁) (t₀ := t₀) (t₁ := t₁)
  refine ⟨unitRate_nonneg _, v.ratings.beta.trans (by norm_num), unitRate_nonneg _, unitRate_nonneg _, by exact_mod_cast ht,
    ?_, fun _ _ h₀ h₁ h₂ => v.loss r hn bot top h₀ h₁ h₂, ?_, ?_⟩
  · rw [← cast_unit]
    exact_mod_cast hr
  · rw [← cast_unit]
    exact fun _ _ h₀ h₁ h₂ h₃ => time_price hm ht grid h₀ h₁ h₂ h₃
  · simp only [← cast_unit]
    exact_mod_cast budget

end Grid

end Results.YMSquareBound.Range
