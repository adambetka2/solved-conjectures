module

public import HigherMetrics.Adjoint
public import HigherMetrics.LowerBound
public import HigherOrderPDE.HigherIsometric.Seed

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Module Matrix
open Gromov Gromov.Jets Gromov.Universal
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric

namespace HigherMetrics

section DeltaMI

variable {n : ℕ}

def deltaMI (β : MI n) (Y : Scalar n ℝ) : Scalar n ℝ :=
  fun a => Y (a + β)

lemma deltaMI_add (β : MI n) (Y₁ Y₂ : Scalar n ℝ) :
    deltaMI β (Y₁ + Y₂) = deltaMI β Y₁ + deltaMI β Y₂ := rfl

lemma deltaMI_smul (β : MI n) (c : ℝ) (Y : Scalar n ℝ) :
    deltaMI β (c • Y) = c • deltaMI β Y := rfl

lemma times_deltaMI_spike (f : Scalar n ℝ) (μ ρ β γ ν : MI n)
    (heq : ∀ k : Fin n, ν k + γ k = μ k + ρ k + β k) :
    times f (deltaMI β (spikeMI γ)) (μ + ρ) = (chooseMI (μ + ρ) ν : ℝ) * f ν := by
  by_cases hβγ : β ≤ γ
  · have hd : deltaMI β (spikeMI γ) = spikeMI (γ - β) := by
      funext a
      unfold deltaMI spikeMI
      have hiff : a + β = γ ↔ a = γ - β := by
        constructor
        · intro h; funext k
          have hk := congrFun h k
          have hle : β k ≤ γ k := hβγ k
          simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢; omega
        · intro h; funext k
          have hk := congrFun h k
          have hle : β k ≤ γ k := hβγ k
          simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢; omega
      simp [hiff]
    rw [hd, times_spike]
    have hle : γ - β ≤ μ + ρ := fun k => by
      change (γ - β) k ≤ (μ + ρ) k
      have h1 := heq k
      have h2 : β k ≤ γ k := hβγ k
      simp only [Pi.sub_apply, Pi.add_apply]; omega
    have hsub : (μ + ρ) - (γ - β) = ν := funext fun k => by
      have h1 := heq k
      have h2 : β k ≤ γ k := hβγ k
      simp only [Pi.sub_apply, Pi.add_apply]; omega
    simp [hle, hsub]
  · have hd : deltaMI β (spikeMI γ) = 0 := by
      funext a
      unfold deltaMI spikeMI
      have hne : a + β ≠ γ := fun h => hβγ fun k => by
        change β k ≤ γ k
        have hk := congrFun h k
        simp only [Pi.add_apply] at hk; omega
      simp [hne]
    have hnot : ¬ ν ≤ μ + ρ := fun h => hβγ fun k => by
      change β k ≤ γ k
      have h1 := heq k
      have h2 : ν k ≤ (μ + ρ) k := h k
      simp only [Pi.add_apply] at h2; omega
    rw [hd, times_zero_fun, chooseMI_eq_zero_of_not_le hnot, Nat.cast_zero, zero_mul]

lemma times_deltaMI_spike_eq_zero (f : Scalar n ℝ) (μ ρ β γ : MI n)
    (hzero : ∀ ν : MI n, (∀ k : Fin n, ν k + γ k = μ k + ρ k + β k) → f ν = 0) :
    times f (deltaMI β (spikeMI γ)) (μ + ρ) = 0 := by
  by_cases hβγ : β ≤ γ
  · have hd : deltaMI β (spikeMI γ) = spikeMI (γ - β) := by
      funext a
      unfold deltaMI spikeMI
      have hiff : a + β = γ ↔ a = γ - β := by
        constructor
        · intro h; funext k
          have hk := congrFun h k; have hle : β k ≤ γ k := hβγ k
          simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢; omega
        · intro h; funext k
          have hk := congrFun h k; have hle : β k ≤ γ k := hβγ k
          simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢; omega
      simp [hiff]
    rw [hd, times_spike]
    split_ifs with hle
    · have heq : ∀ k : Fin n, ((μ + ρ) - (γ - β)) k + γ k = μ k + ρ k + β k := fun k => by
        have h1 : (γ - β) k ≤ (μ + ρ) k := hle k
        have h2 : β k ≤ γ k := hβγ k
        simp only [Pi.sub_apply, Pi.add_apply] at h1 ⊢; omega
      rw [hzero _ heq, mul_zero]
    · rfl
  · have hd : deltaMI β (spikeMI γ) = 0 := by
      funext a
      unfold deltaMI spikeMI
      have hne : a + β ≠ γ := fun h => hβγ fun k => by
        change β k ≤ γ k
        have hk := congrFun h k
        simp only [Pi.add_apply] at hk; omega
      simp [hne]
    rw [hd, times_zero_fun]

end DeltaMI

section RealPencilM

variable {m n s q : ℕ}

abbrev DensityM (m n s : ℕ) := SlotM n m × Box n (s + m) → ℝ
abbrev OutputsM (n s q : ℕ) := Fin q × Box n s → ℝ

def extendM (e : DensityM m n s) (t : SlotM n m) : Scalar n ℝ :=
  fun α => if h : ∀ i : Fin n, α i < s + m then e (t, fun i => ⟨α i, h i⟩) else 0

def restrictM (m s : ℕ) (u : SlotT n (SlotM n m) → ℝ) : DensityM m n s :=
  fun p => u (p.1, coord p.2)

def valueMapM (m n s : ℕ) : DensityM m n s →ₗ[ℝ] (SlotM n m → ℝ) where
  toFun e t := extendM e t 0
  map_add' e₁ e₂ := by funext t; unfold extendM; split <;> simp
  map_smul' c e := by funext t; unfold extendM; split <;> simp

def revPsiM (e : DensityM m n s) : Scalar n ℝ →ₗ[ℝ] (Box n s → ℝ) where
  toFun Y α :=
    ∑ j : Fin m, psiMScalar j.1 *
      ∑ t : SymSlotP n (2 * (j.1 + 1)),
        ∑ σ : Equiv.Perm (Fin (2 * (j.1 + 1))),
          times (extendM e ⟨j, t⟩) (deltaMI (miOfTuple (leftHalf t σ)) Y)
            (coord α + miOfTuple (rightHalf t σ))
  map_add' Y₁ Y₂ := by
    funext α
    simp only [Pi.add_apply, deltaMI_add, times_add, Finset.sum_add_distrib, mul_add]
  map_smul' c Y := by
    funext α
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, deltaMI_smul, times_scale, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun σ _ => by ring

def A_PsiM (m n s q : ℕ) : Jet n (Fin q) ℝ →ₗ[ℝ] DensityM m n s →ₗ[ℝ] OutputsM n s q where
  toFun Z :=
    { toFun := fun e p => revPsiM e (Z p.1) p.2
      map_add' := fun e₁ e₂ => by
        funext ⟨r, α⟩
        have hext (t : SlotM n m) : extendM (e₁ + e₂) t = extendM e₁ t + extendM e₂ t := by
          funext a; by_cases h : ∀ i : Fin n, a i < s + m <;> simp [extendM, h]
        simp only [revPsiM, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, hext,
          times_add_left, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c e => by
        funext ⟨r, α⟩
        have hext (t : SlotM n m) : extendM (c • e) t = c • extendM e t := by
          funext a; by_cases h : ∀ i : Fin n, a i < s + m <;> simp [extendM, h]
        simp only [revPsiM, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, RingHom.id_apply,
          smul_eq_mul, hext, times_scale_left, ← Finset.mul_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  map_add' Z₁ Z₂ := by
    apply LinearMap.ext; intro e; funext ⟨r, α⟩
    change revPsiM e (Z₁ r + Z₂ r) α = revPsiM e (Z₁ r) α + revPsiM e (Z₂ r) α
    rw [map_add]; rfl
  map_smul' c Z := by
    apply LinearMap.ext; intro e; funext ⟨r, α⟩
    change revPsiM e (c • Z r) α = c * revPsiM e (Z r) α
    rw [map_smul]; rfl

def polyDeltaM (e : DensityM m n s) (K : ℕ) (Δ : Fin n → ℤ) : MvPolynomial (Fin n) ℝ :=
  ∑ j : Fin m,
    if _ : K ≤ 2 * (j.1 + 1) then
      MvPolynomial.C (psiMScalar j.1) *
        ∑ t : SymSlotP n (2 * (j.1 + 1)),
          ∑ tν : SymSlotP n (2 * (j.1 + 1) - K),
            if (fun k : Fin n => (miOfSlot t k : ℤ) - (miOfSlot tν k : ℤ)) = Δ then
              MvPolynomial.C (extendM e ⟨j, t⟩ (miOfSlot tν)) *
                ∑ σ : Equiv.Perm (Fin (2 * (j.1 + 1))),
                  shiftPoly (miOfTuple (rightHalf t σ)) (choosePoly (miOfSlot tν))
            else 0
    else 0

lemma polyDeltaM_totalDegree_le (e : DensityM m n s) (K : ℕ) (Δ : Fin n → ℤ) :
    (polyDeltaM e K Δ).totalDegree ≤ 2 * m - K := by
  unfold polyDeltaM
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
  split_ifs with hK
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine MvPolynomial.totalDegree_finsetSum_le fun t _ => ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun tν _ => ?_
    split_ifs
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
      refine (shiftPoly_totalDegree_le _ _).trans ((choosePoly_totalDegree_le _).trans ?_)
      rw [deg_miOfSlot]
      have hj := j.isLt
      omega
    · simp
  · simp

lemma max_gap_exists (e : DensityM m n s) (he : valueMapM m n s e ≠ 0) :
    ∃ K : ℕ, 2 ≤ K ∧ K ≤ 2 * m ∧
      (∀ (j : Fin m) (t : SymSlotP n (2 * (j.1 + 1))) (ν : MI n),
        extendM e ⟨j, t⟩ ν ≠ 0 → (2 * (j.1 + 1) : ℤ) - (deg ν : ℤ) ≤ (K : ℤ)) ∧
      (∃ (j : Fin m) (t : SymSlotP n (2 * (j.1 + 1))) (ν : MI n),
        extendM e ⟨j, t⟩ ν ≠ 0 ∧ (2 * (j.1 + 1) : ℤ) - (deg ν : ℤ) = (K : ℤ)) := by
  classical
  have hex0 : ∃ t : SlotM n m, extendM e t 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact he (funext hall)
  obtain ⟨⟨j₀, t₀⟩, hne0⟩ := hex0
  let S : Finset (SlotM n m × Box n (s + m)) :=
    Finset.univ.filter fun p => e p ≠ 0
  have h0_mem : (⟨j₀, t₀⟩, (fun _ => ⟨0, by have := j₀.isLt; omega⟩ : Box n (s + m))) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold extendM at hne0
    have hlt : ∀ i : Fin n, (0 : MI n) i < s + m := fun _ => by
      change 0 < s + m; have := j₀.isLt; omega
    rw [dite_eq_left hlt] at hne0
    exact hne0
  let gapVal : SlotM n m × Box n (s + m) → ℤ :=
    fun p => (2 * (p.1.1.1 + 1) : ℤ) - (deg (coord p.2) : ℤ)
  obtain ⟨pMax, hpMax_mem, hpMax_ge⟩ := S.exists_max_image gapVal ⟨_, h0_mem⟩
  have hK_ge2 : (2 : ℤ) ≤ gapVal pMax := by
    have hle := hpMax_ge _ h0_mem
    have h0g : gapVal (⟨j₀, t₀⟩, fun _ => ⟨0, by have := j₀.isLt; omega⟩) =
        (2 * (j₀.1 + 1) : ℤ) := by
      unfold gapVal coord deg
      simp
    rw [h0g] at hle
    omega
  have hK_le : gapVal pMax ≤ (2 * m : ℤ) := by
    have hj := pMax.1.1.isLt
    unfold gapVal
    omega
  let K : ℕ := (gapVal pMax).toNat
  have hKz : (K : ℤ) = gapVal pMax := Int.toNat_of_nonneg (by omega)
  refine ⟨K, by omega, by omega, ?_, ?_⟩
  · intro j t ν hν
    unfold extendM at hν
    by_cases hlt : ∀ i : Fin n, ν i < s + m
    · rw [dite_eq_left hlt] at hν
      let α : Box n (s + m) := fun i => ⟨ν i, hlt i⟩
      have hmem : (⟨j, t⟩, α) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν⟩
      have hle := hpMax_ge _ hmem
      have hca : coord α = ν := funext fun _ => rfl
      rw [hKz]
      simpa [gapVal, hca] using hle
    · rw [dite_eq_right hlt] at hν
      exact absurd rfl hν
  · refine ⟨pMax.1.1, pMax.1.2, coord pMax.2, ?_, hKz.symm⟩
    have hne : e pMax ≠ 0 := (Finset.mem_filter.mp hpMax_mem).2
    unfold extendM
    have hlt : ∀ i : Fin n, coord pMax.2 i < s + m := fun i => (pMax.2 i).isLt
    rw [dite_eq_left hlt]
    simpa [coord] using hne

lemma revPsiM_spike_eq_zero_of_deg_lt (e : DensityM m n s) (K : ℕ)
    (hmax : ∀ (j : Fin m) (t : SymSlotP n (2 * (j.1 + 1))) (ν : MI n),
      extendM e ⟨j, t⟩ ν ≠ 0 → (2 * (j.1 + 1) : ℤ) - (deg ν : ℤ) ≤ (K : ℤ))
    (α : Box n s) (γ : MI n) (hdeg : deg (coord α) + K < deg γ) :
    revPsiM e (spikeMI γ) α = 0 := by
  unfold revPsiM
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [mul_eq_zero]; right
  refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun σ _ => ?_
  refine times_deltaMI_spike_eq_zero _ _ _ _ _ fun ν hν => ?_
  by_contra hne
  have hle := hmax j t ν hne
  have hsum : deg ν + deg γ = deg (coord α) + 2 * (j.1 + 1) := by
    have h1 : deg ν + deg γ = deg (coord α) + (deg (miOfTuple (rightHalf t σ)) + deg (miOfTuple (leftHalf t σ))) := by
      unfold deg
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := hν k
      omega
    have h2 : deg (miOfTuple (rightHalf t σ)) + deg (miOfTuple (leftHalf t σ)) = 2 * (j.1 + 1) := by
      rw [← deg_add, add_comm, leftHalf_add_rightHalf, deg_miOfSlot]
    omega
  omega

lemma revPsiM_spike_eq_polyDeltaM (e : DensityM m n s) (K : ℕ)
    (α : Box n s) (γ : MI n) (hdeg : deg γ = deg (coord α) + K) :
    revPsiM e (spikeMI γ) α =
      (polyDeltaM e K (fun k : Fin n => (γ k : ℤ) - (coord α k : ℤ))).eval
        (fun k : Fin n => (coord α k : ℝ)) := by
  set Δ : Fin n → ℤ := fun k => (γ k : ℤ) - (coord α k : ℤ)
  unfold revPsiM polyDeltaM
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hK : K ≤ 2 * (j.1 + 1)
  · simp only [hK, ↓reduceDIte, map_mul, MvPolynomial.eval_C, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hle : ∀ k : Fin n, γ k ≤ coord α k + miOfSlot t k
    · let ν : MI n := fun k => coord α k + miOfSlot t k - γ k
      have hν_eq (k : Fin n) : ν k + γ k = coord α k + miOfSlot t k := Nat.sub_add_cancel (hle k)
      have hν_deg : deg ν = 2 * (j.1 + 1) - K := by
        have hs : deg ν + deg γ = deg (coord α) + 2 * (j.1 + 1) := by
          have : deg ν + deg γ = deg (coord α) + deg (miOfSlot t) := by
            unfold deg
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => hν_eq k
          rw [this, deg_miOfSlot]
        omega
      obtain ⟨tν₀, htν₀⟩ := miOfSlot_surjective ν hν_deg
      have hΔ_eq : (fun k : Fin n => (miOfSlot t k : ℤ) - (miOfSlot tν₀ k : ℤ)) = Δ := by
        funext k; rw [htν₀]; have hk := hν_eq k; dsimp only [Δ]; omega
      rw [Finset.sum_eq_single_of_mem tν₀ (Finset.mem_univ _)]
      · simp only [hΔ_eq, ↓reduceIte, map_mul, MvPolynomial.eval_C, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hadd (k : Fin n) : miOfSlot tν₀ k + γ k =
            coord α k + miOfTuple (rightHalf t σ) k + miOfTuple (leftHalf t σ) k := by
          rw [htν₀]
          have h1 := hν_eq k
          have h2 := congrFun (leftHalf_add_rightHalf t σ) k
          simp only [Pi.add_apply] at h2
          omega
        rw [times_deltaMI_spike (extendM e ⟨j, t⟩) (coord α) (miOfTuple (rightHalf t σ))
          (miOfTuple (leftHalf t σ)) γ (miOfSlot tν₀) hadd]
        rw [shiftPoly_eval, mul_comm]
        congr 1
        have hcast : (fun k : Fin n => (coord α k : ℝ) + (miOfTuple (rightHalf t σ) k : ℝ)) =
            fun k : Fin n => ((coord α + miOfTuple (rightHalf t σ)) k : ℝ) := by
          funext k; simp
        rw [hcast, choosePoly_eval]
      · intro tν _ hne
        have hΔ_ne : (fun k : Fin n => (miOfSlot t k : ℤ) - (miOfSlot tν k : ℤ)) ≠ Δ := by
          intro he
          apply hne
          apply miOfSlot_injective
          rw [htν₀]
          funext k
          have hk := congrFun he k
          have hk0 := hν_eq k
          dsimp only [Δ] at hk
          omega
        simp [hΔ_ne]
    · push Not at hle
      obtain ⟨k₀, hk₀⟩ := hle
      have hlhs : ∑ σ : Equiv.Perm (Fin (2 * (j.1 + 1))),
          times (extendM e ⟨j, t⟩) (deltaMI (miOfTuple (leftHalf t σ)) (spikeMI γ))
            (coord α + miOfTuple (rightHalf t σ)) = 0 := by
        refine Finset.sum_eq_zero fun σ _ => times_deltaMI_spike_eq_zero _ _ _ _ _ fun ν hν => ?_
        exfalso
        have h1 := hν k₀
        have h2 := congrFun (leftHalf_add_rightHalf t σ) k₀
        simp only [Pi.add_apply] at h2
        omega
      have hrhs : ∑ tν : SymSlotP n (2 * (j.1 + 1) - K),
          MvPolynomial.eval (fun k : Fin n => (coord α k : ℝ))
            (if (fun k : Fin n => (miOfSlot t k : ℤ) - (miOfSlot tν k : ℤ)) = Δ then
              MvPolynomial.C (extendM e ⟨j, t⟩ (miOfSlot tν)) *
                ∑ σ : Equiv.Perm (Fin (2 * (j.1 + 1))),
                  shiftPoly (miOfTuple (rightHalf t σ)) (choosePoly (miOfSlot tν))
             else 0) = 0 := by
        refine Finset.sum_eq_zero fun tν _ => ?_
        have hne : (fun k : Fin n => (miOfSlot t k : ℤ) - (miOfSlot tν k : ℤ)) ≠ Δ := by
          intro he
          have hk := congrFun he k₀
          dsimp only [Δ] at hk
          omega
        simp [hne]
      rw [hlhs, hrhs]
  · simp only [hK, ↓reduceDIte, map_zero]
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun σ _ => ?_
    refine times_deltaMI_spike_eq_zero _ _ _ _ _ fun ν hν => ?_
    exfalso
    have hs : deg ν + deg γ = deg (coord α) + 2 * (j.1 + 1) := by
      have h1 : deg ν + deg γ = deg (coord α) + deg (miOfSlot t) := by
        unfold deg
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h2 := congrFun (leftHalf_add_rightHalf t σ) k
        simp only [Pi.add_apply] at h2
        have h3 := hν k
        omega
      rw [h1, deg_miOfSlot]
    omega

lemma polyDeltaM_exists_ne_zero (e : DensityM m n s) (K : ℕ)
    (hex : ∃ (j : Fin m) (t : SymSlotP n (2 * (j.1 + 1))) (ν : MI n),
      extendM e ⟨j, t⟩ ν ≠ 0 ∧ (2 * (j.1 + 1) : ℤ) - (deg ν : ℤ) = (K : ℤ)) :
    ∃ Δ : Fin n → ℤ, polyDeltaM e K Δ ≠ 0 := by
  classical
  let ActiveJ : Finset (Fin m) :=
    Finset.univ.filter fun j =>
      ∃ (t : SymSlotP n (2 * (j.1 + 1))) (ν : MI n),
        extendM e ⟨j, t⟩ ν ≠ 0 ∧ (2 * (j.1 + 1) : ℤ) - (deg ν : ℤ) = (K : ℤ)
  have hActive_ne : ActiveJ.Nonempty := by
    obtain ⟨j, t, ν, hne, hdeg⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ν, hne, hdeg⟩⟩
  obtain ⟨jStar, hjStar_mem, hjStar_max⟩ := ActiveJ.exists_max_image (fun j : Fin m => j.1) hActive_ne
  obtain ⟨tStar, νStar, hStar_ne, hStar_deg⟩ := (Finset.mem_filter.mp hjStar_mem).2
  have hK_le : K ≤ 2 * (jStar.1 + 1) := by omega
  have hνStar_deg : deg νStar = 2 * (jStar.1 + 1) - K := by omega
  obtain ⟨tνStar, htνStar⟩ := miOfSlot_surjective νStar hνStar_deg
  let ΔStar : Fin n → ℤ := fun k => (miOfSlot tStar k : ℤ) - (miOfSlot tνStar k : ℤ)
  refine ⟨ΔStar, fun h0 => ?_⟩
  have hcoeff := congrArg (fun P : MvPolynomial (Fin n) ℝ => P.coeff (finsuppOfMI (miOfSlot tνStar))) h0
  rw [show (0 : MvPolynomial (Fin n) ℝ).coeff (finsuppOfMI (miOfSlot tνStar)) = 0 from rfl] at hcoeff
  unfold polyDeltaM at hcoeff
  rw [MvPolynomial.coeff_sum] at hcoeff
  have hsum_eq :
      ∑ j : Fin m,
        (if _ : K ≤ 2 * (j.1 + 1) then
          MvPolynomial.C (psiMScalar j.1) *
            ∑ t : SymSlotP n (2 * (j.1 + 1)),
              ∑ tν : SymSlotP n (2 * (j.1 + 1) - K),
                if (fun k : Fin n => (miOfSlot t k : ℤ) - (miOfSlot tν k : ℤ)) = ΔStar then
                  MvPolynomial.C (extendM e ⟨j, t⟩ (miOfSlot tν)) *
                    ∑ σ : Equiv.Perm (Fin (2 * (j.1 + 1))),
                      shiftPoly (miOfTuple (rightHalf t σ)) (choosePoly (miOfSlot tν))
                else 0
         else 0).coeff (finsuppOfMI (miOfSlot tνStar)) =
      psiMScalar jStar.1 * (extendM e ⟨jStar, tStar⟩ (miOfSlot tνStar) *
        ((Nat.factorial (2 * (jStar.1 + 1)) : ℝ) *
          ∏ i : Fin n, (Nat.factorial (miOfSlot tνStar i) : ℝ)⁻¹)) := by
    rw [Finset.sum_eq_single_of_mem jStar (Finset.mem_univ _)]
    · simp only [hK_le, ↓reduceDIte, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
      congr 1
      rw [Finset.sum_eq_single_of_mem tStar (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem tνStar (Finset.mem_univ _)]
        · simp only [ΔStar, ↓reduceIte, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          congr 1
          have hσ (σ : Equiv.Perm (Fin (2 * (jStar.1 + 1)))) :
              (shiftPoly (miOfTuple (rightHalf tStar σ)) (choosePoly (miOfSlot tνStar))).coeff
                (finsuppOfMI (miOfSlot tνStar)) =
              ∏ i : Fin n, (Nat.factorial (miOfSlot tνStar i) : ℝ)⁻¹ := by
            rw [shiftPoly_coeff_top _ _ (deg (miOfSlot tνStar)) (choosePoly_totalDegree_le _)
              _ (finsuppOfMI_sum _), choosePoly_coeff_top _ _ rfl]
            simp
          simp_rw [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
        · intro tν _ htν_ne
          have hΔ_ne : (fun k : Fin n => (miOfSlot tStar k : ℤ) - (miOfSlot tν k : ℤ)) ≠ ΔStar := by
            intro he
            apply htν_ne
            apply miOfSlot_injective
            funext k
            have hk := congrFun he k
            dsimp only [ΔStar] at hk
            omega
          simp [hΔ_ne]
      · intro t _ ht_ne
        refine Finset.sum_eq_zero fun tν _ => ?_
        split_ifs with hΔ
        · have htν_ne : tν ≠ tνStar := by
            intro heq
            subst heq
            apply ht_ne
            apply miOfSlot_injective
            funext k
            have hk := congrFun hΔ k
            dsimp only [ΔStar] at hk
            omega
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          have h0σ (σ : Equiv.Perm (Fin (2 * (jStar.1 + 1)))) :
              (shiftPoly (miOfTuple (rightHalf t σ)) (choosePoly (miOfSlot tν))).coeff
                (finsuppOfMI (miOfSlot tνStar)) = 0 := by
            have hdeg_eq : deg (miOfSlot tνStar) = deg (miOfSlot tν) := by
              rw [deg_miOfSlot, deg_miOfSlot]
            rw [shiftPoly_coeff_top _ _ (deg (miOfSlot tν)) (choosePoly_totalDegree_le _)
              _ ((finsuppOfMI_sum _).trans hdeg_eq), choosePoly_coeff_top _ _ hdeg_eq]
            have hmi_ne : miOfSlot tν ≠ miOfSlot tνStar := fun h => htν_ne (miOfSlot_injective h)
            simp [hmi_ne]
          simp [h0σ]
        · simp
    · intro j _ hj_ne
      split_ifs with hK
      · by_cases hlt : j.1 < jStar.1
        · apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
          refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          have hsum_deg :
              (∑ t : SymSlotP n (2 * (j.1 + 1)),
                ∑ tν : SymSlotP n (2 * (j.1 + 1) - K),
                  if (fun k : Fin n => (miOfSlot t k : ℤ) - (miOfSlot tν k : ℤ)) = ΔStar then
                    MvPolynomial.C (extendM e ⟨j, t⟩ (miOfSlot tν)) *
                      ∑ σ : Equiv.Perm (Fin (2 * (j.1 + 1))),
                        shiftPoly (miOfTuple (rightHalf t σ)) (choosePoly (miOfSlot tν))
                  else 0).totalDegree ≤ 2 * (j.1 + 1) - K := by
            refine MvPolynomial.totalDegree_finsetSum_le fun t _ =>
              MvPolynomial.totalDegree_finsetSum_le fun tν _ => ?_
            split_ifs
            · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
              rw [MvPolynomial.totalDegree_C, zero_add]
              refine MvPolynomial.totalDegree_finsetSum_le fun σ _ =>
                (shiftPoly_totalDegree_le _ _).trans ((choosePoly_totalDegree_le _).trans ?_)
              rw [deg_miOfSlot]
            · simp
          have hfsum : (∑ i ∈ (finsuppOfMI (miOfSlot tνStar)).support,
              (finsuppOfMI (miOfSlot tνStar)) i) = 2 * (jStar.1 + 1) - K := by
            have := finsuppOfMI_sum (miOfSlot tνStar)
            rw [deg_miOfSlot] at this
            exact this
          omega
        · have hgt : jStar.1 < j.1 := by
            have : j.1 ≠ jStar.1 := fun h => hj_ne (Fin.ext h)
            omega
          have hall0 (t : SymSlotP n (2 * (j.1 + 1))) (tν : SymSlotP n (2 * (j.1 + 1) - K)) :
              extendM e ⟨j, t⟩ (miOfSlot tν) = 0 := by
            by_contra hne
            have hmem : j ∈ ActiveJ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, miOfSlot tν,
              hne, by rw [deg_miOfSlot]; omega⟩
            have hle := hjStar_max j hmem
            omega
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          have hs0 : ∑ t : SymSlotP n (2 * (j.1 + 1)),
              (∑ tν : SymSlotP n (2 * (j.1 + 1) - K),
                if (fun k : Fin n => (miOfSlot t k : ℤ) - (miOfSlot tν k : ℤ)) = ΔStar then
                  MvPolynomial.C (extendM e ⟨j, t⟩ (miOfSlot tν)) *
                    ∑ σ : Equiv.Perm (Fin (2 * (j.1 + 1))),
                      shiftPoly (miOfTuple (rightHalf t σ)) (choosePoly (miOfSlot tν))
                else 0).coeff (finsuppOfMI (miOfSlot tνStar)) = 0 := by
            refine Finset.sum_eq_zero fun t _ => ?_
            rw [MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero fun tν _ => ?_
            split_ifs
            · rw [hall0 t tν, map_zero, zero_mul]; rfl
            · simp
          rw [hs0, mul_zero]
      · simp
  rw [hsum_eq] at hcoeff
  have hpsi_ne : psiMScalar jStar.1 ≠ 0 := by
    unfold psiMScalar
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    exact div_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hext_ne : extendM e ⟨jStar, tStar⟩ (miOfSlot tνStar) ≠ 0 := by
    rwa [htνStar]
  have hfac_ne : (Nat.factorial (2 * (jStar.1 + 1)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_ne : (∏ i : Fin n, (Nat.factorial (miOfSlot tνStar i) : ℝ)⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact mul_ne_zero hpsi_ne (mul_ne_zero hext_ne (mul_ne_zero hfac_ne hprod_ne)) hcoeff

theorem revPsiM_rank_ge (e : DensityM m n s) (he : valueMapM m n s e ≠ 0) :
    s ^ n - 4 * m * s ^ (n - 1) ≤ finrank ℝ (LinearMap.range (revPsiM e)) := by
  classical
  obtain ⟨K, hK2, hKm, hmax, hex⟩ := max_gap_exists e he
  let ValidΔ : Finset (Fin n → ℤ) :=
    Finset.univ.biUnion fun j : Fin m =>
      if hK : K ≤ 2 * (j.1 + 1) then
        (Finset.univ : Finset (SymSlotP n (2 * (j.1 + 1)) × SymSlotP n (2 * (j.1 + 1) - K))).image
          fun p k => (miOfSlot p.1 k : ℤ) - (miOfSlot p.2 k : ℤ)
      else ∅
  have hne_mem (Δ : Fin n → ℤ) (hP : polyDeltaM e K Δ ≠ 0) : Δ ∈ ValidΔ := by
    by_contra hnot
    apply hP
    unfold polyDeltaM
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hK
    · rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun tν _ => ?_
      have hne : (fun k : Fin n => (miOfSlot t k : ℤ) - (miOfSlot tν k : ℤ)) ≠ Δ := by
        intro hEq
        apply hnot
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
        simp only [hK, ↓reduceDIte]
        exact Finset.mem_image.mpr ⟨(t, tν), Finset.mem_univ _, hEq⟩
      simp [hne]
    · rfl
  let ActiveΔ := ValidΔ.filter fun Δ => polyDeltaM e K Δ ≠ 0
  have hActive_ne : ActiveΔ.Nonempty := by
    obtain ⟨Δ, hΔ⟩ := polyDeltaM_exists_ne_zero e K hex
    exact ⟨Δ, Finset.mem_filter.mpr ⟨hne_mem Δ hΔ, hΔ⟩⟩
  obtain ⟨Δstar, hΔstar_mem, hΔstar_ge⟩ := ActiveΔ.exists_max_image (fun Δ => toLex Δ) hActive_ne
  have hΔstar_ne : polyDeltaM e K Δstar ≠ 0 := (Finset.mem_filter.mp hΔstar_mem).2
  have hΔstar_valid : Δstar ∈ ValidΔ := (Finset.mem_filter.mp hΔstar_mem).1
  have hΔstar_max : ∀ Δ : Fin n → ℤ, polyDeltaM e K Δ ≠ 0 → toLex Δ ≤ toLex Δstar :=
    fun Δ hP => hΔstar_ge Δ (Finset.mem_filter.mpr ⟨hne_mem Δ hP, hP⟩)
  obtain ⟨jV, _, hjV_mem⟩ := Finset.mem_biUnion.mp hΔstar_valid
  have hK_jV : K ≤ 2 * (jV.1 + 1) := by
    by_contra hlt; simp [hlt] at hjV_mem
  simp only [hK_jV, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hjV_mem
  obtain ⟨⟨tV, tνV⟩, hΔstar_eq⟩ := hjV_mem
  have hΔstar_sum : ∑ k : Fin n, Δstar k = (K : ℤ) := by
    rw [← hΔstar_eq, Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin n, (miOfSlot tV k : ℤ) = (2 * (jV.1 + 1) : ℤ) := by
      norm_cast; exact deg_miOfSlot tV
    have h2 : ∑ k : Fin n, (miOfSlot tνV k : ℤ) = (2 * (jV.1 + 1) - K : ℤ) := by
      norm_cast; exact deg_miOfSlot tνV
    rw [h1, h2]; omega
  let G : Finset (Box n s) := Finset.univ.filter fun α =>
    (∀ k : Fin n, 0 ≤ (coord α k : ℤ) + Δstar k) ∧
    (polyDeltaM e K Δstar).eval (fun k => (coord α k : ℝ)) ≠ 0
  have hG_card : s ^ n - 4 * m * s ^ (n - 1) ≤ G.card := by
    let BadNeg : Finset (Box n s) :=
      Finset.univ.filter fun α => ¬ (∀ k : Fin n, 0 ≤ (coord α k : ℤ) + Δstar k)
    let BadZero : Finset (Box n s) :=
      Finset.univ.filter fun α => (polyDeltaM e K Δstar).eval (fun k => (coord α k : ℝ)) = 0
    have hBadZero : BadZero.card ≤ 2 * m * s ^ (n - 1) := by
      refine (schwartz_zippel_box (polyDeltaM e K Δstar) hΔstar_ne).trans ?_
      exact Nat.mul_le_mul_right _ ((polyDeltaM_totalDegree_le e K Δstar).trans (by omega))
    have hBadNeg : BadNeg.card ≤ 2 * m * s ^ (n - 1) := by
      let BadAt (k : Fin n) : Finset (Box n s) :=
        Finset.univ.filter fun α => (coord α k : ℤ) + Δstar k < 0
      have hsub : BadNeg ⊆ Finset.univ.biUnion BadAt := by
        intro α hα
        have hnot := (Finset.mem_filter.mp hα).2
        push Not at hnot
        obtain ⟨k, hk⟩ := hnot
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      have hBadAt_le (k : Fin n) : (BadAt k).card ≤ (-Δstar k).toNat * s ^ (n - 1) := by
        by_cases hneg : Δstar k < 0
        · let b := (-Δstar k).toNat
          have hbz : (b : ℤ) = -Δstar k := Int.toNat_of_nonneg (by omega)
          have hsubk : BadAt k ⊆ Finset.univ.filter fun α : Box n s => (α k).1 < b := by
            intro α hα
            have hk := (Finset.mem_filter.mp hα).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have : ((α k).1 : ℤ) < (b : ℤ) := by rw [hbz]; change (coord α k : ℤ) < -Δstar k; omega
            exact Int.ofNat_lt.mp this
          refine (Finset.card_le_card hsubk).trans ?_
          let eSplit : (Box n s) ≃ Fin s × ({j : Fin n // j ≠ k} → Fin s) :=
            { toFun := fun α => (α k, fun j => α j.1)
              invFun := fun p j => if h : j = k then p.1 else p.2 ⟨j, h⟩
              left_inv := fun α => by funext j; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
              right_inv := fun ⟨x, y⟩ => Prod.ext (by simp) (by funext ⟨j, hj⟩; simp [hj]) }
          have hcard_eq : (Finset.univ.filter fun α : Box n s => (α k).1 < b).card =
              ((Finset.univ.filter fun x : Fin s => x.1 < b) ×ˢ
                (Finset.univ : Finset ({j : Fin n // j ≠ k} → Fin s))).card := by
            refine Finset.card_bij (fun α _ => eSplit α) ?_ (fun _ _ _ _ h => eSplit.injective h) ?_
            · intro α hα
              exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hα).2⟩, Finset.mem_univ _⟩
            · intro p hp
              refine ⟨eSplit.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                eSplit.apply_symm_apply p⟩
              have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
              simpa [eSplit] using h1
          rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
          refine Nat.mul_le_mul_right _ ?_
          have hinj : Function.Injective (fun x : Fin s => x.1) := Fin.val_injective
          have himg : (Finset.univ.filter fun x : Fin s => x.1 < b).image (fun x : Fin s => x.1) ⊆
              Finset.range b := by
            intro v hv
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
          calc (Finset.univ.filter fun x : Fin s => x.1 < b).card
              = ((Finset.univ.filter fun x : Fin s => x.1 < b).image (fun x : Fin s => x.1)).card :=
                (Finset.card_image_of_injective _ hinj).symm
            _ ≤ (Finset.range b).card := Finset.card_le_card himg
            _ = b := Finset.card_range b
        · have hem : BadAt k = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro α _; omega
          rw [hem, Finset.card_empty]
          exact Nat.zero_le _
      calc BadNeg.card ≤ (Finset.univ.biUnion BadAt).card := Finset.card_le_card hsub
        _ ≤ ∑ k : Fin n, (BadAt k).card := Finset.card_biUnion_le
        _ ≤ ∑ k : Fin n, (-Δstar k).toNat * s ^ (n - 1) := Finset.sum_le_sum fun k _ => hBadAt_le k
        _ = (∑ k : Fin n, (-Δstar k).toNat) * s ^ (n - 1) := (Finset.sum_mul ..).symm
        _ ≤ (2 * m) * s ^ (n - 1) := by
          refine Nat.mul_le_mul_right _ ?_
          have hle_sum : ∑ k : Fin n, (-Δstar k).toNat ≤ ∑ k : Fin n, miOfSlot tνV k := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hk := congrFun hΔstar_eq k
            dsimp only at hk
            omega
          have hdeg : ∑ k : Fin n, miOfSlot tνV k = 2 * (jV.1 + 1) - K := deg_miOfSlot tνV
          have hj := jV.isLt
          omega
    have hcov : (Finset.univ : Finset (Box n s)) ⊆ G ∪ (BadNeg ∪ BadZero) := by
      intro α _
      by_cases h1 : ∀ k : Fin n, 0 ≤ (coord α k : ℤ) + Δstar k
      · by_cases h2 : (polyDeltaM e K Δstar).eval (fun k => (coord α k : ℝ)) = 0
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
    have htot : s ^ n ≤ G.card + (BadNeg.card + BadZero.card) := by
      calc s ^ n = (Finset.univ : Finset (Box n s)).card := by simp [Box, Fintype.card_fin]
        _ ≤ (G ∪ (BadNeg ∪ BadZero)).card := Finset.card_le_card hcov
        _ ≤ G.card + (BadNeg ∪ BadZero).card := Finset.card_union_le _ _
        _ ≤ G.card + (BadNeg.card + BadZero.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    have h4 : 2 * m * s ^ (n - 1) + 2 * m * s ^ (n - 1) = 4 * m * s ^ (n - 1) := by ring
    omega
  let γ (α : G) : MI n := fun k => ((coord α.val k : ℤ) + Δstar k).toNat
  have hγ_int (α : G) (k : Fin n) : (γ α k : ℤ) = (coord α.val k : ℤ) + Δstar k :=
    Int.toNat_of_nonneg ((Finset.mem_filter.mp α.property).2.1 k)
  have hγ_deg (α : G) : deg (γ α) = deg (coord α.val) + K := by
    have hz : (deg (γ α) : ℤ) = (deg (coord α.val) : ℤ) + (K : ℤ) := by
      unfold deg
      rw [Nat.cast_sum, Nat.cast_sum, ← hΔstar_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hγ_int α k
    omega
  let v : G → LinearMap.range (revPsiM e) := fun α => ⟨revPsiM e (spikeMI (γ α)), ⟨_, rfl⟩⟩
  have hv_li : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    by_contra hne_all
    push Not at hne_all
    let Supp := Finset.univ.filter fun α : G => c α ≠ 0
    have hSupp_ne : Supp.Nonempty := by
      obtain ⟨α, hα⟩ := hne_all; exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
    let key (α : G) : ℕ ×ₗ Lex (Fin n → ℤ) :=
      toLex (deg (coord α.val), toLex fun k => (coord α.val k : ℤ))
    obtain ⟨α₀, hα₀_mem, hα₀_min⟩ := Supp.exists_min_image key hSupp_ne
    have hα₀_ne : c α₀ ≠ 0 := (Finset.mem_filter.mp hα₀_mem).2
    have hval := congrFun (congrArg Subtype.val hc) α₀.val
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hval
    change (∑ α : G, c α * revPsiM e (spikeMI (γ α)) α₀.val) = 0 at hval
    have hsingle :
        (∑ α : G, c α * revPsiM e (spikeMI (γ α)) α₀.val) =
          c α₀ * revPsiM e (spikeMI (γ α₀)) α₀.val := by
      rw [Finset.sum_eq_single_of_mem α₀ (Finset.mem_univ _)]
      intro α _ hne
      by_cases hcα : c α = 0
      · rw [hcα, zero_mul]
      · have hα_supp : α ∈ Supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcα⟩
        have hle := hα₀_min α hα_supp
        have hdeg_le : deg (coord α₀.val) ≤ deg (coord α.val) := by
          rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩
          · exact hlt.le
          · exact heq.le
        by_cases hdeg_lt : deg (coord α₀.val) < deg (coord α.val)
        · have hrev0 : revPsiM e (spikeMI (γ α)) α₀.val = 0 :=
            revPsiM_spike_eq_zero_of_deg_lt e K hmax α₀.val (γ α) (by rw [hγ_deg α]; omega)
          rw [hrev0, mul_zero]
        · have hdeg_eq : deg (coord α₀.val) = deg (coord α.val) := by omega
          have hrev_eq : revPsiM e (spikeMI (γ α)) α₀.val =
              (polyDeltaM e K (fun k => (γ α k : ℤ) - (coord α₀.val k : ℤ))).eval
                (fun k => (coord α₀.val k : ℝ)) :=
            revPsiM_spike_eq_polyDeltaM e K α₀.val (γ α) (by rw [hγ_deg α, hdeg_eq])
          rw [hrev_eq]
          let Δ' : Fin n → ℤ := fun k => (γ α k : ℤ) - (coord α₀.val k : ℤ)
          by_cases hP0 : polyDeltaM e K Δ' = 0
          · rw [hP0, map_zero, mul_zero]
          · exfalso
            have hΔle : toLex Δ' ≤ toLex Δstar := hΔstar_max Δ' hP0
            have hlex_le : toLex (fun k => (coord α₀.val k : ℤ)) ≤
                toLex (fun k => (coord α.val k : ℤ)) := by
              rcases Prod.Lex.le_iff.mp hle with hlt | ⟨_, h2⟩
              · exfalso; change deg (coord α₀.val) < deg (coord α.val) at hlt; omega
              · exact h2
            have hlex_lt : toLex (fun k => (coord α₀.val k : ℤ)) <
                toLex (fun k => (coord α.val k : ℤ)) := by
              refine lt_of_le_of_ne hlex_le fun heq => hne ?_
              apply Subtype.ext; funext k; apply Fin.ext
              exact Int.ofNat.inj (congrFun (congrArg ofLex heq) k).symm
            obtain ⟨k₀, hprev, hlt_k₀⟩ := hlex_lt
            have hΔlt : toLex Δstar < toLex Δ' := by
              refine ⟨k₀, fun j hj => ?_, ?_⟩
              · change Δstar j = (γ α j : ℤ) - (coord α₀.val j : ℤ)
                rw [hγ_int α j]
                have hj' : (coord α₀.val j : ℤ) = (coord α.val j : ℤ) := hprev j hj
                omega
              · change Δstar k₀ < (γ α k₀ : ℤ) - (coord α₀.val k₀ : ℤ)
                rw [hγ_int α k₀]
                have hk' : (coord α₀.val k₀ : ℤ) < (coord α.val k₀ : ℤ) := hlt_k₀
                omega
            exact not_lt_of_ge hΔle hΔlt
    rw [hsingle] at hval
    have hdiag_eq : revPsiM e (spikeMI (γ α₀)) α₀.val =
        (polyDeltaM e K Δstar).eval (fun k => (coord α₀.val k : ℝ)) := by
      have h := revPsiM_spike_eq_polyDeltaM e K α₀.val (γ α₀) (hγ_deg α₀)
      have hΔ : (fun k => (γ α₀ k : ℤ) - (coord α₀.val k : ℤ)) = Δstar := funext fun k => by
        rw [hγ_int α₀ k]; ring
      rwa [hΔ] at h
    rw [hdiag_eq] at hval
    have hdiag_ne : (polyDeltaM e K Δstar).eval (fun k => (coord α₀.val k : ℝ)) ≠ 0 :=
      (Finset.mem_filter.mp α₀.property).2.2
    exact mul_ne_zero hα₀_ne hdiag_ne hval
  calc s ^ n - 4 * m * s ^ (n - 1) ≤ G.card := hG_card
    _ = Fintype.card G := (Fintype.card_coe G).symm
    _ ≤ finrank ℝ (LinearMap.range (revPsiM e)) := hv_li.fintype_card_le_finrank

theorem A_PsiM_rank_ge (e : DensityM m n s) (he : valueMapM m n s e ≠ 0) :
    q * (s ^ n - 4 * m * s ^ (n - 1)) ≤
      finrank ℝ (LinearMap.range ((A_PsiM m n s q).flip e)) := by
  have h1 := revPsiM_rank_ge e he
  let R := LinearMap.range (revPsiM e)
  let b := Module.finBasis ℝ R
  have hpull (i : Fin (finrank ℝ R)) : ∃ Y : Scalar n ℝ, revPsiM e Y = (b i).val := (b i).property
  choose Yb hYb using hpull
  let vecs : (Fin q × Fin (finrank ℝ R)) → LinearMap.range ((A_PsiM m n s q).flip e) :=
    fun ri => ⟨(A_PsiM m n s q).flip e (Pi.single ri.1 (Yb ri.2)), ⟨_, rfl⟩⟩
  have hli : LinearIndependent ℝ vecs := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc ⟨r, i⟩
    have hsum_r : ∑ j : Fin (finrank ℝ R), c (r, j) • b j = 0 := by
      apply Subtype.ext
      funext α
      have hpt := congrFun (congrArg Subtype.val hc) (r, α)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, Fintype.sum_prod_type] at hpt ⊢
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)] at hpt
      · convert hpt using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        change (b j).val α = revPsiM e ((Pi.single r (Yb j) : Jet n (Fin q) ℝ) r) α
        rw [Pi.single_eq_same, hYb j]
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun j _ => ?_
        have h0 : revPsiM e ((Pi.single r' (Yb j) : Jet n (Fin q) ℝ) r) α = 0 := by
          rw [Pi.single_eq_of_ne (Ne.symm hr'), map_zero]; rfl
        change c (r', j) * revPsiM e ((Pi.single r' (Yb j) : Jet n (Fin q) ℝ) r) α = 0
        rw [h0, mul_zero]
    exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => c (r, j)) hsum_r i
  calc q * (s ^ n - 4 * m * s ^ (n - 1))
      ≤ q * finrank ℝ R := Nat.mul_le_mul_left q h1
    _ = Fintype.card (Fin q × Fin (finrank ℝ R)) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    _ ≤ finrank ℝ (LinearMap.range ((A_PsiM m n s q).flip e)) := hli.fintype_card_le_finrank

def sideM (n m : ℕ) : ℕ :=
  (higherThreshold n m + 1) * (m + 1) ^ n + 4 * m * (higherThreshold n m + 1) + 4 * m + 1

lemma add_m_pow_le {n m s : ℕ} (hn : 0 < n) (hs : 1 ≤ s) :
    (s + m) ^ n ≤ s ^ n + (m + 1) ^ n * s ^ (n - 1) := by
  have h1 : (s + m) ^ n = ∑ k ∈ Finset.range (n + 1), s ^ (n - k) * m ^ k * n.choose k := by
    rw [add_comm s m, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.cast_id]
    ring
  rw [h1, Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, add_comm _ (s ^ n)]
  apply Nat.add_le_add_left
  have hsum_le :
      (∑ k ∈ Finset.range n, s ^ (n - (k + 1)) * m ^ (k + 1) * n.choose (k + 1)) ≤
      (∑ k ∈ Finset.range n, m ^ (k + 1) * n.choose (k + 1)) * s ^ (n - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have hpow : s ^ (n - (k + 1)) ≤ s ^ (n - 1) := Nat.pow_le_pow_right hs (by omega)
    calc s ^ (n - (k + 1)) * m ^ (k + 1) * n.choose (k + 1)
        = (m ^ (k + 1) * n.choose (k + 1)) * s ^ (n - (k + 1)) := by ring
      _ ≤ (m ^ (k + 1) * n.choose (k + 1)) * s ^ (n - 1) := Nat.mul_le_mul_left _ hpow
  refine hsum_le.trans (Nat.mul_le_mul_right _ ?_)
  have hmp1 : (m + 1) ^ n = (∑ k ∈ Finset.range n, m ^ (k + 1) * n.choose (k + 1)) + 1 := by
    have h := add_pow m 1 n
    simp only [one_pow, mul_one] at h
    rw [h, Finset.sum_range_succ']
    simp
  omega

theorem psiM_codim_gap {n m q : ℕ} (hn : 0 < n) (hm : 0 < m) (hq : higherThreshold n m < q) :
    finrank ℝ (DensityM m n (sideM n m)) <
      q * ((sideM n m) ^ n - 4 * m * (sideM n m) ^ (n - 1)) := by
  let s := sideM n m
  let T := higherThreshold n m
  have hs_ge : 4 * m + 1 ≤ s := by unfold s sideM; omega
  have hbox_card (k : ℕ) : Fintype.card (Box n k) = k ^ n := by simp [Box, Fintype.card_fin]
  have hfin : finrank ℝ (DensityM m n s) = T * (s + m) ^ n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, slotM_card, hbox_card]
  rw [hfin]
  have hsn : s ^ n = s * s ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ']
  have hpos : 0 < s ^ (n - 1) := Nat.pow_pos (by omega)
  have hsub : s ^ n - 4 * m * s ^ (n - 1) = (s - 4 * m) * s ^ (n - 1) := by
    rw [hsn, Nat.mul_sub_right_distrib]
  have hT_le : T * (s + m) ^ n ≤ T * s ^ n + T * (m + 1) ^ n * s ^ (n - 1) := by
    calc T * (s + m) ^ n ≤ T * (s ^ n + (m + 1) ^ n * s ^ (n - 1)) :=
          Nat.mul_le_mul_left T (add_m_pow_le hn (by omega))
      _ = T * s ^ n + T * (m + 1) ^ n * s ^ (n - 1) := by ring
  have hq_ge : T + 1 ≤ q := hq
  have hrhs_ge : (T + 1) * (s ^ n - 4 * m * s ^ (n - 1)) ≤ q * (s ^ n - 4 * m * s ^ (n - 1)) :=
    Nat.mul_le_mul_right _ hq_ge
  have hstrict : T * s ^ n + T * (m + 1) ^ n * s ^ (n - 1) <
      (T + 1) * (s ^ n - 4 * m * s ^ (n - 1)) := by
    rw [hsub, hsn]
    have hcoeff : T * s + T * (m + 1) ^ n < (T + 1) * (s - 4 * m) := by
      have h4 : 4 * m ≤ s := by omega
      have hT : T * (m + 1) ^ n + 4 * m * (T + 1) < s := by
        unfold s sideM T
        have hmp : 0 < (m + 1) ^ n := Nat.pow_pos (by omega)
        nlinarith
      zify [h4]
      linarith
    calc T * (s * s ^ (n - 1)) + T * (m + 1) ^ n * s ^ (n - 1)
        = (T * s + T * (m + 1) ^ n) * s ^ (n - 1) := by ring
      _ < (T + 1) * (s - 4 * m) * s ^ (n - 1) := Nat.mul_lt_mul_of_pos_right hcoeff hpos
      _ = (T + 1) * ((s - 4 * m) * s ^ (n - 1)) := by ring
  exact lt_of_le_of_lt hT_le (lt_of_lt_of_le hstrict hrhs_ge)

theorem psiM_real_seed {n m q : ℕ} (hn : 0 < n) (hm : 0 < m) (hq : higherThreshold n m < q) :
    ∃ (k : ℕ) (f : Fin k → DensityM m n (sideM n m))
      (π : OutputsM n (sideM n m) q →ₗ[ℝ] (Fin k → ℝ)) (Z₀ : Jet n (Fin q) ℝ),
      Gromov.Pencil.minor (A_PsiM m n (sideM n m) q) f π Z₀ = 1 ∧
      ∀ (Z : Jet n (Fin q) ℝ) (e : DensityM m n (sideM n m)),
        let M := Gromov.Pencil.minor (A_PsiM m n (sideM n m) q) f π Z
        M.det ^ 2 • valueMapM m n (sideM n m) e =
          M.det • valueMapM m n (sideM n m)
            (∑ i, (M.adjugate *ᵥ π (A_PsiM m n (sideM n m) q Z e)) i • f i) :=
  seed_of_codim (A_PsiM m n (sideM n m) q) (valueMapM m n (sideM n m)) fun e he =>
    (psiM_codim_gap hn hm hq).trans_le (A_PsiM_rank_ge e he)

end RealPencilM

section UniversalLiftM

variable {m n q : ℕ}

def obsPsiM (m : ℕ) (r : Fin q) (α : MI n) : RowT n q (SlotM n m) :=
  wordDT q (word_exists α).choose (F_PsiM m n q r)

lemma obsPsiM_mem (m : ℕ) (r : Fin q) (α : MI n) :
    obsPsiM m r α ∈ equationsT (F_PsiM m n q) :=
  wordT_mem (F_PsiM m n q) r _

private lemma agreesM {s : ℕ} (u : SlotT n (SlotM n m) → ℝ) (t : SlotM n m)
    (α : Box n s) (ρ : MI n) (hρ : deg ρ ≤ m) (Y : Scalar n ℝ) :
    times (fun c => u (t, c)) Y (coord α + ρ) =
      times (extendM (restrictM m s u) t) Y (coord α + ρ) := by
  rw [times_symm, times_symm (extendM _ t)]
  apply times_agree
  intro β hβ
  have hlt : ∀ j : Fin n, β j < s + m := fun j => by
    have ha : coord α j < s := (α j).isLt
    have h1 : β j ≤ (coord α + ρ) j := hβ j
    have h2 : ρ j ≤ deg ρ :=
      Finset.single_le_sum (f := ρ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [Pi.add_apply] at h1
    omega
  unfold extendM
  rw [dite_eq_left hlt]
  rfl

theorem testT_obsPsiM (Z : Jet n (Fin q) ℝ) (u : SlotT n (SlotM n m) → ℝ)
    (r : Fin q) (α : Box n (sideM n m)) :
    atJet Z (testT q u (obsPsiM m r (coord α))) =
      A_PsiM m n (sideM n m) q Z (restrictM m (sideM n m) u) (r, α) := by
  unfold obsPsiM F_PsiM A_PsiM revPsiM
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, wordDT_const_smul, map_smul,
    smul_eq_mul, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ec : atJet Z (MvPolynomial.C (psiMScalar j.1)) = psiMScalar j.1 := MvPolynomial.eval_C _
  rw [ec]
  congr 1
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun σ _ => ?_
  have hword :
      wordDT q (word_exists (coord α)).choose
        (wordDT q (wordOfTuple (rightHalf t σ))
          (Finsupp.single ((⟨j, t⟩ : SlotM n m), (0 : MI n))
            (MvPolynomial.X (r, miOfTuple (leftHalf t σ))))) =
      wordDT q (wordOfTuple (rightHalf t σ) ++ (word_exists (coord α)).choose)
        (Finsupp.single ((⟨j, t⟩ : SlotM n m), (0 : MI n))
          (MvPolynomial.X (r, miOfTuple (leftHalf t σ)))) :=
    (wordDT_append_list q _ _ _).symm
  rw [hword, wordDT_single_test]
  have hord : ∀ i : Fin n,
      (wordOfTuple (rightHalf t σ) ++ (word_exists (coord α)).choose).count i =
        (coord α + miOfTuple (rightHalf t σ)) i := by
    intro i
    rw [List.count_append, (word_exists (coord α)).choose_spec i]
    have h1 := congrFun (order_wordOfTuple (rightHalf t σ)) i
    change (wordOfTuple (rightHalf t σ)).count i = miOfTuple (rightHalf t σ) i at h1
    rw [h1, Pi.add_apply, add_comm]
  have hjet : jetEval Z (MvPolynomial.X (r, miOfTuple (leftHalf t σ))) =
      deltaMI (miOfTuple (leftHalf t σ)) (Z r) := jetEval_X Z r _
  have hadd0 : (fun β => u (⟨j, t⟩, β + 0)) = fun β => u (⟨j, t⟩, β) := by funext β; simp
  rw [hjet, hadd0, ← times_word _ _ _ _ hord]
  exact agreesM u ⟨j, t⟩ α (miOfTuple (rightHalf t σ)) (by
    rw [deg_miOfTuple]; exact j.isLt) _

theorem psiM_universal_seed {n m q : ℕ} (hn : 0 < n) (hm : 0 < m) (hq : higherThreshold n m < q) :
    ∃ b : RingX n q, b ∈ idealPsiM m n q ∧ b ≠ 0 := by
  obtain ⟨k, f, π, Z₀, hu, hcr⟩ := psiM_real_seed hn hm hq
  let c (i : Fin k) (p : Fin q × Box n (sideM n m)) : ℝ := π (Pi.single p 1) i
  have hπ_expand (w : OutputsM n (sideM n m) q) (i : Fin k) :
      π w i = ∑ p : Fin q × Box n (sideM n m), c i p * w p := by
    have hw : w = ∑ p : Fin q × Box n (sideM n m), w p • Pi.single p (1 : ℝ) := by
      funext p'
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem p' (Finset.mem_univ _)]
      · simp
      · intro p _ hp; simp [Ne.symm hp]
    conv_lhs => rw [hw]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  let combRow (i : Fin k) : RowT n q (SlotM n m) :=
    ∑ p : Fin q × Box n (sideM n m), (MvPolynomial.C (c i p) : RingX n q) • obsPsiM m p.1 (coord p.2)
  have hcomb_mem (i : Fin k) : combRow i ∈ equationsT (F_PsiM m n q) :=
    Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (obsPsiM_mem m p.1 (coord p.2))
  let extFn (j : Fin k) : SlotT n (SlotM n m) → ℝ := fun s => extendM (f j) s.1 s.2
  let M_poly : Matrix (Fin k) (Fin k) (RingX n q) :=
    Matrix.of fun i j => testT q (extFn j) (combRow i)
  have hM_eval (Z : Jet n (Fin q) ℝ) :
      (atJet Z).mapMatrix M_poly = Gromov.Pencil.minor (A_PsiM m n (sideM n m) q) f π Z := by
    have ec (x : ℝ) : atJet Z (MvPolynomial.C x) = x := MvPolynomial.eval_C _
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_poly, Matrix.of_apply,
      Gromov.Pencil.minor, combRow, map_sum, map_smul, smul_eq_mul, hπ_expand]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, ec, testT_obsPsiM]
    have hres : restrictM m (sideM n m) (extFn j) = f j := by
      funext ⟨t, α⟩
      have hlt : ∀ l : Fin n, coord α l < sideM n m + m := fun l => (α l).isLt
      simp only [restrictM, extFn, extendM, dite_eq_left hlt]
      rfl
    rw [hres]
  let b : RingX n q := M_poly.det ^ 2
  refine ⟨b, ?_, ?_⟩
  · intro s
    let coeff (i : Fin k) : RingX n q :=
      M_poly.det * ∑ j : Fin k, M_poly.adjugate j i * MvPolynomial.C (valueMapM m n (sideM n m) (f j) s)
    let rhs : RowT n q (SlotM n m) := ∑ i : Fin k, coeff i • combRow i
    have hrhs_mem : rhs ∈ equationsT (F_PsiM m n q) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hcomb_mem i)
    suffices h_eq : b • valueRowT q s = rhs by
      rw [h_eq]; exact hrhs_mem
    apply rowT_ext
    intro Z u
    have ec (x : ℝ) : atJet Z (MvPolynomial.C x) = x := MvPolynomial.eval_C _
    let M := Gromov.Pencil.minor (A_PsiM m n (sideM n m) q) f π Z
    have hdet : atJet Z M_poly.det = M.det := by rw [RingHom.map_det, hM_eval]
    have hadj (j i : Fin k) : atJet Z (M_poly.adjugate j i) = M.adjugate j i := by
      have h := RingHom.map_adjugate (atJet Z) M_poly
      rw [hM_eval] at h
      exact congrFun (congrFun h j) i
    have hlhs : atJet Z (testT q u (b • valueRowT q s)) = M.det ^ 2 * u (s, 0) := by
      rw [map_smul, smul_eq_mul, valueRowT, testT_single, one_mul, map_mul, map_pow, hdet, ec]
    have hrhs : atJet Z (testT q u rhs) =
        M.det * valueMapM m n (sideM n m)
          (∑ j : Fin k, (M.adjugate *ᵥ π (A_PsiM m n (sideM n m) q Z
            (restrictM m (sideM n m) u))) j • f j) s := by
      have hcomb_eval (i : Fin k) :
          atJet Z (testT q u (combRow i)) =
            π (A_PsiM m n (sideM n m) q Z (restrictM m (sideM n m) u)) i := by
        simp only [combRow, map_sum, map_smul, smul_eq_mul, hπ_expand]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_mul, ec, testT_obsPsiM]
      simp only [rhs, coeff, map_sum, map_smul, smul_eq_mul, map_mul, hdet, hadj, ec, hcomb_eval,
        Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hlhs, hrhs]
    have hcr_s := congrFun (hcr Z (restrictM m (sideM n m) u)) s
    have hval_u : valueMapM m n (sideM n m) (restrictM m (sideM n m) u) s = u (s, 0) := by
      have h0 : ∀ l : Fin n, (0 : MI n) l < sideM n m + m := fun _ => by
        change 0 < sideM n m + m; omega
      change extendM (restrictM m (sideM n m) u) s 0 = u (s, 0)
      unfold extendM restrictM
      rw [dite_eq_left h0]
      rfl
    simpa only [Pi.smul_apply, smul_eq_mul, hval_u] using hcr_s
  · intro h0
    have h1 := congrArg (atJet Z₀) h0
    rw [map_zero] at h1
    change atJet Z₀ (M_poly.det ^ 2) = 0 at h1
    rw [map_pow, RingHom.map_det, hM_eval, hu, Matrix.det_one, one_pow] at h1
    exact one_ne_zero h1

end UniversalLiftM

end HigherMetrics
end
