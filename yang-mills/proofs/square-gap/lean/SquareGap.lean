module

public import SquareGap.ClassTable
public import SquareGap.FrozenCube
public import SquareGap.TimePrice

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

namespace Results.YMSquareBound

lemma gap_of_hasGap {S : Fun (Fin 4)} {γ : ℝ} (g : HasGap S γ) (F : Fun (Fin 4)) :
    γ * (gibbsExpect S (fun U => F U ^ 2) - gibbsExpect S F ^ 2) ≤
      ∑ i, gibbsExpect S fun U => (F U - singleLinkCond S i F U) ^ 2 := by
  have main := g F
  have e1 : (heatBath S).form F F = gibbsExpect S fun U => F U ^ 2 :=
    congrArg (gibbsExpect S) (funext fun U => (sq _).symm)
  have e2 : (heatBath S).form F (heatBath S).one = gibbsExpect S F :=
    congrArg (gibbsExpect S) (funext fun U => mul_one _)
  have e3 : ∀ i, (heatBath S).energy i F = gibbsExpect S fun U => (F U - singleLinkCond S i F U) ^ 2 := fun i =>
    congrArg (gibbsExpect S) (funext fun U => (sq _).symm)
  rw [e1, e2] at main
  simp_rw [e3] at main
  exact main

lemma table_coupling : ((classes.β : ℝ) / N) = 3 / 5 := by norm_num [classes, N]

theorem square_gap : SquareGap (3 / 5) (813202 / 1000000) := by
  intro b h h0 h1 hh F
  have e : ((classes.g : ℝ) / N) = 813202 / 1000000 := by norm_num [classes, N]
  refine gap_of_hasGap ?_ F
  rw [← e]
  exact classes.square_gap (by norm_num) classes_sound (by decide) (by decide) classes_good h0 (by rw [table_coupling]; exact h1)
    fun i => by rw [table_coupling]; exact hh i

theorem time_grid : GridOk (3 / 5) (152474 / 1000000) (3155 / 1000000) 300 := by decide +kernel

theorem prices : Prices (3 / 5) (167672 / 1000000) (2254 / 1000000) (152474 / 1000000) (3155 / 1000000) where
  β0 := by norm_num
  β1 := by norm_num
  l₀0 := by norm_num
  l₁0 := by norm_num
  t₁0 := by norm_num
  ratio := by norm_num
  square b h h0 h1 hh := by
    have e0 : ((classes.l₀ : ℝ) / N) = 167672 / 1000000 := by norm_num [classes, N]
    have e1 : ((classes.l₁ : ℝ) / N) = 2254 / 1000000 := by norm_num [classes, N]
    have main := classes.square_loss (by norm_num) classes_sound (by decide) (by decide) classes_good h0
      (by rw [table_coupling]; exact h1) (h := h) fun i => by rw [table_coupling]; exact hh i
    rw [e0, e1] at main
    exact main
  time b ρ h0 h1 h2 h3 := by
    have := time_price (n := 300) (by norm_num) (by norm_num) time_grid h0 (by push_cast; exact h1) h2
      (by push_cast; exact h3)
    push_cast at this
    exact this
  total := by norm_num

theorem near_cube {β : ℝ} (h1 : β ≤ 3 / 5) : NearCube β := near_cube_mono (frozen_near_cube prices) h1

theorem wilson_volume_gap {β a_time : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 3 / 5) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m := volume_gap_of_near_cube h0 (near_cube h1) ha

theorem wilson_fluxSector_gap {β a_time : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 3 / 5) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n) (e : Fin 3 → Bool), e ≠ (fun _ => false) →
        have : NeZero n := ⟨by omega⟩
        SelectedSectorGap (wilsonPhysTransfer n n n β) (fluxSector n n n e)
          (wilsonTopEig n n n β) a_time m := by
  obtain ⟨t, ht, hdef⟩ := defect_of_near_cube h0 (near_cube h1)
  have tpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  exact ⟨3 * t, by omega, Real.log (125 / 98) / ((t : ℝ) * a_time),
    div_pos (Real.log_pos (by norm_num)) (mul_pos tpos ha),
    fun n hn e he => wilson_fluxSectorGap_of_defect ht hn h0 ha hdef e he⟩

end Results.YMSquareBound
