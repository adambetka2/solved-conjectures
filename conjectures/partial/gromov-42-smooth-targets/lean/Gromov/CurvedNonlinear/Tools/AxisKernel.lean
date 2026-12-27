module

public import Gromov.CurvedNonlinear.Tools.AxisInverse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
    {ξ : Fin n → K} {F : Symb n q}

open Matrix Module LinearMap

variable {σ τ : Type} [Fintype σ] {d N : ℕ}

abbrev Window (σ K : Type) (d : ℕ) := σ × Fin d → K

def series (z : Window σ K d) (s : σ) : PowerSeries K :=
  PowerSeries.mk fun k => if h : k < d then z (s,⟨k,h⟩) else 0

def extend (K : Type) [Field K] (τ : Type) (d : ℕ) :
    Window τ K d →ₗ[K] (τ → PowerSeries K) where
  toFun := series
  map_add' x y := by
    funext s
    apply PowerSeries.ext
    intro k
    simp only [series,PowerSeries.coeff_mk,Pi.add_apply,map_add]
    split <;> simp
  map_smul' c x := by
    funext s
    apply PowerSeries.ext
    intro k
    simp only [series,PowerSeries.coeff_mk,Pi.smul_apply,map_smul,RingHom.id_apply]
    split <;> simp

def sectionMap (A : Matrix τ σ (PowerSeries K)) (d : ℕ) : Window σ K d →ₗ[K] Window τ K d where
  toFun z j := PowerSeries.coeff j.2.val ((A *ᵥ series z) j.1)
  map_add' x y := by
    have he : series (x+y) = series x + series y := map_add (extend K σ d) x y
    funext j
    simp only [he,mulVec_add,Pi.add_apply,map_add]
  map_smul' c x := by
    have he : series (c • x) = c • series x := map_smul (extend K σ d) c x
    funext j
    simp only [he,mulVec_smul,Pi.smul_apply,map_smul,RingHom.id_apply]

variable [DecidableEq σ] [Fintype τ] {A : Matrix τ σ (PowerSeries K)} {B : Matrix σ τ (PowerSeries K)}

omit [CharZero K] in
lemma initial_zero (h : B * A = (PowerSeries.X ^ N : PowerSeries K) • (1 : Matrix _ _ _))
    {z : Window σ K d} (hz : z ∈ LinearMap.ker (sectionMap A d))
    (s : σ) (k : Fin d) (hk : k.val + N < d) : z (s,k) = 0 := by
  have hh (t : τ) : PowerSeries.X ^ d ∣ (A *ᵥ series z) t := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro m hm
    exact congrFun (LinearMap.mem_ker.mp hz) (t,⟨m,hm⟩)
  have he : PowerSeries.X ^ d ∣ (B *ᵥ (A *ᵥ series z)) s :=
    Finset.dvd_sum fun t _ => dvd_mul_of_dvd_right (hh t) _
  rw [mulVec_mulVec,h,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at he
  have hw := PowerSeries.X_pow_dvd_iff.mp he _ hk
  rw [PowerSeries.coeff_X_pow_mul,series,PowerSeries.coeff_mk,dite_eq_left k.isLt] at hw
  exact hw

omit [CharZero K] in
theorem section_bound (h : B * A = (PowerSeries.X ^ N : PowerSeries K) • (1 : Matrix _ _ _))
    (d : ℕ) : finrank K (LinearMap.ker (sectionMap A d)) ≤ Fintype.card σ * N := by
  by_cases hd : d ≤ N
  · have hh := Submodule.finrank_le (LinearMap.ker (sectionMap A d))
    rw [finrank_pi,Fintype.card_prod,Fintype.card_fin] at hh
    exact hh.trans (Nat.mul_le_mul_left _ hd)
  let tail : LinearMap.ker (sectionMap A d) →ₗ[K] Window σ K N :=
    { toFun := fun z j => z.val (j.1,⟨d - N + j.2.val,by omega⟩)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective tail := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    apply Subtype.ext
    funext ⟨s,k⟩
    by_cases hk : k.val + N < d
    · exact initial_zero h z.property s k hk
    let j : Fin N := ⟨k.val - (d-N),by omega⟩
    have he : (⟨d - N + j.val,by omega⟩ : Fin d) = k := Fin.ext (by dsimp [j]; omega)
    have hu := congrFun hz (s,j)
    change z.val (s,⟨d - N + j.val,by omega⟩) = 0 at hu
    rwa [he] at hu
  simpa only [Window,finrank_pi,Fintype.card_prod,Fintype.card_fin] using
    finrank_le_finrank_of_injective hi

theorem axis_bound (hn : 0 < n) (hq : slots n < q) :
    ∃ (T : Finset (Probe n q)) (N : ℕ), ∀ (K : Type) [Field K] [CharZero K]
      (p : Pol n q →+* K) (ξ : Fin n → K), ¬Ambient.Tests (RingHom.ker p) → ξ ≠ 0 →
      ∀ i : Fin n, ∃ a ∈ T, ∀ d : ℕ,
        finrank K (LinearMap.ker (sectionMap (axisMatrix p ξ i a) d)) ≤ slots n * N := by
  obtain ⟨T,N,h⟩ := axis_inverse hn hq
  refine ⟨T,N,fun K _ _ p ξ ht hz i => ?_⟩
  obtain ⟨a,ha,B,hB⟩ := h K p ξ ht hz i
  exact ⟨a,ha,fun d => by rw [← symSlot_card]; exact section_bound hB d⟩

end Gromov.CurvedNonlinear.Characteristic.Flow
end
