module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Gromov.CurvedNonlinear.Tools.SimpleSystem

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open MvPowerSeries
open scoped Classical

variable {ι J A : Type} [Fintype J] [CommRing A]
    {w : (ι →₀ ℕ) →+ ℕ} {a : J → (ι →₀ ℕ)} {g : J → MvPowerSeries ι A}

lemma order_fix {X Y : Type} [Zero Y] (m : X → ℕ) (f : (X → Y) → X → Y)
    (hf : ∀ u v x, (∀ y, m y < m x → u y = v y) → f u x = f v x) :
    ∃ u, ∀ x, u x = f u x := by
  let r (a b : X) := m a < m b
  have hw : WellFounded r := InvImage.wf m Nat.lt_wfRel.wf
  let F (x) (g : ∀ y, r y x → Y) := f (fun y => if h : r y x then g y h else 0) x
  refine ⟨hw.fix F,fun x => ?_⟩
  rw [WellFounded.fix_eq hw F x]
  exact hf _ _ x (fun y hy => dite_eq_left hy)

def covered (a : J → (ι →₀ ℕ)) (n : ι →₀ ℕ) := ∃ j, a j ≤ n

def chosen (a : J → (ι →₀ ℕ)) (n : ι →₀ ℕ) (j : J) :=
  ∃ h : covered a n, h.choose = j

def pieces (a : J → (ι →₀ ℕ)) (v : (ι →₀ ℕ) → A) (j : J) : MvPowerSeries ι A :=
  fun b => if chosen a (a j + b) j then v (a j + b) else 0

omit [Fintype J] in
lemma coeff_pieces (v : (ι →₀ ℕ) → A) (j : J) (b : ι →₀ ℕ) :
    coeff b (pieces a v j) = if chosen a (a j + b) j then v (a j + b) else 0 := rfl

lemma pieces_sum (v : (ι →₀ ℕ) → A) {n : ι →₀ ℕ} (h : covered a n) :
    coeff n (∑ j, monomial (a j) 1 * pieces a v j) = v n := by
  rw [map_sum,Finset.sum_eq_single_of_mem h.choose (Finset.mem_univ _)]
  · rw [coeff_monomial_mul,ite_eq_left h.choose_spec,one_mul,coeff_pieces,
      add_tsub_cancel_of_le h.choose_spec,ite_eq_left (show chosen a n h.choose from ⟨h,rfl⟩)]
  intro j _ hj
  rw [coeff_monomial_mul]
  split_ifs with hle
  · rw [one_mul,coeff_pieces,add_tsub_cancel_of_le hle]
    exact ite_eq_right fun ⟨_,he⟩ => hj he.symm
  rfl

def leading (w : (ι →₀ ℕ) →+ ℕ) (b : ι →₀ ℕ) (f : MvPowerSeries ι A) :=
  coeff b f = 1 ∧ ∀ n, n ≠ b → coeff n f ≠ 0 → w b < w n

lemma pieces_decrease (hg : ∀ j, leading w (a j) (g j))
    (u v : (ι →₀ ℕ) → A) (n) (h : ∀ t, w t < w n → u t = v t) :
    coeff n (∑ j, (g j - monomial (a j) 1) * pieces a u j) =
      coeff n (∑ j, (g j - monomial (a j) 1) * pieces a v j) := by
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ hxy
  simp only [Finset.mem_antidiagonal] at hxy
  subst n
  by_cases he : x = a j
  · simp [he,(hg j).1]
  rw [map_sub,coeff_monomial,ite_eq_right he,sub_zero]
  by_cases hz : coeff x (g j) = 0
  · simp [hz]
  have hl : w (a j + y) < w (x + y) := by
    rw [map_add,map_add];exact Nat.add_lt_add_right ((hg j).2 x he hz) _
  rw [coeff_pieces,coeff_pieces,h _ hl]

lemma series_division (hg : ∀ j, leading w (a j) (g j)) (f : MvPowerSeries ι A) :
    ∃ B : J → MvPowerSeries ι A, ∀ n, covered a n →
      coeff n (f - ∑ j, g j * B j) = 0 := by
  let d (u : (ι →₀ ℕ) → A) := ∑ j, (g j - monomial (a j) 1) * pieces a u j
  obtain ⟨u,hu⟩ := order_fix w (fun v n => coeff n (f - d v)) (by
    intro u v n h
    rw [map_sub,map_sub,pieces_decrease hg u v n h])
  refine ⟨pieces a u,fun n hn => ?_⟩
  have he : f - ∑ j, g j * pieces a u j =
      (f - d u) - ∑ j, monomial (a j) 1 * pieces a u j := by
    simp only [d,sub_mul,Finset.sum_sub_distrib]
    abel
  rw [he,map_sub,pieces_sum u hn,← hu,sub_self]

end Gromov.CurvedNonlinear.Characteristic.Simple
end
