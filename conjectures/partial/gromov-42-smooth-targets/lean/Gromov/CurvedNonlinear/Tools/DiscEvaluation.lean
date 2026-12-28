module

public import Gromov.CurvedNonlinear.Tools.SeriesPrecision

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open MvPowerSeries IsLocalRing Filter
open scoped Classical Topology

variable {ι K : Type} [NormedField K] [IsUltrametricDist K]
variable {κ : Type} {c : disc K} {y : κ → discSeries ι K}

lemma eval_exists [CompleteSpace K] (hc : c ≠ 0) (hs : ‖c‖ < 1)
    (y : κ → discSeries ι K) (f : discSeries κ K) :
    ∃ b : discSeries ι K, ∀ (n : ℕ) (Q : MvPolynomial κ (disc K)),
      constDisc κ c ^ n ∣ f - discPoly Q →
        constDisc ι c ^ n ∣ b - MvPolynomial.eval₂Hom (constDisc ι) y Q := by
  obtain ⟨P,g,rfl,hg⟩ := series_expand hc f
  obtain ⟨b,hb⟩ := series_rec hs (fun j => MvPolynomial.eval₂Hom (constDisc ι) y (P j))
  refine ⟨b 0,fun n Q hQ => ?_⟩
  let S := ∑ i ∈ Finset.range n, MvPolynomial.C c ^ i * P i
  have hh : constDisc κ c ^ n ∣ g 0 - discPoly S := by
    refine ⟨g n,?_⟩
    rw [discPoly_eq] at hg ⊢
    exact series_approximation _ _ hg n
  have hP : constDisc κ (c^n) ∣ discPoly (S-Q) := by
    rw [map_pow,map_sub]
    simpa only [sub_sub_sub_cancel_left] using dvd_sub hQ hh
  have he : constDisc ι c ^ n ∣
      MvPolynomial.eval₂Hom (constDisc ι) y S - MvPolynomial.eval₂Hom (constDisc ι) y Q := by
    have := map_dvd (MvPolynomial.eval₂Hom (constDisc ι) y) (poly_divide hP)
    rwa [map_sub,MvPolynomial.eval₂Hom_C,map_pow] at this
  have he' : constDisc ι c ^ n ∣ b 0 - MvPolynomial.eval₂Hom (constDisc ι) y S :=
    ⟨b n,series_approximation _ y hb n⟩
  simpa only [sub_add_sub_cancel] using dvd_add he' he

lemma series_approx_power (hc : c ≠ 0) (f : discSeries ι K) (n : ℕ) :
    ∃ P : MvPolynomial ι (disc K), constDisc ι c ^ n ∣ f - discPoly P := by
  rw [← map_pow]
  exact poly_approx _ (pow_ne_zero _ hc)

lemma product_precision {A : Type} [CommRing A] {a b d e t : A}
    (h : t ∣ a - b) (h' : t ∣ d - e) : t ∣ a*d - b*e := by
  rw [show a*d - b*e = (a-b)*d+b*(d-e) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right h' _)

def substitution (y : κ → discSeries ι K) (S : discSeries κ K →+* discSeries ι K) :=
  ∀ P : MvPolynomial κ (disc K), S (discPoly P) = MvPolynomial.eval₂Hom (constDisc ι) y P

theorem series_substitute [CompleteSpace K] (hc : c ≠ 0) (hs : ‖c‖ < 1)
    (y : κ → discSeries ι K) :
    ∃ S : discSeries κ K →+* discSeries ι K, substitution y S := by
  choose S hS using eval_exists hc hs y
  let E := MvPolynomial.eval₂Hom (constDisc ι) y
  have hp (P : MvPolynomial κ (disc K)) : S (discPoly P) = E P :=
    sub_eq_zero.mp (series_separated hs fun n => hS _ n P (by rw [sub_self]; exact dvd_zero _))
  have ha (a b) : S (a+b) = S a + S b := by
    apply sub_eq_zero.mp
    apply series_separated hs
    intro n
    obtain ⟨P,hP⟩ := series_approx_power hc a n
    obtain ⟨Q,hQ⟩ := series_approx_power hc b n
    have hh := hS (a+b) n (P+Q) (by rw [map_add,add_sub_add_comm];exact dvd_add hP hQ)
    have h' := dvd_sub hh (dvd_add (hS _ _ _ hP) (hS _ _ _ hQ))
    rw [map_add,← add_sub_add_comm,sub_sub_sub_cancel_right] at h'
    exact h'
  have hm (a b) : S (a*b) = S a * S b := by
    apply sub_eq_zero.mp
    apply series_separated hs
    intro n
    obtain ⟨P,hP⟩ := series_approx_power hc a n
    obtain ⟨Q,hQ⟩ := series_approx_power hc b n
    have hh := hS (a*b) n (P*Q) (by rw [map_mul];exact product_precision hP hQ)
    have h' := dvd_sub hh (product_precision (hS _ _ _ hP) (hS _ _ _ hQ))
    rw [map_mul,sub_sub_sub_cancel_right] at h'
    exact h'
  exact ⟨{ toFun := S
           map_zero' := by simpa using hp 0
           map_one' := by simpa using hp 1
           map_mul' := hm
           map_add' := ha },hp⟩

variable {S : discSeries κ K →+* discSeries ι K}

lemma substitution.const (hs : substitution y S) (a : disc K) :
    S (constDisc κ a) = constDisc ι a := by
  rw [← discPoly_C,hs _,MvPolynomial.eval₂Hom_C]

lemma substitution.axis (hs : substitution y S) (i : κ) : S (axis K i) = y i := by
  rw [← discPoly_X,hs _,MvPolynomial.eval₂Hom_X']

end Gromov.CurvedNonlinear.Characteristic.Simple
end
