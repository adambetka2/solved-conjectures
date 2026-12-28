module

public import Gromov.CurvedNonlinear.Tools.DiscPoint
public import Gromov.CurvedNonlinear.Tools.GaussDerivation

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
variable {I : Ideal (discSeries ι K)}
variable {S : discSeries κ K →+* discSeries ι K}
    {J : Type} [Fintype J] {z : J → discSeries ι K}
variable {L : Type} [Field L] {ψ : discSeries ι K →+* L} {W : ValuationSubring L}

def discDeriv (i : ι) (f : discSeries ι K) : discSeries ι K := by
  refine ⟨pderiv i f.val,restricted_one.mpr ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : Tendsto (fun n => n + Finsupp.single i 1) cofinite cofinite :=
    (add_left_injective (Finsupp.single i 1 : ι →₀ ℕ)).tendsto_cofinite
  filter_upwards [hh.eventually (coeff_small f hε)] with n hn
  rw [Real.dist_eq,sub_zero,abs_norm,coeff_pderiv,disc_norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (disc_le _)) hn

lemma discDeriv_add (i : ι) (f g : discSeries ι K) :
    discDeriv i (f+g) = discDeriv i f + discDeriv i g :=
  Subtype.ext (map_add (pderiv i) f.val g.val)

lemma discDeriv_mul (i : ι) (f g : discSeries ι K) :
    discDeriv i (f*g) = f * discDeriv i g + g * discDeriv i f :=
  Subtype.ext (Derivation.leibniz (pderiv i) f.val g.val)

lemma discDeriv_const (i : ι) (b : disc K) :
    discDeriv i (constDisc ι b) = 0 := Subtype.ext pderiv_C

lemma discDeriv_axis (i j : ι) :
    discDeriv i (axis K j) = if j = i then 1 else 0 := by
  apply Subtype.ext
  change pderiv i (MvPowerSeries.X j : MvPowerSeries ι (disc K)) = _
  rw [pderiv_X]
  split <;> simp_all

lemma discDeriv_sub (i : ι) (f g : discSeries ι K) :
    discDeriv i (f-g) = discDeriv i f - discDeriv i g :=
  Subtype.ext (map_sub (pderiv i) f.val g.val)

lemma discDeriv_scale (i : ι) (a : disc K) (f : discSeries ι K) :
    discDeriv i (constDisc ι a * f) = constDisc ι a * discDeriv i f := by
  rw [discDeriv_mul,discDeriv_const,mul_zero,add_zero]

lemma chain_poly [Fintype κ] (hS : substitution y S) (i : ι)
    (P : MvPolynomial κ (disc K)) :
    discDeriv i (S (discPoly P)) =
      ∑ j, S (discDeriv j (discPoly P)) * discDeriv i (y j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [discPoly_C,hS.const,discDeriv_const,map_zero,zero_mul,Finset.sum_const_zero]
  | add P Q hp hq =>
    simp only [map_add,discDeriv_add,add_mul,Finset.sum_add_distrib,hp,hq]
  | mul_X P j hp =>
    simp only [map_mul,discPoly_X,hS.axis,discDeriv_mul,discDeriv_axis,hp,
      map_add,apply_ite S,map_zero,ite_mul,mul_ite,mul_zero,mul_one,
      add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
    simp

lemma substitution.chain [Fintype κ] (hS : substitution y S) (hc : c ≠ 0) (hs : ‖c‖ < 1)
    (i : ι) (f : discSeries κ K) :
    discDeriv i (S f) = ∑ j, S (discDeriv j f) * discDeriv i (y j) := by
  apply sub_eq_zero.mp
  apply series_separated hs
  intro n
  obtain ⟨P,Q,hQ⟩ := poly_approx f (pow_ne_zero n hc)
  rw [sub_eq_iff_eq_add'.mp hQ]
  simp only [map_add,map_mul,hS.const,discDeriv_add,discDeriv_scale,chain_poly hS,
    add_mul,Finset.sum_add_distrib,add_sub_add_left_eq_sub]
  rw [← map_pow]
  simp only [mul_assoc,← Finset.mul_sum,← mul_sub]
  exact dvd_mul_right _ _

variable [CharZero L] {T : Derivation ℚ L L}

omit [Fintype J] in
lemma discPoint.controlled (hp : discPoint ψ S W) (hS : substitution y S)
    (ht : ∀ a : disc K, T (ψ (constDisc ι a)) = 0)
    (hd : ∀ f, T (ψ (S f)) ∈ W) (f : discSeries κ K) :
    W.valuation (T (ψ (S f))) ≤ W.valuation (ψ (S f)) := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨b,g,_,rfl,i,hi⟩ := series_normalize hf
  rw [map_mul,hS.const,map_mul,Derivation.leibniz,ht,smul_zero,add_zero,smul_eq_mul,
    map_mul,map_mul,hp.2.2 g ⟨i,hi⟩]
  exact mul_le_mul_of_nonneg_left ((W.valuation_le_one_iff _).mpr (hd g)) zero_le

omit [Fintype J] in
lemma fraction_bound {A : Type} [CommRing A] (p : A →+* L)
    (h : ∀ a, W.valuation (T (p a)) ≤ W.valuation (p a))
    (x : Subfield.closure (Set.range p)) :
    W.valuation (T (x:L)) ≤ W.valuation (x:L) := by
  obtain ⟨x,hx⟩ := x
  have hr : Subring.closure (Set.range p) ≤ p.range :=
    Subring.closure_le.mpr fun _ h => h
  obtain ⟨a,ha,b,hb,rfl⟩ := Subfield.mem_closure_iff.mp hx
  obtain ⟨u,rfl⟩ := hr ha
  obtain ⟨v,rfl⟩ := hr hb
  exact controlled_div (h _) (h _)

omit [Fintype J] in
lemma discPoint.algebraic [Fintype κ] [Fintype ι] [IsAlgClosed L]
    (hp : discPoint ψ S W) (hS : substitution y S)
    (hi : ∀ f, IsIntegral (Subfield.closure (Set.range (ψ.comp S))) (ψ f))
    (hc : c ≠ 0) (hs : ‖c‖ < 1)
    (hv : unramifiedIntegers W.valuation)
    {v : ι → L} (ht : ∀ f, T (ψ f) = ∑ i, ψ (discDeriv i f) * v i)
    (hy : ∀ j, T (ψ (y j)) ∈ W) :
    ∀ f, W.valuation (T (ψ f)) ≤ W.valuation (ψ f) := by
  have hh (f : discSeries κ K) :
      T (ψ (S f)) = ∑ j, ψ (S (discDeriv j f)) * T (ψ (y j)) := by
    simp only [ht,hS.chain hc hs,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  have hd (f : discSeries κ K) : T (ψ (S f)) ∈ W := by
    rw [hh]
    exact W.toSubring.sum_mem fun j _ => W.toSubring.mul_mem (hp.1 _) (hy j)
  have he (a : disc K) : T (ψ (constDisc ι a)) = 0 := by
    simp only [ht,discDeriv_const,map_zero,zero_mul,Finset.sum_const_zero]
  have hw := fraction_bound (T := T) (W := W) (ψ.comp S) (hp.controlled hS he hd)
  exact fun f => algebraic_bound hv hw (hi f)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
