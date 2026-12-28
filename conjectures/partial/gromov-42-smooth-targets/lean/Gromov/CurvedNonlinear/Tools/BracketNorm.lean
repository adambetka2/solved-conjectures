module

public import Gromov.CurvedNonlinear.Tools.HorizontalDisc
public import Gromov.CurvedNonlinear.Tools.IntegralPlane

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open scoped Classical

variable {ι κ R A L : Type} [Fintype κ] [CommRing R] [Algebra ℚ R] [CommRing A] [Field L]
    {D : ι → Derivation ℚ R R} {Q : Ideal R} {l r : κ → ι} {p : R →+* L}
    {W : ValuationSubring L}

def alternatingForm (l r : κ → ι) (x y : ι → A) :=
  ∑ i, (x (l i) * y (r i) - y (l i) * x (r i))

def skew (D : ι → Derivation ℚ R R) (l r : κ → ι) (f g : R) :=
  alternatingForm l r (fun i => D i f) (fun i => D i g)

def isotropic (D : ι → Derivation ℚ R R) (l r : κ → ι) (Q : Ideal R) :=
  ∀ f ∈ Q, ∀ g ∈ Q, skew D l r f g ∈ Q

def symbolRows (p : R →+* L) (D : ι → Derivation ℚ R R) (Q : Ideal R) :=
  Submodule.span L (Slice.row p D '' (Q : Set R))

lemma skew_value (l r : κ → ι) (p : R →+* L) (D : ι → Derivation ℚ R R) (f g : R) :
    p (skew D l r f g) = alternatingForm l r (Slice.row p D f) (Slice.row p D g) := by
  simp only [skew,alternatingForm,map_sum,map_sub,map_mul,Slice.row]

lemma alternating_left {x y : ι → L} {s : Set (ι → L)}
    (h : ∀ a ∈ s, alternatingForm l r a y = 0)
    (hx : x ∈ Submodule.span L s) : alternatingForm l r x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => simp [alternatingForm]
  | add a b _ _ ha hb =>
    have he : alternatingForm l r (a+b) y = alternatingForm l r a y + alternatingForm l r b y := by
      unfold alternatingForm
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply];ring
    rw [he,ha,hb,zero_add]
  | smul a b _ hb =>
    have he : alternatingForm l r (a • b) y = a * alternatingForm l r b y := by
      unfold alternatingForm
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply,smul_eq_mul];ring
    rw [he,hb,mul_zero]

lemma alternating_swap (l r : κ → ι) (x y : ι → A) :
    alternatingForm l r x y = -alternatingForm l r y x := by
  simp only [alternatingForm,← Finset.sum_neg_distrib,neg_sub]

lemma symbol_isotropic (hi : isotropic D l r Q) (hp : Q ≤ RingHom.ker p)
    {x y : ι → L} (hx : x ∈ symbolRows p D Q) (hy : y ∈ symbolRows p D Q) :
    alternatingForm l r x y = 0 := by
  apply alternating_left _ hx
  rintro _ ⟨f,hf,rfl⟩
  rw [alternating_swap,neg_eq_zero]
  apply alternating_left _ hy
  rintro _ ⟨g,hg,rfl⟩
  rw [← skew_value]
  exact hp (hi _ hg _ hf)

lemma product_bound {x y x' y' t a b : L}
    (hx : W.valuation (t*(x-x')) ≤ W.valuation a) (hy : W.valuation (t*(y-y')) ≤ W.valuation b)
    (hx' : x' ∈ W) (hy' : y ∈ W) :
    W.valuation (t * (x*y-x'*y')) ≤ max (W.valuation a) (W.valuation b) := by
  rw [show t * (x*y-x'*y') = t*(x-x')*y + t*(y-y')*x' by ring]
  apply (W.valuation.map_add _ _).trans
  rw [map_mul,map_mul]
  exact max_le_max ((mul_le_of_le_one_right zero_le ((W.valuation_le_one_iff _).mpr hy')).trans hx)
    ((mul_le_of_le_one_right zero_le ((W.valuation_le_one_iff _).mpr hx')).trans hy)

lemma alternating_bound {x y x' y' : ι → L} {t a b : L}
    (hx : ∀ i, W.valuation (t*(x i-x' i)) ≤ W.valuation a)
    (hy : ∀ i, W.valuation (t*(y i-y' i)) ≤ W.valuation b)
    (hx₀ : ∀ i, x i ∈ W) (hy₀ : ∀ i, y i ∈ W)
    (hx' : ∀ i, x' i ∈ W) (hy' : ∀ i, y' i ∈ W)
    (hz : alternatingForm l r x' y' = 0) :
    W.valuation (t * alternatingForm l r x y) ≤ max (W.valuation a) (W.valuation b) := by
  rw [← sub_zero (alternatingForm l r x y),← hz,alternatingForm,alternatingForm,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  apply W.valuation.map_sum_le
  intro i _
  rw [sub_sub_sub_comm,mul_sub]
  apply (W.valuation.map_sub _ _).trans
  exact max_le (product_bound (hx _) (hy _) (hx' _) (hy₀ _))
    (by rw [max_comm];exact product_bound (hy _) (hx _) (hy' _) (hx₀ _))

variable [Fintype ι] {N : ι → ι → L}

def tangentAxis (N : ι → ι → L) (i j : ι) := (if i = j then 1 else 0) - N j i

omit [Fintype κ] in
lemma transverse_pair (x : ι → L) (N : ι → ι → L) (i : ι) :
    (∑ j, x j * tangentAxis N i j) = x i - sectionAt N x i := by
  simp only [tangentAxis,sectionAt,mul_sub,mul_ite,mul_one,mul_zero,
    Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

omit [Fintype ι] [Fintype κ] in
lemma tangentAxis_integral (hN : ∀ i j, N i j ∈ W) (i j) : tangentAxis N i j ∈ W := by
  apply W.toSubring.sub_mem _ (hN j i)
  split
  · exact W.one_mem
  exact W.zero_mem

omit [Fintype κ] in
lemma projected_integral (hN : ∀ i j, N i j ∈ W)
    {x : ι → L} (hx : ∀ i, x i ∈ W) (i) : sectionAt N x i ∈ W :=
  W.toSubring.sum_mem fun j _ => W.toSubring.mul_mem (hx j) (hN j i)

omit [Fintype κ] in
lemma projected_mem {U : Submodule L (ι → L)} (hN : ChartPlane U N) (x : ι → L) :
    sectionAt N x ∈ U := by
  rw [section_sum]
  exact U.sum_mem fun j _ => U.smul_mem _ (hN.rows _)

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {a : R →+* K} {c : disc K} {b : ι → R} {h : R} {hd : Commutes D}
    {u : R →+* discSeries ι K} {ψ : discSeries ι K →+* L}

omit [Fintype κ] in
lemma gradient_bound (hn : normalSystem D Q b h)
    (ht : transverseDisc D b h u ψ) (hh : ψ (u h) ≠ 0)
    (hp : onDisc hd a c u) (hw : discBound ψ W)
    (hN : ChartPlane (symbolRows (ψ.comp u) D Q) N)
    (he : ∀ i j, N i j ∈ W) (f : R) (i : ι) :
    W.valuation (ψ (constDisc ι c) *
      (Slice.row (ψ.comp u) D f i - sectionAt N (Slice.row (ψ.comp u) D f) i)) ≤
      W.valuation (ψ (u f)) := by
  have ht' : discTangent ψ (tangentAxis N i) := by
    apply transverse_velocity ht hh
    intro j
    have hm : Slice.row (ψ.comp u) D (b j) ∈ symbolRows (ψ.comp u) D Q :=
      Submodule.subset_span (Set.mem_image_of_mem _ (hn.1 j))
    exact (transverse_pair (Slice.row (ψ.comp u) D (b j)) N i).trans
      (sub_eq_zero.mpr (congrFun (hN.total _ hm).symm i))
  have hh' := hw _ ht' (tangentAxis_integral he i) (u f)
  rw [← transverse_pair]
  simp only [hp.diff,map_mul,mul_assoc,← Finset.mul_sum] at hh'
  exact hh'

theorem bracket_bound (hi : isotropic D l r Q) (hn : normalSystem D Q b h)
    (ht : transverseDisc D b h u ψ) (hh : ψ (u h) ≠ 0)
    (hp : onDisc hd a c u) (hw : discBound ψ W) (hl : Q ≤ RingHom.ker (ψ.comp u))
    (hb : ∀ f, ψ f ∈ W) (f g : R) :
    W.valuation (ψ (constDisc ι c) * ψ (u (skew D l r f g))) ≤
      max (W.valuation (ψ (u f))) (W.valuation (ψ (u g))) := by
  obtain ⟨N,hN,he⟩ := integral_plane W (symbolRows (ψ.comp u) D Q)
  have hz := gradient_bound hn ht hh hp hw hN he
  rw [← RingHom.comp_apply ψ u,skew_value]
  exact alternating_bound (hz f) (hz g) (fun _ => hb _) (fun _ => hb _)
    (projected_integral he (fun _ => hb _)) (projected_integral he (fun _ => hb _))
    (symbol_isotropic hi hl (projected_mem hN _) (projected_mem hN _))

end Gromov.CurvedNonlinear.Characteristic.Simple
end
