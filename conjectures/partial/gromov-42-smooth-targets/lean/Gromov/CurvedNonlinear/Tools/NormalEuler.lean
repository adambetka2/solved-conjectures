module

public import Gromov.Curved.Slice.Tangent
public import Gromov.CurvedNonlinear.Tools.SimpleSystem

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open LinearMap
variable {R K ι : Type} [CommRing R] [Algebra ℚ R] [Field K]
    (D : ι → Derivation ℚ R R) (p : R →+* K)

def depth (k : ℕ) (f : R) := ∀ l : List ι, l.length < k → p (repeatD D l f) = 0

lemma shift_depth {k : ℕ} {f : R} (h : depth D p (k+1) f) (i : ι) :
    depth D p k (D i f) := fun l hl => h (i::l) (by simp [hl])

lemma repeat_append (l m : List ι) (f : R) :
    repeatD D (l ++ m) f = repeatD D m (repeatD D l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => exact ih _

lemma repeat_commute (hc : Commutes D) (l : List ι) (i : ι) (f : R) :
    repeatD D l (D i f) = D i (repeatD D l f) := by
  change repeatD D (i::l) f = _
  rw [Slice.perm hc (show (i::l).Perm (l ++ [i]) by simpa using (List.perm_append_comm (l₁ := [i]) (l₂ := l))),repeat_append]
  rfl

lemma product_top (a f : R) (l : List ι) (h : depth D p l.length f) :
    p (repeatD D l (a*f)) = p a * p (repeatD D l f) := by
  induction l generalizing a f with
  | nil => exact map_mul _ _ _
  | cons i l ih =>
    have hv : depth D p l.length f := fun u hu => h u (by simp; omega)
    rw [repeatD,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm f,
      repeat_add,map_add,ih a _ (shift_depth D p h i),ih _ _ hv,h l (by simp),mul_zero,add_zero]
    rfl

lemma repeat_sum {α : Type} (s : Finset α) (g : α → R) (l : List ι) :
    repeatD D l (∑ i ∈ s, g i) = ∑ i ∈ s, repeatD D l (g i) := by
  induction l generalizing g with
  | nil => rfl
  | cons i l ih => rw [repeatD,map_sum,ih]; rfl

variable [Fintype ι]

def projects (b : ι → R) (c : R) :=
  (∀ i, p (b i) = 0) ∧ p c ≠ 0 ∧
  ∀ f, p f = 0 → ∀ i, ∑ j, p (D i (b j)) * p (D j f) = p c * p (D i f)

theorem projection (hp : Slice.Fractions p) : ∃ b c, projects D p b c := by
  classical
  let U := Slice.rows p D
  obtain ⟨π,hπ⟩ := U.subtype.exists_leftInverse_of_injective (ker_eq_bot.mpr U.subtype_injective)
  let e (i : ι) : ι → K := Pi.single i 1
  choose F t hF ht he using fun i => Slice.realize p hp (π (e i)).property
  choose d a hd ha using fun i => hp (t i)⁻¹
  let c := ∏ i, d i
  let u := fun i => a i * ∏ j ∈ Finset.univ.erase i, d j
  have hu (i : ι) : p (u i) * t i = p c := by
    unfold c u
    rw [map_mul,map_prod,map_prod,ha,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    field_simp [ht i]
  refine ⟨fun i => u i * F i,c,fun i => by simp [hF],
    by rw [show c = _ from rfl,map_prod]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => hd i),?_⟩
  intro f hf i
  let v := Slice.row p D f
  have hv : v ∈ U := Submodule.subset_span ⟨f,hf,rfl⟩
  have hw : ∑ j, v j • e j = v := by
    ext j
    simp [e,Finset.sum_apply,Pi.single_apply,mul_ite]
  have hw' : ∑ j, v j * (π (e j)).val i = v i := by
    have hh := congrArg U.subtype (show π (∑ j, v j • e j) = ⟨v,hv⟩ by
      rw [hw]; exact LinearMap.congr_fun hπ ⟨v,hv⟩)
    simpa [map_sum,Finset.sum_apply] using congrFun hh i
  change _ = p c * v i
  conv_rhs => rw [← hw',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul p (F j),hF,
    zero_mul,add_zero,he,← mul_assoc,hu]
  change _ * v j = _
  ring

def radial (b : ι → R) (f : R) := ∑ j, b j * D j f

theorem radial_top (hc : Commutes D) {b : ι → R} {c : R} (hb : projects D p b c)
    (l : List ι) (f : R) (h : depth D p l.length f) :
    p (repeatD D l (radial D b f)) = l.length * p c * p (repeatD D l f) := by
  induction l generalizing f with
  | nil =>
    simp [repeatD,radial,map_sum,hb.1]
  | cons i l ih =>
    have hh : D i (radial D b f) = radial D b (D i f) + ∑ j, D i (b j) * D j f := by
      unfold radial
      rw [map_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hc i j,mul_comm (D j f)]
    have hs : (∑ j, p (repeatD D l (D i (b j) * D j f))) =
        p c * p (repeatD D l (D i f)) := by
      rw [repeat_commute D hc,← hb.2.2 _ (h l (by simp)) i]
      apply Finset.sum_congr rfl
      intro j _
      rw [product_top D p _ _ _ (shift_depth D p h j),repeat_commute D hc]
    rw [repeatD,hh,repeat_add,map_add,ih _ (shift_depth D p h i),repeat_sum,map_sum,hs,
      List.length_cons,Nat.cast_add,Nat.cast_one,repeatD]
    ring

theorem raise_depth (hc : Commutes D) {b : ι → R} {c : R} (hb : projects D p b c)
    {k : ℕ} {f : R} (h : depth D p k f) :
    depth D p (k+1) ((k:R) * c * f - radial D b f) := by
  intro l hl
  have ht : depth D p l.length f := fun u hu => h u (by omega)
  have he (m : List ι) (x y : R) :
      repeatD D m (x-y) = repeatD D m x - repeatD D m y := by
    induction m generalizing x y with
    | nil => rfl
    | cons i m ih => rw [repeatD,map_sub,ih]; rfl
  rw [he,map_sub,product_top D p _ _ _ ht,map_mul,map_natCast,radial_top D p hc hb l f ht]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with heq|hlt
  · rw [heq,sub_self]
  rw [h l hlt,mul_zero,mul_zero,sub_self]

theorem approximation [CharZero K] (hc : Commutes D) {b : ι → R} {c : R}
    (hb : projects D p b c) {f : R} (hf : p f = 0) (k : ℕ) :
    ∃ a g, p a ≠ 0 ∧ depth D p (k+1) g ∧ a*f-g ∈ Ideal.span (Set.range b) := by
  induction k with
  | zero =>
    refine ⟨1,f,by simp,?_,by simp⟩
    rintro (_|⟨i,l⟩) hl
    · exact hf
    simp at hl
  | succ k ih =>
    obtain ⟨a,g,ha,hg,he⟩ := ih
    let d := ((k+1 : ℕ):R) * c
    have hd : p d ≠ 0 := by
      rw [show d = _ from rfl,map_mul,map_natCast]
      exact mul_ne_zero (by positivity) hb.2.1
    refine ⟨d*a,_,by rw [map_mul]; exact mul_ne_zero hd ha,raise_depth D p hc hb hg,?_⟩
    have hr : radial D b g ∈ Ideal.span (Set.range b) :=
      Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_range_self j)))
    change d*a*f-(d*g-radial D b g) ∈ _
    rw [mul_assoc,sub_sub_eq_add_sub,add_sub_right_comm,← mul_sub]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ he) hr

end Gromov.CurvedNonlinear.Characteristic.Simple
end
