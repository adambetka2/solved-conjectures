module

public import Gromov.CurvedNonlinear.Tools.NormalEuler

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

variable {ι R K : Type} [CommRing R] [Algebra ℚ R] [Field K]
    (D : ι → Derivation ℚ R R) (p : R →+* K)

def detects (s : Finset ι) :=
  ∀ f, p f = 0 → (∀ i ∈ s, p (D i f) = 0) → ∀ i, p (D i f) = 0

theorem axes [Fintype ι] (hp : Slice.Fractions p) :
    ∃ s : Finset ι, detects D p s ∧ Slice.rows p (fun i : ↥s => D i.val) = ⊤ := by
  classical
  have he : ∃ k : ℕ, ∃ s : Finset ι, detects D p s ∧ s.card = k :=
    ⟨_,Finset.univ,fun _ _ h i => h i (Finset.mem_univ _),rfl⟩
  obtain ⟨s,hs,hk⟩ := Nat.find_spec he
  refine ⟨s,hs,?_⟩
  by_contra ht
  obtain ⟨v,j,hj,hv⟩ := Slice.tangible p hp ht
  apply Nat.find_min he (show (s.erase j.val).card < Nat.find he by
    rw [← hk]; exact Finset.card_erase_lt_of_mem j.property)
  refine ⟨s.erase j.val,?_,rfl⟩
  intro f hf h
  apply hs _ hf
  intro i hi
  by_cases heq : i = j.val
  · subst i
    have hh := hv f hf
    rw [RingHom.mem_ker,map_sum,Finset.sum_eq_single j _ (by simp),map_mul] at hh
    · exact (mul_eq_zero.mp hh).resolve_left hj
    intro k _ hne
    rw [map_mul,h k.val (Finset.mem_erase.mpr ⟨mt Subtype.ext hne,k.property⟩),mul_zero]
  exact h i (Finset.mem_erase.mpr ⟨heq,hi⟩)

theorem detect_depth (hc : Commutes D) {s : Finset ι} (hs : detects D p s)
    {k : ℕ} {f : R} (h : depth (fun i : ↥s => D i.val) p k f) : depth D p k f := by
  induction k generalizing f with
  | zero => intro l hl; omega
  | succ k ih =>
    have prev := ih (f := f) fun l hl => h l (by omega)
    have hd (i : ↥s) : depth D p k (D i.val f) := ih (shift_depth _ _ h i)
    intro l hl
    cases l with
    | nil => exact h [] (Nat.succ_pos _)
    | cons i l =>
      have hh : l.length < k := Nat.lt_of_succ_lt_succ hl
      rw [repeatD,repeat_commute D hc]
      refine hs _ (prev l hh) (fun j hj => ?_) i
      rw [← repeat_commute D hc]
      exact hd ⟨j,hj⟩ l hh

def depthIdeal (k : ℕ) : Ideal R where
  carrier := {f | depth D p k f}
  zero_mem' := by
    intro l hl; clear hl
    suffices repeatD D l 0 = 0 by rw [this,map_zero]
    induction l with
    | nil => rfl
    | cons i l ih => rw [repeatD,map_zero]; exact ih
  add_mem' := fun {f g} hf hg l hl => by rw [repeat_add,map_add,hf l hl,hg l hl,add_zero]
  smul_mem' := fun a f hf l hl => by
    rw [smul_eq_mul,product_top D p a f l (fun u hu => hf u (by omega)),hf l hl,mul_zero]

lemma mul_depth {a f : R} (ha : p a = 0) {k : ℕ} (hf : f ∈ depthIdeal D p k) :
    a*f ∈ depthIdeal D p (k+1) := by
  intro l hl
  rw [product_top D p a f l (fun u hu => hf u (by omega)),ha,zero_mul]

lemma depth_mono {k t : ℕ} (h : k ≤ t) : depthIdeal D p t ≤ depthIdeal D p k :=
  fun _ hf l hl => hf l (hl.trans_le h)

lemma depth_one {f : R} : f ∈ depthIdeal D p 1 ↔ p f = 0 := by
  refine ⟨fun h => h [] (by simp),fun h => ?_⟩
  rintro (_|⟨i,l⟩) hl
  · exact h
  simp at hl

variable {S : Type} [CommRing S] [Algebra ℚ S]
    (E : ι → Derivation ℚ S S) (r : S →+* K) (ρ : R →+* S)

def fits (k : ℕ) (g : S) :=
  ∃ d a : R, r (ρ d) ≠ 0 ∧ ρ d * g - ρ a ∈ depthIdeal E r k

omit [Algebra ℚ R] in
lemma fits_add {k : ℕ} {x y : S} (hx : fits E r ρ k x) (hy : fits E r ρ k y) :
    fits E r ρ k (x+y) := by
  obtain ⟨d,a,hd,ha⟩ := hx
  obtain ⟨e,b,he,hb⟩ := hy
  refine ⟨d*e,e*a+d*b,by rw [map_mul,map_mul]; exact mul_ne_zero hd he,?_⟩
  rw [map_mul,map_add,map_mul,map_mul,show ρ d*ρ e*(x+y)-(ρ e*ρ a+ρ d*ρ b) =
    ρ e*(ρ d*x-ρ a)+ρ d*(ρ e*y-ρ b) by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)

omit [Algebra ℚ R] in
lemma fits_zero {k : ℕ} {x : S} (hx : x ∈ depthIdeal E r k) : fits E r ρ k x :=
  ⟨1,0,by simp,by simpa using hx⟩

omit [Algebra ℚ R] in
lemma fits_div {k : ℕ} {x : S} {c : R} (hc : r (ρ c) ≠ 0) (h : fits E r ρ k (ρ c*x)) :
    fits E r ρ k x := by
  obtain ⟨d,a,hd,ha⟩ := h
  exact ⟨d*c,a,by rw [map_mul,map_mul]; exact mul_ne_zero hd hc,by rw [map_mul,mul_assoc]; exact ha⟩

omit [Algebra ℚ R] in
lemma fits_mul {k : ℕ} {x : S} {c : R} (hc : r (ρ c) = 0) (h : fits E r ρ k x) :
    fits E r ρ (k+1) (ρ c*x) := by
  obtain ⟨d,a,hd,ha⟩ := h
  refine ⟨d,c*a,hd,?_⟩
  rw [map_mul,mul_left_comm,← mul_sub]
  exact mul_depth E r hc ha

omit [Algebra ℚ R] in
theorem dense [CharZero K] [Fintype ι] (hc : Commutes E)
    (hp : r.comp ρ = p) (hF : Slice.Fractions p)
    {u : ι → R} {c : R} (hu : projects E r (ρ ∘ u) (ρ c)) (k : ℕ) :
    ∀ x : S, fits E r ρ k x := by
  subst p
  induction k with
  | zero => exact fun x => fits_zero _ _ _ (by intro l hl; omega)
  | succ k ih =>
    cases k with
    | zero =>
      intro x
      obtain ⟨d,a,hd,ha⟩ := hF (r x)
      exact ⟨d,a,hd,(depth_one _ _).mpr (by rw [map_sub,map_mul]; exact sub_eq_zero.mpr ha.symm)⟩
    | succ k =>
      intro x
      obtain ⟨d,a,hd,ha⟩ := ih x
      let g := ρ d*x-ρ a
      have hs : fits E r ρ (k+2) (radial E (ρ ∘ u) g) := by
        unfold radial
        generalize (Finset.univ : Finset ι) = s
        classical
        induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty]; exact fits_zero _ _ _ (Ideal.zero_mem _)
        | @insert i t hi ht =>
          rw [Finset.sum_insert hi]
          exact fits_add _ _ _ (fits_mul _ _ _ (hu.1 i) (ih _)) ht
      have he := fits_zero E r ρ (raise_depth E r hc hu ha)
      have hr : fits E r ρ (k+2) g := by
        have hn : r (ρ (((k+1 : ℕ):R)*c)) ≠ 0 := by
          rw [map_mul,map_natCast,map_mul,map_natCast]
          exact mul_ne_zero (by positivity) hu.2.1
        apply fits_div _ _ _ hn
        rw [map_mul,map_natCast]
        simpa [g] using fits_add E r ρ he hs
      apply fits_div _ _ _ (show r (ρ d) ≠ 0 from hd)
      have hv : fits E r ρ (k+2) (ρ a) := ⟨1,a,by simp,by simp⟩
      simpa [g] using fits_add E r ρ hr hv

theorem full_projection [Fintype ι] (hp : r.comp ρ = p)
    (ht : ∀ i f, E i (ρ f) = ρ (D i f))
    (hf : Slice.Fractions p) (hr : Slice.rows p D = ⊤) :
    ∃ u c, projects E r (ρ ∘ u) (ρ c) := by
  obtain ⟨u,c,hu⟩ := projection D p hf
  have he (f : R) : r (ρ f) = p f := DFunLike.congr_fun hp f
  refine ⟨u,c,fun i => (he _).trans (hu.1 i),by rw [he]; exact hu.2.1,?_⟩
  intro g _ i
  let v := fun j => r (E j g)
  obtain ⟨a,t,ha,ht',hh⟩ := Slice.realize p hf (show v ∈ Slice.rows p D by rw [hr]; trivial)
  have ho := hu.2.2 a ha i
  simp only [Function.comp_apply,ht,he]
  simp only [hh,mul_left_comm _ t,← Finset.mul_sum] at ho
  exact mul_left_cancel₀ ht' ho

theorem transport_depth (hp : r.comp ρ = p)
    (ht : ∀ i f, E i (ρ f) = ρ (D i f)) {k : ℕ} {a : R}
    (h : ρ a ∈ depthIdeal E r k) : depth D p k a := by
  intro l hl
  have he (f : R) : repeatD E l (ρ f) = ρ (repeatD D l f) := by
    clear hl
    induction l generalizing f with
    | nil => rfl
    | cons i l ih => rw [repeatD,ht,ih]; rfl
  have hh := h l hl
  rw [he,← RingHom.comp_apply,hp] at hh
  exact hh

theorem normal_approximation [Fintype ι] [CharZero K] (hd : Commutes D)
    (hc : Commutes E) (hp : r.comp ρ = p) (ht : ∀ i f, E i (ρ f) = ρ (D i f))
    (hf : Slice.Fractions p) (k : ℕ) :
    ∃ J : Ideal S, (∀ a, ρ a ∈ J → depth D p k a) ∧
      ∀ x : S, ∃ d a : R, p d ≠ 0 ∧ ρ d * x - ρ a ∈ J := by
  obtain ⟨s,hs,hr⟩ := axes D p hf
  let D' := fun i : ↥s => D i.val
  let E' := fun i : ↥s => E i.val
  have ht' : ∀ i f, E' i (ρ f) = ρ (D' i f) := fun i => ht i.val
  obtain ⟨u,c,hu⟩ := full_projection D' p E' r ρ hp ht' hf hr
  refine ⟨depthIdeal E' r k,fun a ha =>
    detect_depth D p hd hs (transport_depth D' p E' r ρ hp ht' ha),fun x => ?_⟩
  obtain ⟨d,a,hd',ha⟩ := dense p E' r ρ (fun i j => hc i.val j.val) hp hf hu k x
  exact ⟨d,a,by rw [← hp]; exact hd',ha⟩

end Gromov.CurvedNonlinear.Characteristic.Simple
end
