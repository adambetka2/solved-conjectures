module

public import Gromov.CurvedNonlinear.Tools.NormalVariation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Variation

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}
variable {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

open Relations Matrix

variable {ι κ : Type} [Fintype ι]

omit [CharZero K] in
theorem residual {R F : Type} [CommRing R] [Field F] {φ : R →+* K} {r : R →+* F}
    (hr : Function.Injective r) (A : κ → ι → R)
    (hg : rowRank r A = Fintype.card ι) (hp : rowRank φ A + 1 = Fintype.card ι) :
    ∃ (α : Type) (_ : Fintype α) (u : α → κ) (w : ι → R) (j : κ),
      Fintype.card α + 1 = Fintype.card ι ∧ Function.Injective u ∧
      LinearIndependent K (Relations.change φ (A ∘ u)) ∧ annihilates (A ∘ u) w ∧
      φ ∘ w ≠ 0 ∧ annihilates (Relations.change φ A) (φ ∘ w) ∧ A j ⬝ᵥ w ≠ 0 := by
  classical
  obtain ⟨α,u,hi,he,hu⟩ := exists_linearIndependent' K (Relations.change φ A)
  have := hu.finite
  let _ := Fintype.ofFinite α
  have hc : Fintype.card α + 1 = Fintype.card ι := by
    rwa [← finrank_span_eq_card hu,he]
  have hs : rowRank r (A ∘ u) ≤ rowRank φ (A ∘ u) := by
    have hu' : LinearIndependent K (Relations.change φ (A ∘ u)) := hu
    unfold rowRank
    rw [finrank_span_eq_card hu']
    exact finrank_range_le_card _
  obtain ⟨d,P,hd,hP,h⟩ := project_relations hr hs
  have hm := rank_nullity φ A
  have hh : Nontrivial (LinearMap.ker (Matrix.of (Relations.change φ A)).mulVecLin) :=
    Module.finrank_pos_iff.mp (show 0 < Module.finrank K
      (LinearMap.ker (Matrix.of (Relations.change φ A)).mulVecLin) by omega)
  obtain ⟨z,hz⟩ := exists_ne (0 : LinearMap.ker (Matrix.of (Relations.change φ A)).mulVecLin)
  have hz' : z.val ≠ 0 := fun h => hz (Subtype.ext h)
  have ha : ∃ i, φ ∘ P i ≠ 0 := by
    by_contra! h0
    have he := h z.val (fun a => congrFun (LinearMap.mem_ker.mp z.property) (u a))
    have hh := smul_ne_zero hd hz'
    exact hh (he.symm.trans (Finset.sum_eq_zero fun i _ => by rw [h0,smul_zero]))
  obtain ⟨i,hi'⟩ := ha
  have hv : annihilates (Relations.change φ A) (φ ∘ P i) := by
    refine restrict_rows (A := Relations.change φ A) (r := RingHom.id K) (u := u)
      (RingHom.id K).injective hu ?_ ?_
    · change rowRank φ A ≤ Fintype.card α
      omega
    intro a
    simpa only [dotProduct,map_sum,map_mul,map_zero,Function.comp_apply,restrictColumns,
      Relations.change] using congrArg φ (hP i a)
  have hw : ∃ j, A j ⬝ᵥ P i ≠ 0 := by
    by_contra! h0
    have hker : LinearMap.ker (Matrix.of (Relations.change r A)).mulVecLin = ⊥ := by
      have hh := rank_nullity r A
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hmem : r ∘ P i ∈ LinearMap.ker (Matrix.of (Relations.change r A)).mulVecLin := by
      apply LinearMap.mem_ker.mpr
      funext a
      change Relations.change r A a ⬝ᵥ (r ∘ P i) = 0
      simpa only [dotProduct,map_sum,map_mul,map_zero,Function.comp_apply,Relations.change]
        using congrArg r (h0 a)
    rw [hker,Submodule.mem_bot] at hmem
    apply hi'
    funext a
    have he : P i a = 0 := hr ((congrFun hmem a).trans (map_zero _).symm)
    simp [he]
  obtain ⟨j,hj⟩ := hw
  exact ⟨α,inferInstance,u,_,j,hc,hi,hu,hP i,hi',hv,hj⟩

abbrev background (n q : ℕ) := variation (n := n) (q := q) ∅

lemma vertical_commutes (t : Universal.Index n q) (f : Pol n q)
    (l : List (Outside (n := n) (q := q) ∅)) :
    repeatD (background n q) l (Ambient.diff t f) =
      Ambient.diff t (repeatD (background n q) l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [repeatD,repeatD]
    have he : background n q i (Ambient.diff t f) = Ambient.diff t (background n q i f) :=
      pderiv_comm _ _ _
    rw [he,ih]

theorem detect (f : Pol n q) (hf : f ≠ 0) :
    ∃ l, l.length ≤ f.totalDegree ∧
      repeatD (background n q) l f ∉ Dilation.zeroPrime n q := by
  classical
  by_cases hh : f.vars.Nonempty
  · obtain ⟨i,hi⟩ := hh
    have hl := drop_total hi
    obtain ⟨l,hd,hn⟩ := detect (pderiv i f) (used hi)
    cases i with
    | inl t =>
      refine ⟨l,by omega,fun he => hn ?_⟩
      change repeatD (background n q) l (Ambient.diff t f) ∈ Dilation.zeroPrime n q
      rw [vertical_commutes,RingHom.mem_ker,Dilation.project_partial,
        show Dilation.project (repeatD (background n q) l f) = 0 from he,map_zero]
    | inr j => exact ⟨⟨j,by simp⟩ :: l,by simp only [List.length_cons]; omega,hn⟩
  have he := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hh)
  refine ⟨[],Nat.zero_le _,?_⟩
  change Dilation.project f ≠ 0
  rw [he] at hf ⊢
  simpa [Dilation.project] using hf
termination_by f.totalDegree

omit [CharZero K] in
theorem least_order (hp : RingHom.ker p = Dilation.zeroPrime n q)
    (f : Pol n q) (hf : f ≠ 0) (hz : p f = 0) :
    ∃ l, 0 < l.length ∧ l.length ≤ f.totalDegree ∧ p (repeatD (background n q) l f) ≠ 0 ∧
      ∀ w, w.length < l.length → p (repeatD (background n q) w f) = 0 := by
  classical
  let D (m : ℕ) := ∃ l, l.length = m ∧ p (repeatD (background n q) l f) ≠ 0
  obtain ⟨w,hw,hh⟩ := detect f hf
  rw [← hp,RingHom.mem_ker] at hh
  have he : ∃ m, D m := ⟨_,w,rfl,hh⟩
  obtain ⟨l,hl,hn⟩ := Nat.find_spec he
  have hl' : l.length ≤ w.length := hl.le.trans (Nat.find_min' he ⟨w,rfl,hh⟩)
  refine ⟨l,?_,hl'.trans hw,hn,fun k hk => ?_⟩
  · cases l
    · exact (hn hz).elim
    · simp
  by_contra ht
  exact Nat.find_min he (hk.trans_eq hl) ⟨k,rfl,ht⟩

omit [CharZero K] in
theorem pivot_order (hp : RingHom.ker p = Dilation.zeroPrime n q)
    (A : κ → ι → Pol n q)
    (hg : rowRank (Frame.genericPoint n q) A = Fintype.card ι)
    (hr : rowRank p A + 1 = Fintype.card ι) :
    ∃ (α : Type) (_ : Fintype α) (u : α → κ) (w : ι → Pol n q) (j : κ),
      Fintype.card α + 1 = Fintype.card ι ∧ Function.Injective u ∧
      LinearIndependent K (Relations.change p (A ∘ u)) ∧ annihilates (A ∘ u) w ∧
      p ∘ w ≠ 0 ∧ annihilates (Relations.change p A) (p ∘ w) ∧
      ∃ l, 0 < l.length ∧ l.length ≤ (A j ⬝ᵥ w).totalDegree ∧
        p (repeatD (background n q) l (A j ⬝ᵥ w)) ≠ 0 ∧
        ∀ v, v.length < l.length → p (repeatD (background n q) v (A j ⬝ᵥ w)) = 0 := by
  obtain ⟨α,hα,u,w,j,hc,hi,hu,hw,hn,hv,hj⟩ :=
    residual (IsFractionRing.injective _ _) A hg hr
  have he : p (A j ⬝ᵥ w) = 0 := by
    simpa only [dotProduct,map_sum,map_mul,Relations.change,Function.comp_apply] using hv j
  exact ⟨α,hα,u,w,j,hc,hi,hu,hw,hn,hv,least_order hp _ hj he⟩

omit [CharZero K] in
lemma prefix_zero {γ : Type} {D : γ → Derivation ℚ (Pol n q) (Pol n q)} (d : ℕ) {f : Pol n q} (b : Pol n q)
    (hf : ∀ l, l.length ≤ d → p (repeatD D l f) = 0) :
    ∀ l, l.length ≤ d → p (repeatD D l (b*f)) = 0 := by
  intro l
  induction l generalizing f b d with
  | nil =>
    intro _
    change p (b*f) = 0
    rw [map_mul,show p f = 0 from hf [] (Nat.zero_le _),mul_zero]
  | cons i l ih =>
    intro hl
    have hh : l.length ≤ d-1 := by rw [List.length_cons] at hl; omega
    rw [repeatD,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm f,repeat_add,map_add]
    have hr : ∀ v, v.length ≤ d-1 → p (repeatD D v (D i f)) = 0 :=
      fun v hv => hf (i :: v) (by simp only [List.length_cons] at hl ⊢; omega)
    rw [ih (d := d-1) (f := D i f) b hr hh,
      ih (d := d-1) (f := f) (D i b) (fun v hv => hf v (by omega)) hh,zero_add]

omit [CharZero K] in
lemma unit_detection {γ : Type} {D : γ → Derivation ℚ (Pol n q) (Pol n q)} (d : ℕ) {b f : Pol n q} (hb : p b ≠ 0)
    (hf : ∀ l, l.length ≤ d → p (repeatD D l (b*f)) = 0) :
    ∀ l, l.length ≤ d → p (repeatD D l f) = 0 := by
  induction d generalizing f with
  | zero =>
    intro l hl
    have h := hf [] (Nat.zero_le _)
    change p (b*f) = 0 at h
    rw [map_mul] at h
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)]
    exact (mul_eq_zero.mp h).resolve_left hb
  | succ d ih =>
    have hu := ih (f := f) (fun l hl => hf l (by omega))
    rintro (_|⟨i,l⟩) hl
    · exact hu [] (Nat.zero_le _)
    apply ih (f := D i f) _ l (by simpa using hl)
    intro w hw
    have hh := hf (i :: w) (by simpa using hw)
    rw [repeatD,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm f,repeat_add,map_add,
      prefix_zero d _ hu w hw,add_zero] at hh
    exact hh

theorem denominator {R F : Type} [CommRing R] [Field F] {r : R →+* F}
    (A : κ → ι → R) (hg : rowRank r A = Fintype.card ι) :
    ∃ b : R, b ≠ 0 ∧ ∀ x : ι → R, b • x ∈ Submodule.span R (Set.range A) := by
  let W := Submodule.span R (Set.range A)
  have he : Submodule.span F (Set.range (Relations.change r A)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hg.trans (Module.finrank_pi F).symm)
  have hh : ⊤ ≤ sat W (RingHom.ker_isPrime r) := by
    refine Specialization.local_span (σ := r) (φ := RingHom.id F) (f := 1)
      (by exact one_ne_zero) ?_
    have hl : Submodule.span F (Set.range (Relations.change r A)) ≤
        Specialization.image r W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨A i,Submodule.subset_span (Set.mem_range_self _),rfl⟩
    rw [he] at hl
    exact fun _ => hl Submodule.mem_top
  obtain ⟨b,hb,h⟩ := clear_finite (RingHom.ker_isPrime r) Module.Finite.fg_top hh
  exact ⟨b,fun h => hb (by rw [h]; exact Ideal.zero_mem _),fun x => h x Submodule.mem_top⟩

omit [CharZero K] in
theorem finite_detection {γ : Type} {D : γ → Derivation ℚ (Pol n q) (Pol n q)}
    (hd : ∀ b : Pol n q, b ≠ 0 → ∃ v, p (repeatD D v b) ≠ 0)
    (A : κ → ι → Pol n q)
    (hg : rowRank (Frame.genericPoint n q) A = Fintype.card ι) :
    ∃ d : ℕ, ∀ w : ι → Pol n q, p ∘ w ≠ 0 → ∃ j l, l.length ≤ d ∧
      p (repeatD D l (A j ⬝ᵥ w)) ≠ 0 := by
  classical
  obtain ⟨b,hb,h⟩ := denominator A hg
  obtain ⟨v,he⟩ := hd b hb
  refine ⟨v.length,fun w hw => ?_⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  change p (w i) ≠ 0 at hi
  by_contra! hh
  have hc : ∀ x ∈ Submodule.span (Pol n q) (Set.range A),
      ∀ l, l.length ≤ v.length → p (repeatD D l (x ⬝ᵥ w)) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy; exact hh j
    | zero =>
      rw [zero_dotProduct]
      intro l _
      clear * - l p
      induction l with
      | nil => exact map_zero p
      | cons i l ih => rw [repeatD,map_zero]; exact ih
    | add x y _ _ hx hy =>
      intro l hl
      rw [add_dotProduct,repeat_add,map_add,hx l hl,hy l hl,zero_add]
    | smul a x _ hx =>
      rw [smul_dotProduct,smul_eq_mul]
      exact prefix_zero _ _ hx
  have hu := hc _ (h (Pi.single i 1))
  rw [smul_dotProduct,single_dotProduct,one_mul,smul_eq_mul,mul_comm b] at hu
  exact he (unit_detection _ hi hu v le_rfl)

omit [CharZero K] in
theorem uniform_detection (hp : RingHom.ker p = Dilation.zeroPrime n q)
    (A : κ → ι → Pol n q)
    (hg : rowRank (Frame.genericPoint n q) A = Fintype.card ι) :
    ∃ d : ℕ, ∀ w : ι → Pol n q, p ∘ w ≠ 0 → ∃ j l, l.length ≤ d ∧
      p (repeatD (background n q) l (A j ⬝ᵥ w)) ≠ 0 := by
  refine finite_detection (D := background n q) ?_ A hg
  intro b hb
  obtain ⟨v,_,he⟩ := detect b hb
  rw [← hp,RingHom.mem_ker] at he
  exact ⟨v,he⟩

end Gromov.CurvedNonlinear.Characteristic.Variation
end
