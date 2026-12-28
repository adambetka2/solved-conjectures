module

public import Gromov.CurvedNonlinear.Tools.IntegralWords

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Filter

variable {α : Type} {n q : ℕ} {A : α → Type} [∀ i, CommRing (A i)]
    (B : ∀ i, Subring (A i)) (P : ∀ i, Ideal (B i)) (l : Ultrafilter α)

def limitRing : Subring (∀ i, A i) where
  carrier := {x | ∀ᶠ i in (l : Filter α), x i ∈ B i}
  zero_mem' := Eventually.of_forall fun i => (B i).zero_mem
  one_mem' := Eventually.of_forall fun i => (B i).one_mem
  add_mem' := fun {_x _y} hx hy =>
    (Eventually.and hx hy).mono fun i h => (B i).add_mem h.1 h.2
  neg_mem' := fun {_x} hx => Eventually.mono hx fun i h => (B i).neg_mem h
  mul_mem' := fun {_x _y} hx hy =>
    (Eventually.and hx hy).mono fun i h => (B i).mul_mem h.1 h.2

def limitIdeal : Ideal (limitRing B l) where
  carrier := {x | ∀ᶠ i in (l : Filter α), ∃ z : B i, z.val = x.val i ∧ z ∈ P i}
  zero_mem' := Eventually.of_forall fun i => ⟨0,rfl,(P i).zero_mem⟩
  add_mem' := by
    intro x y hx hy
    refine (Eventually.and hx hy).mono ?_
    rintro i ⟨⟨a,ha,ha'⟩,b,hb,hb'⟩
    exact ⟨a+b,congrArg₂ (· + ·) ha hb,(P i).add_mem ha' hb'⟩
  smul_mem' := by
    intro x y hy
    have hx : ∀ᶠ i in (l : Filter α), x.val i ∈ B i := x.property
    refine (hx.and hy).mono ?_
    rintro i ⟨hi,b,hb,hb'⟩
    let a : B i := ⟨_,hi⟩
    exact ⟨a*b,congrArg ((a : A i) * ·) hb,(P i).mul_mem_left _ hb'⟩

lemma prime_limit (hp : ∀ i, (P i).IsPrime) : (limitIdeal B P l).IsPrime := by
  constructor
  · intro ht
    have hh : ∀ᶠ i in (l : Filter α), ∃ z : B i, z.val = 1 ∧ z ∈ P i :=
      show (1 : limitRing B l) ∈ limitIdeal B P l by rw [ht]; exact Submodule.mem_top
    obtain ⟨i,z,hz,hz'⟩ := hh.exists
    exact (hp i).one_notMem ((show z = 1 from Subtype.ext hz) ▸ hz')
  intro x y h
  have hx : ∀ᶠ i in (l : Filter α), x.val i ∈ B i := x.property
  have hy : ∀ᶠ i in (l : Filter α), y.val i ∈ B i := y.property
  apply Ultrafilter.eventually_or.mp
  refine ((hx.and hy).and h).mono ?_
  rintro i ⟨⟨hi,hj⟩,z,hz,hz'⟩
  let a : B i := ⟨_,hi⟩
  let b : B i := ⟨_,hj⟩
  rcases (hp i).mem_or_mem (show a*b ∈ P i from (show z = a*b from Subtype.ext hz) ▸ hz') with ha|hb
  · exact Or.inl ⟨a,rfl,ha⟩
  exact Or.inr ⟨b,rfl,hb⟩

variable (ρ : ∀ i, Pol n q →+* B i)

def toFamily : Pol n q →+* (∀ i, A i) := RingHom.pi fun i => (B i).subtype.comp (ρ i)

def toLimit : Pol n q →+* limitRing B l :=
  (toFamily B ρ).codRestrict (limitRing B l) (fun f =>
    Eventually.of_forall fun i => (ρ i f).property)

lemma comap_limit : (limitIdeal B P l).comap (toLimit B l ρ) =
    Surface.lim (fun i => (P i).comap (ρ i)) l := by
  ext f
  constructor
  · intro h
    apply Eventually.mono h
    rintro i ⟨z,hz,hz'⟩
    change ρ i f ∈ P i
    exact (show z = ρ i f from Subtype.ext hz) ▸ hz'
  intro h
  exact Eventually.mono h fun i hi => ⟨ρ i f,rfl,hi⟩

lemma test_limit (h : Ambient.Tests ((limitIdeal B P l).comap (toLimit B l ρ))) :
    ∃ z : Piece n q, ∀ᶠ i in (l : Filter α), z.holds ((P i).comap (ρ i)) := by
  rw [comap_limit] at h
  obtain ⟨f,t,hf,he⟩ := h
  exact ⟨⟨f,t,fun i => (hf i).1⟩,Ambient.transfer _ _ _
    ⟨fun i => ⟨(hf i).2.1,(hf i).2.2.1⟩,he⟩⟩

variable [∀ i, Algebra ℚ (A i)] (D : ∀ i, Fin n → Derivation ℚ (A i) (A i))

def familyD (j : Fin n) : Derivation ℚ (∀ i, A i) (∀ i, A i) where
  toFun := fun x i => D i j (x i)
  map_add' := fun _ _ => funext fun i => map_add (D i j) _ _
  map_smul' := fun _ _ => funext fun i => (D i j).map_smul _ _
  map_one_eq_zero' := funext fun i => (D i j).map_one_eq_zero
  leibniz' := fun _ _ => funext fun i => (D i j).leibniz _ _

lemma familyD_apply (j : Fin n) (x : ∀ i, A i) (i : α) : familyD D j x i = D i j (x i) := rfl

omit [∀ i, Algebra ℚ (A i)] in
lemma family_to (f : Pol n q) (i : α) : toFamily B ρ f i = (B i).subtype (ρ i f) := rfl

lemma family_commutes (h : ∀ i, Commutes (D i)) : Commutes (familyD D) :=
  fun j k x => funext fun i => h i j k (x i)

lemma family_words (x : ∀ i, A i) (w : List (Fin n)) (i : α) :
    repeatD (familyD D) w x i = repeatD (D i) w (x i) := by
  induction w generalizing x with
  | nil => rfl
  | cons j w ih => rw [repeatD,ih,familyD_apply,repeatD]

lemma family_integral (k : α → ℕ) (hk : ∀ b, ∀ᶠ i in (l : Filter α), b ≤ k i)
    {x : ∀ i, A i} (h : ∀ i, x i ∈ wordRing (D i) (B i) (k i)) :
    x ∈ integralWords (familyD D) (limitRing B l) := by
  rw [all_words]
  intro w
  exact (hk w.length).mono fun i hi => by
    rw [family_words]; exact (finite_words _ _ _ _).mp (h i) w hi

omit [∀ i, Algebra ℚ (A i)] in
lemma family_zero {F : MvPolynomial (Fin n) (∀ i, A i)}
    (h : ∀ i, MvPolynomial.map (Pi.evalRingHom A i) F = 0) : F = 0 := by
  ext d i
  have he := congrArg (fun G : MvPolynomial (Fin n) (A i) => G.coeff d) (h i)
  rw [MvPolynomial.coeff_map] at he
  exact he

open scoped Classical
abbrev RangeIndex (n q : ℕ) := ℕ × Finset (Piece n q)

theorem compact_bound (H : ℕ → Ideal (Pol n q) → Prop)
    (h : ∀ (T : RangeIndex n q → Ideal (Pol n q)),
      (∀ i, H i.1 (T i)) →
      Ambient.Tests (Surface.lim T (Ultrafilter.of (atTop : Filter (RangeIndex n q))))) :
    ∃ (b : ℕ) (G : Finset (Piece n q)), ∀ P, H b P → ∃ z ∈ G, z.holds P := by
  classical
  by_contra! hh
  choose T hT hn using fun i : RangeIndex n q => hh i.1 i.2
  obtain ⟨f,t,hf,he⟩ := h T hT
  let z : Piece n q := ⟨f,t,fun i => (hf i).1⟩
  let l := Ultrafilter.of (atTop : Filter (RangeIndex n q))
  have hz : z.holds (Surface.lim T l) := ⟨fun i => ⟨(hf i).2.1,(hf i).2.2.1⟩,he⟩
  have ha : ∀ᶠ i in (l : Filter (RangeIndex n q)), ((0,{z}) : RangeIndex n q) ≤ i :=
    (eventually_ge_atTop ((0,{z}) : RangeIndex n q)).filter_mono (Ultrafilter.of_le _)
  obtain ⟨i,hi,hu⟩ := (ha.and (Ambient.transfer T l z hz)).exists
  exact hn i z (hi.2 (Finset.mem_singleton_self _)) hu

lemma range_bound (b : ℕ) : ∀ᶠ i in
    (Ultrafilter.of (atTop : Filter (RangeIndex n q)) : Filter (RangeIndex n q)), b ≤ i.1 :=
  ((eventually_ge_atTop ((b,∅) : RangeIndex n q)).filter_mono (Ultrafilter.of_le _)).mono
    fun _ hi => hi.1

end Gromov.CurvedNonlinear.Characteristic.Simple
end
