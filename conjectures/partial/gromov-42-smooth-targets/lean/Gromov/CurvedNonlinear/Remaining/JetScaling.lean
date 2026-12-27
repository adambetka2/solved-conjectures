module

public import Gromov.CurvedNonlinear.Remaining.SaturatedReduction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Specialization

open IsLocalRing Module

variable {ι K : Type} [Field K] (V : ValuationSubring K)

def zoom (d : ι → ℕ) (t : K) : Module.End K (ι → K) where
  toFun x i := t ^ d i * x i
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [mul_left_comm]

lemma zoom_injective (d : ι → ℕ) {t : K} (ht : t ≠ 0) :
    Function.Injective (zoom d t) := by
  intro x y h
  exact funext fun i => mul_left_cancel₀ (pow_ne_zero (d i) ht) (congrFun h i)

def vanish (K : Type) [Field K] (P : ι → Prop) : Submodule K (ι → K) where
  carrier := {x | ∀ i, P i → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
  smul_mem' := by intro a x hx i hi; simp [hx i hi]

def liftOrder (A : Submodule K (ι → K)) (P : ι → Prop) (d : ι → ℕ) : Prop :=
  ∀ (m : ℕ) (x : ι → K), x ∈ A → (∀ i, P i → d i < m → x i = 0) →
    ∃ y ∈ A, (∀ i, P i → y i = x i) ∧ (∀ i, ¬ P i → d i ≤ m → y i = 0)

lemma clear [Fintype ι] (x : ι → K) :
    ∃ s : V, s ≠ 0 ∧ ∀ i, (s : K) * x i ∈ V := by
  let v : Option ι → K := fun i => i.elim 1 x
  obtain ⟨z,t,i,hi,e⟩ := Curved.Conormal.normalize V v ⟨none,one_ne_zero⟩
  have he : (z none : K) = t := (e none).trans (mul_one t)
  refine ⟨z none,?_,fun j => ?_⟩
  · intro h
    have H := e i
    rw [hi,← he,h] at H
    simp at H
  · rw [he,show t * x j = (z (some j) : K) from (e (some j)).symm]
    exact (z _).property

lemma scaled_pivot [Fintype ι] (A : Submodule K (ι → K)) (d : ι → ℕ)
    (m : ℕ) (x : ι → K) (hx : x ∈ A) (hl : ∀ i, d i < m → x i = 0)
    (hn : ∃ i, d i = m ∧ x i ≠ 0) :
    ∃ (i : ι) (s : V), d i = m ∧ x i ≠ 0 ∧ s ≠ 0 ∧
      ∃ v : ι → ResidueField V, ∀ t a : V, t ≠ 0 → t = s * a → ∃ w : ι → V,
        (fun j => (w j : K)) ∈ A.map (zoom d (t : K)) ∧ w i = 1 ∧
          (residue V a = 0 → ∀ j, residue V (w j) = v j) := by
  classical
  let v : ι → K := fun i => if d i = m then x i else 0
  obtain ⟨k,hk,hxk⟩ := hn
  obtain ⟨z,c,i,hi,e⟩ := Curved.Conormal.normalize V v ⟨k,by simpa [v,hk]⟩
  have hci : c * v i = 1 := by simp [← e,hi]
  have hdi : d i = m := by by_contra h; simp [v,h] at hci
  have hxi : x i ≠ 0 := by intro h; simp [v,h] at hci
  obtain ⟨s,hs,hb⟩ := clear V (fun j => c * x j)
  refine ⟨i,s,hdi,hxi,hs,fun j => residue V (z j),?_⟩
  intro t a ht ha
  have ht' : (t : K) ≠ 0 := fun h => ht (Subtype.ext h)
  let y := zoom d (t : K) ((c / (t : K)^m) • x)
  have hy (j) (hj : m ≤ d j) : y j = (t : K) ^ (d j - m) * (c * x j) := by
    change (t : K) ^ d j * (c / (t : K)^m * x j) = _
    rw [← Nat.sub_add_cancel hj,pow_add]
    field_simp
    simp
    ring
  have hmem (j) : y j ∈ V := by
    rcases lt_trichotomy (d j) m with h|h|h
    · change (t : K) ^ d j * (c / (t : K)^m * x j) ∈ V
      simp [hl j h]
    · rw [hy j h.ge,h,Nat.sub_self,pow_zero,one_mul,
        show c * x j = (z j : K) by simpa [v,h] using (e j).symm]
      exact (z j).property
    · rw [hy j h.le,show d j - m = (d j - m - 1) + 1 by omega,pow_succ,
        mul_assoc]
      apply V.toSubring.mul_mem (V.pow_mem t.property _)
      rw [ha,show ((s * a : V) : K) = (s : K) * (a : K) from rfl,mul_comm (s : K),mul_assoc]
      exact V.toSubring.mul_mem a.property (hb j)
  let w : ι → V := fun j => ⟨y j,hmem j⟩
  refine ⟨w,⟨_,A.smul_mem _ hx,rfl⟩,Subtype.ext ?_,?_⟩
  · change y i = 1
    simpa [hy i hdi.ge,hdi,v] using hci
  intro haz j
  rcases lt_trichotomy (d j) m with h|h|h
  · apply congrArg (residue V)
    apply Subtype.ext
    change (t : K) ^ d j * (c / (t : K)^m * x j) = _
    simp [e,v,h.ne,hl j h]
  · apply congrArg (residue V)
    apply Subtype.ext
    change y j = _
    simp [hy j h.ge,h,e,v]
  · have hz : z j = 0 := Subtype.ext (by simp [e,v,h.ne'])
    let u : V := ⟨_,hb j⟩
    have ew : w j = t ^ (d j - m - 1) * (a * u) := by
      apply Subtype.ext
      change y j = (t : K) ^ (d j - m - 1) * ((a : K) * ((s : K) * (c * x j)))
      rw [hy j h.le,show d j - m = (d j - m - 1) + 1 by omega,pow_succ,ha]
      simp
      ring
    simp [hz,ew,haz]


lemma zoom_slice (A : Submodule K (ι → K)) (d : ι → ℕ) {t : K} (ht : t ≠ 0) (i : ι) :
    (slice A i).map (zoom d t) = slice (A.map (zoom d t)) i := by
  ext u
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,show t^d i * x i = 0 by rw [show x i = 0 from h,mul_zero]⟩
  · rintro ⟨⟨x,hx,rfl⟩,h⟩
    exact ⟨x,⟨hx,(mul_eq_zero.mp (show t^d i * x i = 0 from h)).resolve_left
      (pow_ne_zero _ ht)⟩,rfl⟩

theorem scaled_intersection [Fintype ι] (A : Submodule K (ι → K)) (P : ι → Prop)
    (d : ι → ℕ) (h : liftOrder A P d) :
    ∃ s : V, s ≠ 0 ∧ ∀ t : V, t ≠ 0 → s ∣ t →
      reduction V (A.map (zoom d (t : K))) ⊓ vanish (ResidueField V) P ≤
        reduction V ((A ⊓ vanish K P : Submodule K _).map (zoom d (t : K))) := by
  classical
  by_cases he : A ≤ vanish K P
  · exact ⟨1,one_ne_zero,fun t _ _ => by rw [inf_eq_left.mpr he]; exact inf_le_left⟩
  let I := Finset.univ.filter fun i => P i ∧ ∃ x ∈ A, x i ≠ 0
  have hn : I.Nonempty := by
    by_contra hn
    apply he
    intro x hx i hi
    by_contra hxi
    exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,x,hx,hxi⟩⟩
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image I d hn
  obtain ⟨_,hpk,x,hx,hxk⟩ := Finset.mem_filter.mp hk
  have low (j) (hj : P j) (hlt : d j < d k) : x j = 0 := by
    by_contra hne
    exact hlt.not_ge (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,x,hx,hne⟩))
  obtain ⟨y,hy,ey,hhigh⟩ := h (d k) x hx low
  have yl (j) (hj : d j < d k) : y j = 0 := by
    by_cases hp : P j
    · exact (ey j hp).trans (low j hp hj)
    · exact hhigh j hp hj.le
  obtain ⟨i,b,edi,ni,hb,_,piv⟩ := scaled_pivot V A d (d k) y hy yl
    ⟨k,rfl,by rw [ey k hpk]; exact hxk⟩
  have pi : P i := by by_contra hp; exact ni (hhigh i hp edi.le)
  have lh : liftOrder (slice A i) P d := by
    rintro m z ⟨hz,hi⟩ hl
    obtain ⟨w,hw,ew,hw'⟩ := h m z hz hl
    exact ⟨w,⟨hw,(ew i pi).trans hi⟩,ew,hw'⟩
  obtain ⟨s,hs,ih⟩ := scaled_intersection (slice A i) P d lh
  refine ⟨b*s,mul_ne_zero hb hs,fun t ht hd => ?_⟩
  obtain ⟨a,ha⟩ := dvd_trans (dvd_mul_right b s) hd
  obtain ⟨w,hw,hi,_⟩ := piv t a ht ha
  have ht' : (t : K) ≠ 0 := fun h => ht (Subtype.ext h)
  have hh := ih t ht (dvd_trans (dvd_mul_left _ _) hd)
  rw [zoom_slice A d ht',slice_reduction V _ i w hw hi] at hh
  intro u hu
  exact reduction_mono V (Submodule.map_mono (inf_le_inf_right _ inf_le_left))
    (hh ⟨⟨hu.1,hu.2 i pi⟩,hu.2⟩)
termination_by finrank K A
decreasing_by
  have r := slice_rank A i ((y i)⁻¹ • y) (A.smul_mem _ hy) (by simp [ni])
  omega


lemma zoom_vanish (A : Submodule K (ι → K)) (P : ι → Prop) (d : ι → ℕ)
    {t : K} (ht : t ≠ 0) :
    (A ⊓ vanish K P : Submodule K _).map (zoom d t) =
      A.map (zoom d t) ⊓ vanish K P := by
  ext u
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,fun i hi => by change t^d i * x i = 0; rw [h i hi,mul_zero]⟩
  · rintro ⟨⟨x,hx,rfl⟩,h⟩
    exact ⟨x,⟨hx,fun i hi => (mul_eq_zero.mp (show t^d i * x i = 0 from h i hi)).resolve_left
      (pow_ne_zero _ ht)⟩,rfl⟩

lemma reduce_vanish (A : Submodule K (ι → K)) (P : ι → Prop) :
    reduction V (A ⊓ vanish K P) ≤ reduction V A ⊓ vanish (ResidueField V) P := by
  rintro u ⟨x,⟨hx,h⟩,e⟩
  exact ⟨⟨x,hx,e⟩,fun i hi => by rw [← e,show x i = 0 from Subtype.ext (h i hi),map_zero]⟩

lemma zoom_rank [Fintype ι] (A : Submodule K (ι → K)) (d : ι → ℕ)
    {t : K} (ht : t ≠ 0) :
    finrank K (A.map (zoom d t)) = finrank K A := by
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (zoom d t) (zoom_injective d ht) A).symm

lemma common_scale {α : Type} [Fintype α] (Q : α → V → Prop)
    (hq : ∀ a, ∃ s : V, s ≠ 0 ∧ ∀ t : V, t ≠ 0 → s ∣ t → Q a t) :
    ∃ s : V, s ≠ 0 ∧ ∀ t : V, t ≠ 0 → s ∣ t → ∀ a, Q a t := by
  classical
  choose s hs h using hq
  exact ⟨∏ a, s a,Finset.prod_ne_zero_iff.mpr (fun a _ => hs a),
    fun t ht hd a => h a t ht ((Finset.dvd_prod_of_mem s (Finset.mem_univ _)).trans hd)⟩

def flag (K : Type) [Field K] (d : ι → ℕ) (j : ℕ) := vanish K (fun i => d i ≤ j)

theorem jet_flag [Fintype ι] (A : Submodule K (ι → K)) (d : ι → ℕ) :
    ∃ s : V, s ≠ 0 ∧ ∀ t : V, t ≠ 0 → s ∣ t → ∀ j : ℕ,
      reduction V (A.map (zoom d (t : K))) ⊓ flag (ResidueField V) d j =
        reduction V ((A ⊓ flag K d j : Submodule K _).map (zoom d (t : K))) := by
  classical
  let I := {P : ι → Prop // ∃ j : ℕ, P = fun i => d i ≤ j}
  let : Fintype I := Fintype.ofFinite I
  have H (p : I) := scaled_intersection V A p.val d (by
    obtain ⟨P,j,rfl⟩ := p
    intro m x hx hl
    by_cases hj : m ≤ j
    · exact ⟨x,hx,fun _ _ => rfl,fun _ h e => False.elim (h (e.trans hj))⟩
    · exact ⟨0,A.zero_mem,fun i hi => (hl i hi (lt_of_le_of_lt hi (lt_of_not_ge hj))).symm,
        fun _ _ _ => rfl⟩)
  obtain ⟨s,hs,h⟩ := common_scale V _ H
  refine ⟨s,hs,fun t ht hd j => le_antisymm (h t ht hd ⟨_,j,rfl⟩) ?_⟩
  unfold flag
  rw [zoom_vanish A _ d (show (t : K) ≠ 0 from fun e => ht (Subtype.ext e))]
  exact reduce_vanish V _ _


def visibleRank [Fintype ι] (A : Submodule K (ι → K)) (d : ι → ℕ) (j : ℕ) :=
  finrank K A - finrank K (A ⊓ flag K d j : Submodule K _)

theorem jet_ranks [Fintype ι] (A : Submodule K (ι → K)) (d : ι → ℕ) :
    ∃ s : V, s ≠ 0 ∧ ∀ t : V, t ≠ 0 → s ∣ t →
      (A ≠ ⊤ → reduction V (A.map (zoom d (t : K))) ≠ ⊤) ∧
      ∀ j, visibleRank (reduction V (A.map (zoom d (t : K)))) d j = visibleRank A d j := by
  obtain ⟨s,hs,h⟩ := jet_flag V A d
  refine ⟨s,hs,fun t ht hd => ?_⟩
  have ht' : (t : K) ≠ 0 := fun e => ht (Subtype.ext e)
  constructor
  · intro hn
    apply reduction_proper V
    intro he
    have H := zoom_rank A d ht'
    rw [he] at H
    exact hn (Submodule.eq_of_le_of_finrank_le le_top H.le)
  · intro j
    unfold visibleRank
    rw [h t ht hd j,reduction_rank,reduction_rank,zoom_rank _ d ht',zoom_rank _ d ht']

def pairWeight (d : ι → ℕ) (p : Bool × ι) := d p.2 + if p.1 then 2 else 0

def firstOrder (A : Submodule K (Bool × ι → K)) (d : ι → ℕ) :=
  ∀ (m : ℕ) (x : Bool × ι → K), x ∈ A → (∀ i, d i < m → x (false,i) = 0) →
    ∃ y ∈ A, (∀ i, y (false,i) = x (false,i)) ∧ (∀ i, d i + 2 ≤ m → y (true,i) = 0)

lemma shift_kernel :
    LinearMap.ker (shift K ι) = vanish K (fun p : Bool × ι => p.1 = false) := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · rintro e ⟨b,i⟩ (rfl : b = false)
    exact congrFun e (true,i)
  · intro h
    ext ⟨b,i⟩
    cases b
    · rfl
    · exact h (false,i) rfl

lemma zoom_shift (d : ι → ℕ) (t : K) (x : Bool × ι → K) :
    zoom (pairWeight d) t (shift K ι x) = t^2 • shift K ι (zoom (pairWeight d) t x) := by
  ext ⟨b,i⟩
  cases b <;> simp [zoom,pairWeight,shift,pow_add]
  ring

lemma zoom_exact (d : ι → ℕ) {A : Submodule K (Bool × ι → K)}
    (h : A.map (shift K ι) = A ⊓ LinearMap.ker (shift K ι)) {t : K} (ht : t ≠ 0) :
    (A.map (zoom (pairWeight d) t)).map (shift K ι) =
      A.map (zoom (pairWeight d) t) ⊓ LinearMap.ker (shift K ι) := by
  rw [shift_kernel,← zoom_vanish A _ _ ht,← shift_kernel,h.symm]
  ext u
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨_,(A.map (shift K ι)).smul_mem (t^2)⁻¹ ⟨x,hx,rfl⟩,?_⟩
    rw [map_smul,zoom_shift,inv_smul_smul₀ (pow_ne_zero _ ht)]
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [zoom_shift]
    exact Submodule.smul_mem _ _ ⟨_,⟨x,hx,rfl⟩,rfl⟩


theorem scaled_shift [Fintype ι] {A : Submodule K (Bool × ι → K)} (d : ι → ℕ)
    (h : A.map (shift K ι) = A ⊓ LinearMap.ker (shift K ι)) (hl : firstOrder A d) :
    ∃ s : V, s ≠ 0 ∧ ∀ t : V, t ≠ 0 → s ∣ t →
      let B := reduction V (A.map (zoom (pairWeight d) (t : K)))
      B.map (shift (ResidueField V) ι) = B ⊓ LinearMap.ker (shift (ResidueField V) ι) := by
  let P := fun p : Bool × ι => p.1 = false
  have H : liftOrder A P (pairWeight d) := by
    intro m x hx hp
    obtain ⟨y,hy,ey,ly⟩ := hl m x hx (fun i => hp (false,i) rfl)
    refine ⟨y,hy,?_,?_⟩
    · rintro ⟨b,i⟩ (rfl : b = false)
      exact ey i
    · rintro ⟨b,i⟩ hi
      cases b
      · exact absurd rfl hi
      · exact ly i
  obtain ⟨s,hs,hh⟩ := scaled_intersection V A P _ H
  refine ⟨s,hs,fun t ht hd => ?_⟩
  have ht' : (t : K) ≠ 0 := fun e => ht (Subtype.ext e)
  apply (shift_exact V (zoom_exact d h ht')).mpr
  rw [← shift_vertical,← reduction_exact,shift_kernel]
  refine le_antisymm (le_inf (reduction_mono V inf_le_left) (reduction_mono V inf_le_right)) ?_
  have hi := hh t ht hd
  rw [zoom_vanish A P _ ht'] at hi
  apply le_trans _ hi
  unfold P
  rw [← shift_kernel,shift_vertical,shift_kernel]


end Gromov.CurvedNonlinear.Specialization
