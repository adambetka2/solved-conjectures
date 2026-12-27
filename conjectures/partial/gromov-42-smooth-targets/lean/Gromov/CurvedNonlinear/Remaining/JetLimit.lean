module

public import Gromov.CurvedNonlinear.Remaining.JetScaling

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Specialization

open IsLocalRing Module

variable {ι κ K : Type} [Field K] (V : ValuationSubring K)

def LimitSpace (A : Submodule K (ι → K)) (d : ι → ℕ)
    (B : Submodule (ResidueField V) (ι → ResidueField V)) : Prop :=
  ∃ s : V, s ≠ 0 ∧ ∀ t : V, t ≠ 0 → s ∣ t → reduction V (A.map (zoom d (t : K))) = B

lemma same_slice {A B : Submodule K (ι → K)} (i : ι) (v : ι → K)
    (h : slice A i = slice B i) (ha : v ∈ A) (hb : v ∈ B) (hi : v i = 1) : A ≤ B := by
  intro x hx
  have he : x - x i • v ∈ slice A i :=
    ⟨A.sub_mem hx (A.smul_mem _ ha),show x i - x i * v i = 0 by rw [hi,mul_one,sub_self]⟩
  rw [h] at he
  simpa using B.add_mem he.1 (B.smul_mem (x i) hb)

theorem stabilizes [Fintype ι] (A : Submodule K (ι → K)) (d : ι → ℕ)
    (hn : ∃ a : V, a ≠ 0 ∧ residue V a = 0) : ∃ B, LimitSpace V A d B := by
  classical
  by_cases hz : A = ⊥
  · subst A
    exact ⟨reduction V ⊥,1,one_ne_zero,fun t _ _ => by rw [Submodule.map_bot]⟩
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hx'
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => x i ≠ 0) d
    ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
  have low (j) (hj : d j < d k) : x j = 0 := by
    by_contra he
    exact hj.not_ge (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
  obtain ⟨i,s,_,hi,hs,v,piv⟩ := scaled_pivot V A d (d k) x hx low
    ⟨k,rfl,(Finset.mem_filter.mp hk).2⟩
  obtain ⟨B,r,hr,ih⟩ := stabilizes (slice A i) d hn
  obtain ⟨a,ha,ha'⟩ := hn
  let b := s * (a * r)
  have hb : b ≠ 0 := mul_ne_zero hs (mul_ne_zero ha hr)
  let C := fun t : V => reduction V (A.map (zoom d (t : K)))
  have hp (t : V) (ht : t ≠ 0) (hd : b ∣ t) :
      slice (C t) i = B ∧ v ∈ C t ∧ v i = 1 := by
    obtain ⟨u,hu⟩ := hd
    have e : t = s * (a * (r*u)) := by rw [hu]; simp [b,mul_assoc]
    obtain ⟨w,hw,hiw,hew⟩ := piv t _ ht e
    have ew := hew (by simp [ha'])
    have ht' : (t : K) ≠ 0 := fun h => ht (Subtype.ext h)
    refine ⟨?_,⟨w,hw,ew⟩,by rw [← ew,hiw,map_one]⟩
    unfold C
    rw [← slice_reduction V _ i w hw hiw,← zoom_slice A d ht']
    apply ih t ht
    rw [e]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  obtain ⟨eb,hvb,hvi⟩ := hp b hb dvd_rfl
  refine ⟨C b,b,hb,fun t ht hd => ?_⟩
  obtain ⟨et,hvt,_⟩ := hp t ht hd
  exact le_antisymm (same_slice i v (et.trans eb.symm) hvt hvb hvi)
    (same_slice i v (eb.trans et.symm) hvb hvt hvi)
termination_by finrank K A
decreasing_by
  have r := slice_rank A i ((x i)⁻¹ • x) (A.smul_mem _ hx) (by simp [hi])
  omega


def restrict (K : Type) [Field K] (f : κ → ι) : (ι → K) →ₗ[K] (κ → K) where
  toFun x := x ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrict_zoom (A : Submodule K (ι → K)) (d : ι → ℕ) (t : K) (f : κ → ι) :
    (A.map (zoom d t)).map (restrict K f) =
      (A.map (restrict K f)).map (zoom (d ∘ f) t) := by
  ext u
  constructor <;> rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩ <;> exact ⟨_,⟨x,hx,rfl⟩,rfl⟩

lemma restrict_reduction (A : Submodule K (ι → K)) (f : κ → ι) :
    (reduction V A).map (restrict (ResidueField V) f) ≤ reduction V (A.map (restrict K f)) := by
  rintro _ ⟨_,⟨x,hx,e⟩,rfl⟩
  exact ⟨x ∘ f,⟨_,hx,rfl⟩,fun i => e _⟩

lemma restrict_rank [Fintype ι] (A : Submodule K (ι → K)) (d : ι → ℕ) (j : ℕ)
    (f : κ → ι) (hf : ∀ i, d i ≤ j ↔ i ∈ Set.range f) :
    finrank K (A.map (restrict K f)) = visibleRank A d j := by
  have e : LinearMap.ker (restrict K f) = flag K d j := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro hx i hi
      obtain ⟨k,rfl⟩ := (hf i).mp hi
      exact congrFun hx k
    · intro hx
      exact funext fun k => hx _ ((hf _).mpr ⟨k,rfl⟩)
  have q := ((restrict K f).domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← A.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,e] at q
  unfold visibleRank
  omega

variable {V} {A : Submodule K (ι → K)} {d : ι → ℕ}
    {B : Submodule (ResidueField V) (ι → ResidueField V)}

theorem LimitSpace.ranks [Fintype ι] (h : LimitSpace V A d B) (j : ℕ) :
    visibleRank B d j = visibleRank A d j := by
  obtain ⟨s,hs,hh⟩ := h
  obtain ⟨t,ht,he⟩ := jet_ranks V A d
  rw [← hh (s*t) (mul_ne_zero hs ht) (dvd_mul_right _ _)]
  exact (he _ (mul_ne_zero hs ht) (dvd_mul_left _ _)).2 j

theorem LimitSpace.unique {C} (h : LimitSpace V A d B) (g : LimitSpace V A d C) : B = C := by
  obtain ⟨s,hs,hh⟩ := h
  obtain ⟨t,ht,he⟩ := g
  exact (hh (s*t) (mul_ne_zero hs ht) (dvd_mul_right _ _)).symm.trans
    (he _ (mul_ne_zero hs ht) (dvd_mul_left _ _))

theorem LimitSpace.project [Fintype ι] [Fintype κ] (h : LimitSpace V A d B)
    (j : ℕ) (f : κ → ι) (hf : ∀ i, d i ≤ j ↔ i ∈ Set.range f) :
    LimitSpace V (A.map (restrict K f)) (d ∘ f) (B.map (restrict (ResidueField V) f)) := by
  have hr := h.ranks j
  obtain ⟨s,hs,hh⟩ := h
  refine ⟨s,hs,fun t ht hd => ?_⟩
  have ht' : (t : K) ≠ 0 := fun e => ht (Subtype.ext e)
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [← hh t ht hd,← restrict_zoom]
    exact restrict_reduction V _ f
  · rw [reduction_rank,zoom_rank _ _ ht',restrict_rank _ d j f hf,restrict_rank _ d j f hf,hr]


end Gromov.CurvedNonlinear.Specialization
