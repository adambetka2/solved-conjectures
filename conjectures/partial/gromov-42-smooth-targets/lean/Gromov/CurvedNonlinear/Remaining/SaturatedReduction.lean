module

public import Gromov.Curved.ConormalValuation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Specialization

open IsLocalRing Module

variable {ι K : Type} [Field K] (V : ValuationSubring K)

def reduction (A : Submodule K (ι → K)) :
    Submodule (ResidueField V) (ι → ResidueField V) where
  carrier := {u | ∃ z : ι → V, (fun i => (z i : K)) ∈ A ∧ ∀ i, residue V (z i) = u i}
  zero_mem' := ⟨0, A.zero_mem, fun i => by simp⟩
  add_mem' := by
    rintro u v ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    exact ⟨x+y, A.add_mem hx hy, fun i => by simp [ex,ey]⟩
  smul_mem' := by
    rintro a u ⟨x,hx,ex⟩
    obtain ⟨b,rfl⟩ := residue_surjective a
    exact ⟨fun i => b * x i, A.smul_mem (b : K) hx,
      fun i => by simp [ex]⟩

lemma reduction_mono {A B : Submodule K (ι → K)} (h : A ≤ B) :
    reduction V A ≤ reduction V B := by
  rintro u ⟨x,hx,e⟩
  exact ⟨x,h hx,e⟩

def slice (A : Submodule K (ι → K)) (i : ι) :=
  A ⊓ LinearMap.ker (LinearMap.proj i : (ι → K) →ₗ[K] K)

lemma slice_rank [Fintype ι] (A : Submodule K (ι → K)) (i : ι)
    (w : ι → K) (hw : w ∈ A) (hi : w i = 1) :
    1 + finrank K (slice A i) = finrank K A := by
  let p := (LinearMap.proj i : (ι → K) →ₗ[K] K)
  have e : LinearMap.range (p.domRestrict A) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    exact ⟨⟨a • w,A.smul_mem a hw⟩,show a * w i = a by rw [hi,mul_one]⟩
  have q := (p.domRestrict A).finrank_range_add_finrank_ker
  rw [e,finrank_top,finrank_self,LinearMap.ker_domRestrict,
    ← A.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype] at q
  exact q

lemma slice_reduction (A : Submodule K (ι → K)) (i : ι)
    (w : ι → V) (hw : (fun j => (w j : K)) ∈ A) (hi : w i = 1) :
    reduction V (slice A i) = slice (reduction V A) i := by
  ext u
  constructor
  · rintro ⟨x,⟨hx,h⟩,e⟩
    change (x i : K) = 0 at h
    have hz : x i = 0 := Subtype.ext h
    exact ⟨⟨x,hx,e⟩,show u i = 0 by rw [← e,hz,map_zero]⟩
  · rintro ⟨⟨x,hx,e⟩,h⟩
    change u i = 0 at h
    refine ⟨fun j => x j - x i * w j,⟨?_,?_⟩,?_⟩
    · exact A.sub_mem hx (A.smul_mem (x i : K) hw)
    · change ((x i - x i * w i : V) : K) = 0
      simp [hi]
    · intro j
      simp [e,h]


theorem reduction_rank [Fintype ι] (A : Submodule K (ι → K)) :
    finrank (ResidueField V) (reduction V A) = finrank K A := by
  by_cases h : A = ⊥
  · subst A
    have e : reduction V (⊥ : Submodule K (ι → K)) = ⊥ := by
      apply eq_bot_iff.mpr
      rintro u ⟨x,hx,ex⟩
      change (fun j => (x j : K)) = 0 at hx
      change u = 0
      funext i
      have hz : x i = 0 := Subtype.ext (congrFun hx i)
      rw [← ex,hz,map_zero,Pi.zero_apply]
    rw [e]
    simp
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨w,t,i,hi,e⟩ := Curved.Conormal.normalize V v (Function.ne_iff.mp nv)
  have hw : (fun j => (w j : K)) ∈ A := by
    rw [show (fun j => (w j : K)) = t • v from funext e]
    exact A.smul_mem _ hv
  have a := slice_rank A i _ hw (by simp [hi])
  have b := slice_rank (reduction V A) i (fun j => residue V (w j)) ⟨w,hw,fun _ => rfl⟩
    (by simp [hi])
  rw [← slice_reduction V A i w hw hi,reduction_rank (slice A i)] at b
  exact b.symm.trans a
termination_by finrank K A
decreasing_by omega


theorem reduction_strict [Fintype ι] {A B : Submodule K (ι → K)} (h : A < B) :
    reduction V A < reduction V B := by
  refine lt_of_le_not_ge (reduction_mono V h.le) fun e => ?_
  have p := Submodule.finrank_mono e
  rw [reduction_rank,reduction_rank] at p
  exact (Submodule.finrank_lt_finrank_of_lt h).not_ge p

theorem reduction_proper [Fintype ι] {A : Submodule K (ι → K)} (h : A ≠ ⊤) :
    reduction V A ≠ ⊤ :=
  (reduction_strict V (lt_top_iff_ne_top.mpr h)).ne_top

theorem reduction_defect [Fintype ι] (A B : Submodule K (ι → K)) :
    finrank (ResidueField V) (reduction V A ⊓ reduction V B : Submodule _ _) +
      finrank (ResidueField V) (reduction V A ⊔ reduction V B : Submodule _ _) =
    finrank K (A ⊓ B : Submodule _ _) + finrank K (A ⊔ B : Submodule _ _) := by
  rw [add_comm,Submodule.finrank_sup_add_finrank_inf_eq,reduction_rank,reduction_rank,
    ← Submodule.finrank_sup_add_finrank_inf_eq]
  omega

theorem reduction_exact [Fintype ι] (A B : Submodule K (ι → K)) :
    reduction V (A ⊓ B) = reduction V A ⊓ reduction V B ↔
    reduction V (A ⊔ B) = reduction V A ⊔ reduction V B := by
  have p := reduction_defect V A B
  constructor
  · intro h
    symm
    refine Submodule.eq_of_le_of_finrank_le
      (sup_le (reduction_mono V le_sup_left) (reduction_mono V le_sup_right)) ?_
    rw [← h,reduction_rank] at p
    rw [reduction_rank]
    omega
  · intro h
    refine Submodule.eq_of_le_of_finrank_le
      (le_inf (reduction_mono V inf_le_left) (reduction_mono V inf_le_right)) ?_
    rw [← h,reduction_rank] at p
    rw [reduction_rank]
    omega


theorem reduction_intersection [Fintype ι] (A B : Submodule K (ι → K)) :
    finrank K (A ⊓ B : Submodule _ _) ≤
      finrank (ResidueField V) (reduction V A ⊓ reduction V B : Submodule _ _) := by
  rw [← reduction_rank V (A ⊓ B)]
  exact Submodule.finrank_mono
    (le_inf (reduction_mono V inf_le_left) (reduction_mono V inf_le_right))

theorem reduction_balance [Fintype ι] (A B : Submodule K (ι → K))
    (h : 2 * finrank K (A ⊓ B : Submodule _ _) = finrank K A) :
    2 * finrank (ResidueField V) (reduction V A ⊓ reduction V B : Submodule _ _) =
      finrank (ResidueField V) (reduction V A) ↔
      reduction V (A ⊔ B) = reduction V A ⊔ reduction V B := by
  rw [← reduction_exact, reduction_rank]
  constructor
  · intro h'
    refine Submodule.eq_of_le_of_finrank_le
      (le_inf (reduction_mono V inf_le_left) (reduction_mono V inf_le_right)) ?_
    rw [reduction_rank]
    omega
  · intro h'
    rw [← h',reduction_rank,h]


def shift (K ι : Type) [Field K] : Module.End K (Bool × ι → K) where
  toFun x p := if p.1 then x (false,p.2) else 0
  map_add' x y := by ext ⟨b,i⟩; cases b <;> simp
  map_smul' c x := by ext ⟨b,i⟩; cases b <;> simp

lemma shift_vertical :
    reduction V (LinearMap.ker (shift K ι)) = LinearMap.ker (shift (ResidueField V) ι) := by
  ext u
  constructor
  · rintro ⟨x,hx,e⟩
    rw [LinearMap.mem_ker] at hx ⊢
    ext ⟨b,i⟩
    cases b
    · rfl
    · have h : x (false,i) = 0 := Subtype.ext (congrFun hx (true,i))
      exact show u (false,i) = 0 by rw [← e,h,map_zero]
  · intro h
    rw [LinearMap.mem_ker] at h
    choose z hz using fun i => residue_surjective (u (true,i))
    refine ⟨fun p => if p.1 then z p.2 else 0,?_,?_⟩
    · rw [LinearMap.mem_ker]
      ext ⟨b,i⟩
      cases b <;> rfl
    · rintro ⟨b,i⟩
      cases b
      · exact (map_zero (residue V)).trans (congrFun h (true,i)).symm
      · exact hz i

lemma shift_stable {A : Submodule K (Bool × ι → K)} (h : A.map (shift K ι) ≤ A) :
    (reduction V A).map (shift (ResidueField V) ι) ≤ reduction V A := by
  rintro _ ⟨u,⟨x,hx,e⟩,rfl⟩
  refine ⟨fun p => if p.1 then x (false,p.2) else 0,h ⟨_,hx,?_⟩,?_⟩
  · ext ⟨b,i⟩
    cases b <;> rfl
  · rintro ⟨b,i⟩
    cases b
    · exact map_zero _
    · exact e _

lemma shift_balance [Fintype ι] {A : Submodule K (Bool × ι → K)}
    (h : A.map (shift K ι) ≤ A) :
    A.map (shift K ι) = A ⊓ LinearMap.ker (shift K ι) ↔
    2 * finrank K (A ⊓ LinearMap.ker (shift K ι) : Submodule _ _) = finrank K A := by
  have q := ((shift K ι).domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict,← A.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype] at q
  have er : LinearMap.range ((shift K ι).domRestrict A) = A.map (shift K ι) := by
    exact LinearMap.range_domRestrict _ _
  rw [er] at q
  constructor
  · intro e
    rw [e] at q
    omega
  · intro e
    apply Submodule.eq_of_le_of_finrank_le (le_inf h ?_) (by omega)
    rintro _ ⟨x,_,rfl⟩
    rw [LinearMap.mem_ker]
    ext ⟨b,i⟩
    cases b <;> rfl

theorem shift_exact [Fintype ι] {A : Submodule K (Bool × ι → K)}
    (h : A.map (shift K ι) = A ⊓ LinearMap.ker (shift K ι)) :
    (reduction V A).map (shift (ResidueField V) ι) =
      reduction V A ⊓ LinearMap.ker (shift (ResidueField V) ι) ↔
    reduction V (A ⊔ LinearMap.ker (shift K ι)) =
      reduction V A ⊔ LinearMap.ker (shift (ResidueField V) ι) := by
  have l := h.le.trans inf_le_left
  rw [shift_balance (shift_stable V l)]
  have e := reduction_balance V A (LinearMap.ker (shift K ι)) ((shift_balance l).mp h)
  rw [shift_vertical] at e
  exact e


end Gromov.CurvedNonlinear.Specialization
