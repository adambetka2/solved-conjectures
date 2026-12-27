module

public import Gromov.CurvedNonlinear.Remaining.JetLimit
public import Gromov.Curved.Degeneration.Joint
public import Gromov.Curved.Slice.Reduce

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Specialization

open Matrix IsLocalRing Module Gromov.Curved.Conormal Coisotropic Slice

variable {ι σ K L R : Type} [Field K] [Field L] [CommRing R] [Fintype ι] [Fintype σ]

lemma nullity_le [DecidableEq σ] (M : Matrix ι σ R) (p : R →+* K) (φ : R →+* L)
    (h : RingHom.ker φ ≤ RingHom.ker p) :
    nullity (M.map φ) ≤ nullity (M.map p) := by
  let d := nullity (M.map p)
  obtain ⟨r,s,hs⟩ := choose_chart M p (show nullity (M.map p) = d from rfl)
  have he : φ (chart M r s).det ≠ 0 := fun e => hs (h e)
  let A := LinearMap.ker (M.map φ).mulVecLin
  let F : A →ₗ[L] (Fin d → L) :=
    { toFun := fun x j => x.val (r j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply Subtype.ext
    have hu := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det ((chart M r s).map φ)).mpr
        (isUnit_iff_ne_zero.mpr (by rw [RingHom.map_det] at he; exact he)))
    apply hu
    change _ = _ *ᵥ (0 : σ → L)
    rw [Matrix.mulVec_zero]
    funext j
    change ((complete M r).map φ *ᵥ x.val) (s j) = 0
    cases s j with
    | inl i => exact congrFun (show (M.map φ) *ᵥ x.val = 0 from x.property) i
    | inr i => rw [down]; exact congrFun hx i
  simpa only [finrank_pi,Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective hi

def rows (M : Matrix ι σ K) := Submodule.span K (Set.range M.row)

lemma rows_rank (M : Matrix ι σ K) :
    finrank K (rows M) + nullity M = Fintype.card σ := by
  have H := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,← Matrix.finrank_span_range_row,finrank_pi] at H
  exact H

variable {τ : Type} [Fintype τ] [DecidableEq τ] [Algebra ℚ R] [CharZero K]
    {D : τ → Derivation ℚ R R}

open MvPowerSeries

def table (hc : Commutes D) (p : R →+* K) (M : Matrix ι σ R) (E : Finset (Power τ)) :=
  Submodule.span K (Set.range fun x : ι × Power τ => fun j : E × σ =>
    coeff j.1.val (taylor hc p (M x.1 j.2) * monomial x.2 1))

def constantRow (K : Type) [Field K] (σ : Type) {E : Finset (Power τ)} (h : 0 ∈ E) :
    (E × σ → K) →ₗ[K] (σ → K) where
  toFun x i := x (⟨0,h⟩,i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] [Fintype σ] in
theorem table_const (hc : Commutes D) (p : R →+* K) (M : Matrix ι σ R)
    {E : Finset (Power τ)} (h : 0 ∈ E) :
    (table hc p M E).map (constantRow K σ h) = rows (M.map p) := by
  rw [table,Submodule.map_span,← Set.range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,b⟩,rfl⟩
    by_cases hb : b = 0
    · subst b
      refine Submodule.subset_span (Set.mem_range.mpr ⟨i,?_⟩)
      funext j
      simp [constantRow,Matrix.row,taylor_const hc]
    · change _ ∈ rows (M.map p)
      convert (rows (M.map p)).zero_mem using 1
      funext j
      simp [constantRow]
      right
      rw [← coeff_zero_eq_constantCoeff_apply,coeff_monomial_ne (Ne.symm hb)]
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine Submodule.subset_span (Set.mem_range.mpr ⟨(i,0),?_⟩)
    funext j
    simp [constantRow,Matrix.row,taylor_const hc]

def order {E : Finset (Power τ)} (i : E × σ) : ℕ := Finsupp.degree i.1.val

omit [CharZero K] [Fintype τ] [DecidableEq τ] in
lemma constant_rank {E : Finset (Power τ)} (h : 0 ∈ E) (A : Submodule K (E × σ → K)) :
    finrank K (A.map (constantRow K σ h)) = visibleRank A order 0 := by
  have e : LinearMap.ker (constantRow K σ h) = flag K order 0 := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro hx
      rintro ⟨⟨a,ha⟩,i⟩ he
      have ha' : a = 0 := (Finsupp.degree_eq_zero_iff a).mp (Nat.eq_zero_of_le_zero he)
      subst a
      exact congrFun hx i
    · intro hx
      exact funext fun i => hx (⟨0,h⟩,i) (by simp [order])
  have q := ((constantRow K σ h).domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← A.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,e] at q
  unfold visibleRank
  omega

omit [CharZero K] [Fintype τ] [DecidableEq τ] [Fintype σ] in
lemma reduce_constant (V : ValuationSubring K) {E : Finset (Power τ)} (h : 0 ∈ E)
    (A : Submodule K (E × σ → K)) (t : K) :
    (reduction V (A.map (zoom order t))).map (constantRow (ResidueField V) σ h) ≤
      reduction V (A.map (constantRow K σ h)) := by
  rintro _ ⟨u,⟨x,⟨y,hy,ey⟩,e⟩,rfl⟩
  refine ⟨fun i => x (⟨0,h⟩,i),⟨y,hy,?_⟩,fun i => e _⟩
  funext i
  simpa [zoom,order,constantRow] using congrFun ey (⟨0,h⟩,i)

theorem scaled_table (V : ValuationSubring K) (hc : Commutes D) (p : R →+* K)
    (M : Matrix ι σ R) {E : Finset (Power τ)} (h : 0 ∈ E) :
    ∃ s : V, s ≠ 0 ∧ ∀ t : V, t ≠ 0 → s ∣ t →
      let B := reduction V ((table hc p M E).map (zoom order (t : K)))
      B.map (constantRow (ResidueField V) σ h) = reduction V (rows (M.map p)) ∧
      (∀ j, visibleRank B order j = visibleRank (table hc p M E) order j) ∧
      (nullity (M.map p) > 0 → B ≠ ⊤) := by
  obtain ⟨s,hs,hh⟩ := jet_ranks V (table hc p M E) order
  refine ⟨s,hs,fun t ht hd => ?_⟩
  obtain ⟨_,hr⟩ := hh t ht hd
  intro B
  have he : B.map (constantRow (ResidueField V) σ h) = reduction V (rows (M.map p)) := by
    rw [← table_const hc p M h]
    apply Submodule.eq_of_le_of_finrank_le (reduce_constant V h _ (t : K))
    rw [reduction_rank,constant_rank,constant_rank,hr 0]
  refine ⟨he,hr,fun hn hb => ?_⟩
  have hu : Function.Surjective (constantRow (ResidueField V) σ h) :=
    fun x => ⟨fun i => x i.2,rfl⟩
  rw [hb,Submodule.map_top,LinearMap.range_eq_top.mpr hu] at he
  have hh' := reduction_rank V (rows (M.map p))
  rw [← he,finrank_top,finrank_pi] at hh'
  have := rows_rank (M.map p)
  omega

omit [CharZero K] [Fintype ι] [Fintype σ] [Algebra ℚ R] in
lemma ordinary_rows (V : ValuationSubring L) (a : R →+* V) (M : Matrix ι σ R) :
    rows (M.map ((residue V).comp a)) ≤
      reduction V (rows (M.map (V.toSubring.subtype.comp a))) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨fun j => a (M i j),Submodule.subset_span (Set.mem_range_self i),fun _ => rfl⟩

omit [CharZero K] [Algebra ℚ R] in
theorem jump_rows [DecidableEq σ] (M : Matrix ι σ R) (p : R →+* K) (φ : R →+* L)
    (h : RingHom.ker φ ≤ RingHom.ker p) (hj : nullity (M.map φ) < nullity (M.map p)) :
    ∃ (V : ValuationSubring L) (a : R →+* V),
      V.toSubring.subtype.comp a = φ ∧ RingHom.ker ((residue V).comp a) = RingHom.ker p ∧
      rows (M.map ((residue V).comp a)) < reduction V (rows (M.map φ)) ∧
      finrank (ResidueField V) (reduction V (rows (M.map φ))) =
        finrank (ResidueField V) (rows (M.map ((residue V).comp a))) +
          (nullity (M.map p) - nullity (M.map φ)) := by
  obtain ⟨V,a,ha,hr⟩ := dominate (RingHom.ker_isPrime p) h φ rfl
  have he := le_antisymm (nullity_le M p _ hr.le) (nullity_le M _ p hr.ge)
  have he' := rows_rank (M.map ((residue V).comp a))
  rw [he] at he'
  have hg := rows_rank (M.map φ)
  have hd := reduction_rank V (rows (M.map φ))
  refine ⟨V,a,ha,hr,lt_of_le_not_ge ?_ ?_,by omega⟩
  · rw [← ha]; exact ordinary_rows V a M
  · intro hn
    have := Submodule.finrank_mono hn
    omega

def inclusion (σ : Type) {E F : Finset (Power τ)} (h : E ⊆ F) (i : E × σ) : F × σ :=
  (⟨i.1.val,h i.1.property⟩,i.2)

omit [Fintype ι] [Fintype σ] in
lemma table_restrict (hc : Commutes D) (p : R →+* K) (M : Matrix ι σ R)
    {E F : Finset (Power τ)} (h : E ⊆ F) :
    (table hc p M F).map (restrict K (inclusion σ h)) = table hc p M E := by
  rw [table,Submodule.map_span,← Set.range_comp]
  rfl

omit [Fintype ι] in
theorem table_limit (V : ValuationSubring K) (hc : Commutes D) (p : R →+* K)
    (M : Matrix ι σ R) (hn : ∃ a : V, a ≠ 0 ∧ residue V a = 0) :
    ∃ B : (E : Finset (Power τ)) → Submodule (ResidueField V) (E × σ → ResidueField V),
      (∀ E, LimitSpace V (table hc p M E) order (B E)) ∧
      ∀ E F (h : E ⊆ F) (j : ℕ), (∀ a ∈ F, a ∈ E ↔ Finsupp.degree a ≤ j) →
        (B F).map (restrict (ResidueField V) (inclusion σ h)) = B E := by
  choose B hB using fun E => stabilizes V (table hc p M E) order hn
  refine ⟨B,hB,fun E F h j hj => ?_⟩
  have he (i : F × σ) : order i ≤ j ↔ i ∈ Set.range (inclusion σ h) := by
    rcases i with ⟨⟨a,ha⟩,i⟩
    constructor
    · exact fun e => ⟨(⟨a,(hj a ha).mpr e⟩,i),rfl⟩
    · rintro ⟨⟨⟨b,hb⟩,k⟩,eq⟩
      have hh : b = a := congrArg (fun z : F × σ => z.1.val) eq
      subst b
      exact (hj a ha).mp hb
  have hp := (hB F).project j _ he
  rw [table_restrict] at hp
  exact hp.unique (hB E)

open Gromov.Jets Ambient Ambient.Graded Degeneration MvPolynomial

def TaylorJump {n q : ℕ} {ν : Type} [Fintype ν]
    {p : Pol n q →+* K} (A : Adapter p ν) (ξ : Fin n → K)
    [CharZero L] (φ : Symb n q →+* L) (loss : ℕ) :=
  ∃ (V : ValuationSubring L) (a : Symb n q →+* V),
    V.toSubring.subtype.comp a = φ ∧
    RingHom.ker ((residue V).comp a) = RingHom.ker (eval₂Hom p ξ) ∧
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] {D : τ → Derivation ℚ (Symb n q) (Symb n q)}
      (hc : Commutes D),
      ∃ B : (E : Finset (Power τ)) → Submodule (ResidueField V) (E × SymSlot n → ResidueField V),
        (∀ E, LimitSpace V (table hc φ A.bundle E) order (B E)) ∧
        (∀ E F (h : E ⊆ F) (j : ℕ), (∀ a ∈ F, a ∈ E ↔ Finsupp.degree a ≤ j) →
          (B F).map (restrict (ResidueField V) (inclusion (SymSlot n) h)) = B E) ∧
        ∀ E (h : 0 ∈ E),
        let C := (B E).map (constantRow (ResidueField V) (SymSlot n) h)
        let U := rows (A.bundle.map ((residue V).comp a))
        B E ≠ ⊤ ∧ (∀ j, visibleRank (B E) order j = visibleRank (table hc φ A.bundle E) order j) ∧
          C = reduction V (rows (A.bundle.map φ)) ∧ U < C ∧
          finrank (ResidueField V) C = finrank (ResidueField V) U + loss

def ScaledJump (n q k k₀ : ℕ) :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : Pol n q →+* K) (ξ : Fin n → K)
    (ν : Type) (_ : Fintype ν) (A : Adapter p ν) (Q : Ideal (Pol n q)),
    Q ∈ (I n q).minimalPrimes ∧ Q < RingHom.ker p ∧
    LossAt (RingHom.ker p) ∧ Surviving A ξ (Slice.cone (horizontal q) Q) n ∧
    nullity (A.B ξ) = k ∧
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (φ : Symb n q →+* L),
      RingHom.ker φ = Slice.cone (horizontal q) Q ∧
      nullity (A.bundle.map φ) = k₀ ∧ RingHom.ker (φ.comp MvPolynomial.C) = Q ∧
      (∀ E, Sequence E (φ.comp MvPolynomial.C) (RingHom.ker p)) ∧ TaylorJump A ξ φ (k - k₀)

theorem scale_jump {n q k k₀ : ℕ} (h : JumpAt n q k k₀) (h₀ : 0 < k₀) (hk : k₀ < k) :
    ScaledJump n q k k₀ := by
  obtain ⟨K,hK,_,p,ξ,ν,hν,A,Q,hQ,hp,hl,hs,he,L,hL,_,φ,hφ,hg,hc,hseq⟩ := h
  have hi : RingHom.ker φ ≤ RingHom.ker (eval₂Hom p ξ) := by
    rw [hφ]
    exact hs.2.2.2.2.2.1
  unfold Adapter.B at he
  rw [← hg] at h₀ hk
  rw [← he] at hk
  obtain ⟨V,a,ha,hr,hlt,hd⟩ := jump_rows A.bundle _ _ hi hk
  rw [he,hg] at hd
  refine ⟨K,hK,inferInstance,p,ξ,ν,hν,A,Q,hQ,hp,hl,hs,he,L,hL,inferInstance,φ,hφ,hg,hc,hseq,
    V,a,ha,hr,?_⟩
  intro τ _ _ D hD
  have hn : ∃ u : V, u ≠ 0 ∧ residue V u = 0 := by
    obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_lt hp
    refine ⟨a (MvPolynomial.C x),fun h => hx' ?_,?_⟩
    · rw [← hc,RingHom.mem_ker,RingHom.comp_apply,← ha,RingHom.comp_apply,h,map_zero]
    · change MvPolynomial.C x ∈ RingHom.ker ((residue V).comp a)
      rw [hr,RingHom.mem_ker,eval₂Hom_C]
      exact hx
  obtain ⟨B,hB,hproj⟩ := table_limit V hD φ A.bundle hn
  refine ⟨B,hB,hproj,fun E e => ?_⟩
  obtain ⟨s,hz,hh⟩ := scaled_table V hD φ A.bundle e
  obtain ⟨t,ht,he'⟩ := hB E
  obtain ⟨heq,hj,hproper⟩ := hh (s*t) (mul_ne_zero hz ht) (dvd_mul_right _ _)
  rw [he' (s*t) (mul_ne_zero hz ht) (dvd_mul_left _ _)] at heq hj hproper
  exact ⟨hproper h₀,hj,heq,heq.symm ▸ hlt,by rw [heq]; exact hd⟩

theorem failure {n q : ℕ} (hn : 0 < n) (hq : slots n < q) (h : ¬Gromov.Curved.Case42 n q) :
    (∃ k, 2 ≤ k ∧ k * (q - slots n + k) ≤ n-1 ∧ StationaryAt n q k) ∨
    (∃ k k₀, 2 ≤ k ∧ k * (q - slots n + k) ≤ n ∧ 0 < k₀ ∧ k₀ < k ∧ ScaledJump n q k k₀) := by
  rcases (joint hn hq h).2.2 with H|⟨k,k₀,hk,hc,hg,hl,hj⟩
  · exact .inl H
  exact .inr ⟨k,k₀,hk,hc,hg,hl,scale_jump hj hg hl⟩


end Gromov.CurvedNonlinear.Specialization
