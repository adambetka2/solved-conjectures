module

public import Conway99.ResiduePairs

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] {E F : Submodule 𝔽 (V → 𝔽)} {X Y : Matrix V V 𝔽}

lemma residue_upper_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) 𝔽)
    (a : Xᵀ = -X) (e : ∀ i j, i < j → X i j = 0) : X = 0 := by
  have t (i j : Fin n) : X j i = -X i j := congrArg (fun Z => Z i j) a
  ext i j
  rcases lt_trichotomy i j with u|u|u
  · exact e i j u
  · subst j
    have d : 2 * X i i = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (t i i)
    exact (mul_eq_zero.mp d).resolve_left (by decide)
  rw [t j i,e j i u,neg_zero,Matrix.zero_apply]

lemma residue_alternating_bound {H : Type*} [AddCommGroup H] [Module 𝔽 H] [Module.Finite 𝔽 H]
    {n : ℕ} (f : H →ₗ[𝔽] Matrix (Fin n) (Fin n) 𝔽)
    (a : ∀ x, (f x)ᵀ = -(f x)) (e : ∀ x, f x = 0 → x = 0) :
    finrank 𝔽 H ≤ n.choose 2 := by
  let L : (H × H × (Fin n → 𝔽)) →ₗ[𝔽] Matrix (Fin n) (Fin n) 𝔽 :=
    { toFun := fun p => Matrix.of fun i j =>
        if i < j then f p.1 i j else if j < i then f p.2.1 j i else p.2.2 i
      map_add' := by
        intro x y
        ext i j
        simp only [Matrix.of_apply,Prod.fst_add,Prod.snd_add,map_add,
          Pi.add_apply,Matrix.add_apply]
        split_ifs <;> rfl
      map_smul' := by
        intro c x
        ext i j
        simp only [Matrix.of_apply,Prod.smul_fst,Prod.smul_snd,map_smul,
          Pi.smul_apply,Matrix.smul_apply,RingHom.id_apply]
        split_ifs <;> rfl }
  have inj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr ?_
    rintro ⟨x,y,z⟩ p
    have h (i j : Fin n) := congrArg (fun W => W i j) p
    have u : x = 0 := e x (residue_upper_zero _ (a x) fun i j d => by
      simpa [L,d] using h i j)
    have v : y = 0 := e y (residue_upper_zero _ (a y) fun i j d => by
      simpa [L,d,not_lt.mpr d.le] using h j i)
    have w : z = 0 := by
      funext i
      simpa [L] using h i i
    rw [u,v,w]
    rfl
  have t := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_prod,finrank_prod,finrank_pi,finrank_matrix,finrank_self,
    Fintype.card_fin,mul_one] at t
  rw [Nat.choose_two_right,Nat.mul_sub_left_distrib,mul_one]
  omega

lemma residue_left_inverse (H : Submodule 𝔽 (V → 𝔽)) :
    ∃ B : Matrix (Fin (finrank 𝔽 H)) V 𝔽,
      ∀ v ∈ H, B *ᵥ v = 0 → v = 0 := by
  classical
  let e := (Module.finBasis 𝔽 H).equivFun
  obtain ⟨f,h⟩ := e.toLinearMap.exists_extend
  refine ⟨LinearMap.toMatrix' f,?_⟩
  intro v p q
  rw [LinearMap.toMatrix'_mulVec] at q
  have y : e ⟨v,p⟩ = 0 := by
    change e.toLinearMap ⟨v,p⟩ = 0
    rw [← h,LinearMap.comp_apply]
    exact q
  exact congrArg Subtype.val (e.injective (y.trans (map_zero e).symm))

lemma residue_cancel_left {n : ℕ} {B : Matrix (Fin n) V 𝔽}
    (b : ∀ v ∈ E, B *ᵥ v = 0 → v = 0) {ι : Type*} {Z : Matrix V ι 𝔽}
    (p : ∀ i, (fun j => Z j i) ∈ E) (q : B * Z = 0) :
    Z = 0 := by
  ext i j
  have t : B *ᵥ (fun k => Z k j) = 0 := by
    funext l
    exact congrArg (fun W => W l j) q
  exact congrFun (b _ (p j) t) i

omit [Fintype V] in
lemma residue_skew_columns
    (p : X ∈ residueRect E F ⊓ LinearMap.ker (residueSym V)) :
    Xᵀ = -X ∧ ∀ i, (fun j => X j i) ∈ E ⊓ F := by
  have a : X + Xᵀ = 0 := p.2
  have e : Xᵀ = -X := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  refine ⟨e,fun i => ⟨(residue_columns p.1 i).1,?_⟩⟩
  have b : (fun j => X j i) = -(fun j => X i j) := by
    funext j
    exact congrArg (fun W => W i j) e
  rw [b]
  exact F.neg_mem (residue_columns p.1 i).2

theorem residue_skew_bound (E F : Submodule 𝔽 (V → 𝔽)) :
    finrank 𝔽 ↥(residueRect E F ⊓ LinearMap.ker (residueSym V)) ≤
      (finrank 𝔽 (E ⊓ F : Submodule 𝔽 (V → 𝔽))).choose 2 := by
  let H : Submodule 𝔽 (V → 𝔽) := E ⊓ F
  let W : Submodule 𝔽 (Matrix V V 𝔽) := residueRect E F ⊓ LinearMap.ker (residueSym V)
  obtain ⟨B,h⟩ := residue_left_inverse H
  let L : W →ₗ[𝔽] Matrix (Fin (finrank 𝔽 H)) (Fin (finrank 𝔽 H)) 𝔽 :=
    { toFun := fun X => B * X.val * Bᵀ
      map_add' := fun X Y => by
        change B * (X.val + Y.val) * Bᵀ = _
        rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := fun c X => by
        change B * (c • X.val) * Bᵀ = c • (B * X.val * Bᵀ)
        rw [Matrix.mul_smul,Matrix.smul_mul] }
  refine residue_alternating_bound L ?_ ?_
  · intro X
    change (B * X.val * Bᵀ)ᵀ = -(B * X.val * Bᵀ)
    rw [transpose_mul,transpose_mul,transpose_transpose,(residue_skew_columns X.property).1,
      Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  intro X hx
  obtain ⟨s,a⟩ := residue_skew_columns X.property
  have c (i : Fin (finrank 𝔽 H)) : (fun j => (X.val * Bᵀ) j i) ∈ H := by
    have t : (fun j => (X.val * Bᵀ) j i) =
        ∑ k, B i k • (fun j => X.val j k) := by
      funext j
      rw [Matrix.mul_apply,Finset.sum_apply]
      exact sum_congr rfl fun k _ => mul_comm _ _
    rw [t]
    exact H.sum_mem fun k _ => H.smul_mem _ (a k)
  change B * X.val * Bᵀ = 0 at hx
  rw [Matrix.mul_assoc] at hx
  have d := congrArg transpose (residue_cancel_left h c hx)
  rw [transpose_mul,transpose_transpose,s,Matrix.mul_neg,transpose_zero,neg_eq_zero] at d
  exact Subtype.ext (residue_cancel_left h a d)

lemma residue_restrict_rank {U W : Type*} [AddCommGroup U] [Module 𝔽 U] [Module.Finite 𝔽 U]
    [AddCommGroup W] [Module 𝔽 W] (S : Submodule 𝔽 U) (T : U →ₗ[𝔽] W) :
    finrank 𝔽 (S.map T) + finrank 𝔽 ↥(S ⊓ LinearMap.ker T) = finrank 𝔽 S := by
  have t := (T.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← S.finrank_map_subtype_eq, Submodule.map_comap_subtype] at t
  exact t

theorem residue_forms_dimension (E F : Submodule 𝔽 (V → 𝔽)) :
    finrank 𝔽 E * finrank 𝔽 F ≤ finrank 𝔽 (residueForms E F) +
      (finrank 𝔽 (E ⊓ F : Submodule 𝔽 (V → 𝔽))).choose 2 := by
  have a := residue_restrict_rank (residueRect E F) (residueSym V)
  have b := residue_skew_bound E F
  have c := residue_rect_lower E F
  unfold residueForms
  omega

end Conway99.Correspondence
