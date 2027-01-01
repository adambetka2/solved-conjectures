module

public import Conway99.ResidueAction

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] {E F : Submodule 𝔽 (V → 𝔽)} {X Y : Matrix V V 𝔽}

def residueBlock {n m : ℕ} (B : Matrix (Fin n) V 𝔽) (C : Matrix (Fin m) V 𝔽) :
    Matrix V V 𝔽 →ₗ[𝔽] Matrix (Fin n) (Fin m) 𝔽 where
  toFun X := B * X * Cᵀ
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

lemma residue_block_zero {n m : ℕ} {B : Matrix (Fin n) V 𝔽} {C : Matrix (Fin m) V 𝔽}
    (a : ∀ v ∈ E, B *ᵥ v = 0 → v = 0) (b : ∀ v ∈ F, C *ᵥ v = 0 → v = 0)
    (e : ∀ i, (fun j => X j i) ∈ E) (f : ∀ i, X i ∈ F)
    (p : residueBlock B C X = 0) : X = 0 := by
  have c (i : Fin m) : (fun j => (X * Cᵀ) j i) ∈ E := by
    have t : (fun j => (X * Cᵀ) j i) = ∑ k, C i k • (fun j => X j k) := by
      funext j
      rw [Matrix.mul_apply,Finset.sum_apply]
      exact sum_congr rfl fun k _ => mul_comm _ _
    rw [t]
    exact E.sum_mem fun k _ => E.smul_mem _ (e k)
  change B * X * Cᵀ = 0 at p
  rw [Matrix.mul_assoc] at p
  have d := congrArg transpose (residue_cancel_left a c p)
  rw [transpose_mul,transpose_transpose,transpose_zero] at d
  have z : Xᵀ = 0 := residue_cancel_left b f d
  exact transpose_injective (by rw [z,transpose_zero])

lemma residue_rect_dimension (E F : Submodule 𝔽 (V → 𝔽)) :
    finrank 𝔽 (residueRect E F) = finrank 𝔽 E * finrank 𝔽 F := by
  refine le_antisymm ?_ (residue_rect_lower E F)
  obtain ⟨B,h⟩ := residue_left_inverse E
  obtain ⟨C,k⟩ := residue_left_inverse F
  have a : Function.Injective ((residueBlock B C).domRestrict (residueRect E F)) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro Y p
    exact Subtype.ext (residue_block_zero h k (fun i => (residue_columns Y.property i).1)
      (fun i => (residue_columns Y.property i).2) p)
  simpa [finrank_matrix] using LinearMap.finrank_le_finrank_of_injective a

lemma residue_symmetric_dimension {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Module.Finite 𝔽 W]
    {n : ℕ} (f : W →ₗ[𝔽] Matrix (Fin n) (Fin n) 𝔽)
    (s : ∀ x, (f x).IsSymm) (e : ∀ x, f x = 0 → x = 0) :
    2 * finrank 𝔽 W ≤ n*n + n := by
  let L : (W × W) →ₗ[𝔽] Matrix (Fin n) (Fin n) 𝔽 × (Fin n → 𝔽) :=
    { toFun := fun p => (Matrix.of fun i j => if i ≤ j then f p.1 i j else f p.2 j i,
        fun i => f p.2 i i)
      map_add' := by
        intro a b
        apply Prod.ext
        · ext i j
          simp only [Matrix.of_apply,Prod.fst_add,Prod.snd_add,map_add,Matrix.add_apply]
          split <;> rfl
        funext i
        simp
      map_smul' := by
        intro c a
        apply Prod.ext
        · ext i j
          simp only [Matrix.of_apply,Prod.smul_fst,Prod.smul_snd,map_smul,Matrix.smul_apply]
          split <;> rfl
        funext i
        simp }
  have u : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr ?_
    rintro ⟨a,b⟩ p
    have v (i j : Fin n) : (if i ≤ j then f a i j else f b j i) = 0 :=
      congrArg (fun q => q.1 i j) p
    have t (i : Fin n) : f b i i = 0 := congrArg (fun q => q.2 i) p
    refine Prod.ext (e a ?_) (e b ?_)
    · ext i j
      rw [Matrix.zero_apply]
      rcases le_total i j with l|l
      · simpa only [ite_eq_left l] using v i j
      rw [(s a).apply j i]
      simpa only [ite_eq_left l] using v j i
    ext i j
    rw [Matrix.zero_apply]
    rcases lt_trichotomy i j with l|l|l
    · simpa only [ite_eq_right l.not_ge] using v j i
    · subst j
      exact t i
    rw [(s b).apply j i]
    simpa only [ite_eq_right l.not_ge] using v i j
  have y := LinearMap.finrank_le_finrank_of_injective u
  simpa [finrank_matrix,two_mul] using y

theorem residue_square_dimension (E : Submodule 𝔽 (V → 𝔽)) :
    2 * finrank 𝔽 (residueForms E E) ≤ finrank 𝔽 E * finrank 𝔽 E + finrank 𝔽 E := by
  obtain ⟨B,h⟩ := residue_left_inverse E
  refine residue_symmetric_dimension ((residueBlock B B).domRestrict (residueForms E E)) ?_ ?_
  · intro Y
    change (B * Y.val * Bᵀ)ᵀ = B * Y.val * Bᵀ
    rw [transpose_mul,transpose_mul,transpose_transpose,(residue_is_symm Y.property).eq,
      Matrix.mul_assoc]
  intro Y p
  have a (i : V) : (fun j => Y.val j i) ∈ E := by
    obtain ⟨Z,t,s⟩ := Y.property
    rw [← s]
    exact E.add_mem (residue_columns t i).1 (residue_columns t i).2
  have b (i : V) : Y.val i ∈ E := by
    have t : Y.val i = fun j => Y.val j i :=
      funext fun j => ((residue_is_symm Y.property).apply i j).symm
    rw [t]
    exact a i
  exact Subtype.ext (residue_block_zero h h a b p)

def residueWedge (E : Submodule 𝔽 (V → 𝔽)) : Submodule 𝔽 (Matrix V V 𝔽) where
  carrier := {X | Xᵀ = -X ∧ ∀ i, (fun j => X j i) ∈ E}
  zero_mem' := ⟨by simp,fun _ => E.zero_mem⟩
  add_mem' := by
    rintro X Y ⟨s,a⟩ ⟨t,b⟩
    exact ⟨by rw [transpose_add,s,t,neg_add],fun i => E.add_mem (a i) (b i)⟩
  smul_mem' := by
    rintro c X ⟨s,a⟩
    exact ⟨by rw [transpose_smul,s,smul_neg],fun i => E.smul_mem c (a i)⟩

lemma residue_wedge_upper (E : Submodule 𝔽 (V → 𝔽)) :
    finrank 𝔽 (residueWedge E) ≤ (finrank 𝔽 E).choose 2 := by
  obtain ⟨B,h⟩ := residue_left_inverse E
  refine residue_alternating_bound ((residueBlock B B).domRestrict (residueWedge E)) ?_ ?_
  · intro Y
    change (B * Y.val * Bᵀ)ᵀ = -(B * Y.val * Bᵀ)
    rw [transpose_mul,transpose_mul,transpose_transpose,Y.property.1,
      Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  intro Y p
  have b (i : V) : Y.val i ∈ E := by
    have t : Y.val i = -(fun j => Y.val j i) :=
      funext fun j => congrArg (fun M => M j i) Y.property.1
    rw [t]
    exact E.neg_mem (Y.property.2 i)
  exact Subtype.ext (residue_block_zero h h Y.property.2 b p)

lemma residue_rect_skew_lower (E : Submodule 𝔽 (V → 𝔽)) :
    (finrank 𝔽 E).choose 2 ≤ finrank 𝔽 ↥(residueRect E E ⊓ LinearMap.ker (residueSym V)) := by
  have a := residue_square_dimension E
  unfold residueForms at a
  have b := residue_restrict_rank (residueRect E E) (residueSym V)
  rw [residue_rect_dimension] at b
  rw [Nat.choose_two_right,Nat.mul_sub_left_distrib,mul_one]
  omega

theorem residue_wedge_dimension (E : Submodule 𝔽 (V → 𝔽)) :
    finrank 𝔽 (residueWedge E) = (finrank 𝔽 E).choose 2 := by
  refine le_antisymm (residue_wedge_upper E) ((residue_rect_skew_lower E).trans ?_)
  refine Submodule.finrank_mono ?_
  intro X p
  obtain ⟨a,b⟩ := residue_skew_columns p
  exact ⟨a,fun i => (b i).1⟩

theorem residue_form_exact (E F : Submodule 𝔽 (V → 𝔽)) :
    finrank 𝔽 (residueForms E F) + (finrank 𝔽 ↥(E ⊓ F)).choose 2 =
      finrank 𝔽 E * finrank 𝔽 F := by
  have r := residue_restrict_rank (residueRect E F) (residueSym V)
  rw [residue_rect_dimension] at r
  have s : residueRect (E ⊓ F) (E ⊓ F) ≤ residueRect E F := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,a,v,b,rfl⟩
    exact residue_rect_simple a.1 b.2
  have a := (residue_rect_skew_lower (E ⊓ F)).trans
    (Submodule.finrank_mono (inf_le_inf s (le_refl (LinearMap.ker (residueSym V)))))
  have b := residue_skew_bound E F
  unfold residueForms
  omega

end Conway99.Correspondence
