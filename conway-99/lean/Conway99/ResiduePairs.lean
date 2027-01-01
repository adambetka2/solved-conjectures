module

public import Conway99.ResidueModes

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} {E F : Submodule 𝔽 (V → 𝔽)} {X Y : Matrix V V 𝔽}

def residueRect (E F : Submodule 𝔽 (V → 𝔽)) :=
  Submodule.span 𝔽 {Z | ∃ e ∈ E, ∃ f ∈ F, Z = vecMulVec e f}

def residueSym (V : Type*) : Module.End 𝔽 (Matrix V V 𝔽) where
  toFun X := X + Xᵀ
  map_add' X Y := by rw [transpose_add]; abel
  map_smul' a X := by rw [transpose_smul,smul_add]; rfl

def residueForms (E F : Submodule 𝔽 (V → 𝔽)) :=
  (residueRect E F).map (residueSym V)

lemma residue_rect_simple {e f : V → 𝔽} (a : e ∈ E) (b : f ∈ F) :
    vecMulVec e f ∈ residueRect E F :=
  Submodule.subset_span ⟨e,a,f,b,rfl⟩

lemma residue_rect_induction {C : Matrix V V 𝔽 → Prop}
    (p : X ∈ residueRect E F) (z : C 0)
    (s : ∀ e ∈ E, ∀ f ∈ F, C (vecMulVec e f))
    (a : ∀ Y Z, C Y → C Z → C (Y+Z)) (m : ∀ (c : 𝔽) Y, C Y → C (c • Y)) :
    C X := by
  refine Submodule.span_induction (p := fun W _ => C W) ?_ z ?_ ?_ p
  · rintro _ ⟨e,q,f,w,rfl⟩
    exact s _ q _ w
  · exact fun Y Z _ _ r t => a Y Z r t
  · exact fun c Y _ r => m c Y r

lemma residue_columns (p : X ∈ residueRect E F) (i : V) :
    (fun j => X j i) ∈ E ∧ (fun j => X i j) ∈ F := by
  refine residue_rect_induction (C := fun Z => (fun j => Z j i) ∈ E ∧
    (fun j => Z i j) ∈ F) p ⟨E.zero_mem,F.zero_mem⟩ ?_ ?_ ?_
  · intro e a f b
    constructor
    · convert E.smul_mem (f i) a using 1
      funext j
      exact mul_comm _ _
    exact F.smul_mem (e i) b
  · exact fun _ _ h g => ⟨E.add_mem h.1 g.1,F.add_mem h.2 g.2⟩
  · exact fun c _ h => ⟨E.smul_mem c h.1,F.smul_mem c h.2⟩

lemma residue_is_symm (p : X ∈ residueForms E F) : X.IsSymm := by
  obtain ⟨Y,_,rfl⟩ := p
  change (Y + Yᵀ)ᵀ = Y + Yᵀ
  rw [transpose_add,transpose_transpose,add_comm]

lemma residue_vec_independent {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → V → 𝔽} {v : κ → V → 𝔽}
    (e : LinearIndependent 𝔽 u) (f : LinearIndependent 𝔽 v) :
    LinearIndependent 𝔽 (fun p : ι × κ => vecMulVec (u p.1) (v p.2)) := by
  rw [Fintype.linearIndependent_iff] at e f ⊢
  intro g a p
  rw [Fintype.sum_prod_type] at a
  have t (j : V) (x : ι) : ∑ y, g (x,y) * v y j = 0 := by
    refine e (fun x => ∑ y, g (x,y) * v y j) ?_ x
    funext i
    have d := congrArg (fun Z : Matrix V V 𝔽 => Z i j) a
    simp only [Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,Matrix.zero_apply,
      smul_eq_mul] at d
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,Pi.zero_apply]
    rw [← d]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  obtain ⟨x,y⟩ := p
  refine f (fun y => g (x,y)) ?_ y
  funext j
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using t j x

theorem residue_rect_lower [Fintype V] (E F : Submodule 𝔽 (V → 𝔽)) :
    finrank 𝔽 E * finrank 𝔽 F ≤ finrank 𝔽 (residueRect E F) := by
  let e := Module.finBasis 𝔽 E
  let f := Module.finBasis 𝔽 F
  let b : Fin (finrank 𝔽 E) × Fin (finrank 𝔽 F) → residueRect E F := fun p =>
    ⟨_,residue_rect_simple (e p.1).property (f p.2).property⟩
  have h : LinearIndependent 𝔽 b := by
    have h₁ := e.linearIndependent.map' E.subtype E.ker_subtype
    have h₂ := f.linearIndependent.map' F.subtype F.ker_subtype
    have y := residue_vec_independent h₁ h₂
    apply LinearIndependent.of_comp (residueRect E F).subtype
    exact y
  simpa using h.fintype_card_le_finrank

end Conway99.Correspondence
