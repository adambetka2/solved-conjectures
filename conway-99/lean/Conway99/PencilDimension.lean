module

public import Conway99.PrimitivePencil

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Module

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

omit [Fintype ι] [Fintype κ] in
lemma independent_complex {M : τ → Matrix ι κ ℚ} (u : LinearIndependent ℚ M) :
    LinearIndependent ℂ (fun a => (M a).map (algebraMap ℚ ℂ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h a
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro l
  refine Fintype.linearIndependent_iff.mp u (fun b => l (g b)) ?_ a
  ext i j
  have t := congrArg (fun N => N i j) h
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,
    Matrix.zero_apply] at t ⊢
  have w (b : τ) : g b * algebraMap ℚ ℂ (M b i j) = M b i j • g b := by
    rw [Algebra.smul_def,mul_comm]
  simp only [w] at t
  have z := congrArg l t
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at z
  simpa only [mul_comm] using z

lemma dimension_complex (S : Submodule ℚ (Matrix ι κ ℚ)) :
    finrank ℂ (Submodule.span ℂ ((fun X : Matrix ι κ ℚ => X.map (algebraMap ℚ ℂ)) ''
      (S : Set (Matrix ι κ ℚ)))) = finrank ℚ S := by
  let b := Module.finBasis ℚ S
  let B := fun i => (b i).val.map (algebraMap ℚ ℂ)
  have w : LinearIndependent ℂ B :=
    independent_complex (M := fun i => (b i).val)
      (b.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective))
  have a : Submodule.span ℂ ((fun X : Matrix ι κ ℚ => X.map (algebraMap ℚ ℂ)) ''
      (S : Set (Matrix ι κ ℚ))) = Submodule.span ℂ (Set.range B) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨M,m,rfl⟩
      let v : S := ⟨M,m⟩
      have e : M.map (algebraMap ℚ ℂ) = ∑ i, algebraMap ℚ ℂ (b.repr v i) • B i := by
        ext i j
        have c := congrArg (fun x : S => x.val i j) (b.sum_repr v)
        simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Matrix.sum_apply,
          Matrix.smul_apply,smul_eq_mul] at c
        change (∑ t, b.repr v t * (b t).val i j) = M i j at c
        simp only [B,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
          ← c,map_sum,map_mul]
      change M.map (algebraMap ℚ ℂ) ∈ Submodule.span ℂ (Set.range B)
      rw [e]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self i)))
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(b i).property,rfl⟩
  rw [a,finrank_span_eq_card w,Fintype.card_fin]

variable (f : Basis ι ℚ (eigenspaceF G)) (e : Basis κ ℚ (eigenspaceE G))

omit [Fintype ι] [Fintype κ] in
lemma block_zero (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (w : primitiveBlock f e X = 0) : X = 0 := by
  let T (u : eigenspaceF G) : eigenspaceE G →ₗ[ℚ] ℚ :=
    { toFun := fun v => u.val ⬝ᵥ X *ᵥ v.val
      map_add' := by intros; simp only [Submodule.coe_add,mulVec_add,dotProduct_add]
      map_smul' := by
        intros
        simp only [Submodule.coe_smul_of_tower,mulVec_smul,dotProduct_smul,RingHom.id_apply] }
  have t (i : ι) : T (f i) = 0 :=
    e.ext fun j => congrArg (fun M => M i j) w
  have l (v : eigenspaceE G) (u : eigenspaceF G) : u.val ⬝ᵥ X *ᵥ v.val = 0 := by
    let L : eigenspaceF G →ₗ[ℚ] ℚ :=
      { toFun := fun s => s.val ⬝ᵥ X *ᵥ v.val
        map_add' := by intros; simp only [Submodule.coe_add,add_dotProduct]
        map_smul' := by
          intros
          simp only [Submodule.coe_smul_of_tower,smul_dotProduct,RingHom.id_apply] }
    have d : L = 0 := f.ext fun i => LinearMap.congr_fun (t i) v
    exact LinearMap.congr_fun d u
  have a : projF G * X * projE G = 0 := by
    ext x y
    have d : (projE G).col y ∈ eigenspaceE G := by
      rw [← range_projE_eq_eigenspaceE h]
      exact ⟨Pi.single y 1,Matrix.mulVec_single_one _ _⟩
    have r : (projF G).row x ∈ eigenspaceF G := by
      rw [← range_projF_eq_eigenspaceF h]
      refine ⟨Pi.single x 1, ?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      funext a
      exact congrArg (fun N => N x a) (projF_transpose (G := G))
    rw [Matrix.mul_assoc]
    exact l ⟨_,d⟩ ⟨_,r⟩
  have y : X.IsSymm := m.1
  have g := congrArg transpose a
  rw [transpose_mul,transpose_mul,projE_transpose,projF_transpose,y.eq,transpose_zero,
    ← Matrix.mul_assoc] at g
  have k := (cross_proj h).2 X m
  rw [cross_apply,g,transpose_zero,add_zero] at k
  exact k.symm

theorem pencil_dimension (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    finrank ℂ (primitivePencil c f e) + 231 = finrank ℚ (squareSpace G) := by
  have w : Function.Injective ((primitiveBlock f e).domRestrict (primitive c)) := by
    intro M N eqn
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply block_zero f e h (show M.val - N.val ∈ mixed G from
      (mixed G).sub_mem M.property.1.2 N.property.1.2)
    rw [map_sub]
    exact sub_eq_zero.mpr eqn
  rw [primitivePencil,dimension_complex,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj w,primitive_exact h c]

end Conway99.Correspondence
