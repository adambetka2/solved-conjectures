module

public import Conway99.BranchForm

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {H : Submodule ℚ (V → ℚ)} {R : Submodule ℚ (Matrix V V ℚ)}
  {X : Matrix V V ℚ} {i j : V}

noncomputable def branchRestrict (H : Submodule ℚ (V → ℚ)) :
    Matrix V V ℚ →ₗ[ℚ] (H →ₗ[ℚ] H →ₗ[ℚ] ℚ) where
  toFun X := (Matrix.toBilin' X).compl₁₂ H.subtype H.subtype
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp

noncomputable def branchRead (H : Submodule ℚ (V → ℚ)) :
    (H →ₗ[ℚ] H →ₗ[ℚ] ℚ) →ₗ[ℚ] Matrix V V ℚ where
  toFun B := Matrix.of fun i j => B (faceColumn H i) (faceColumn H j)
  map_add' B C := by ext; rfl
  map_smul' c B := by ext; rfl

lemma branch_eval (s : X.IsSymm) (c : ∀ j, X.col j ∈ H) (i : V) (x : H) :
    branchRestrict H X (faceColumn H i) x = ∑ j, X j i * x.val j := by
  change Matrix.toBilin' X (faceColumn H i).val x.val = _
  rw [Matrix.toBilin'_apply,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul,s.apply i j]
  exact congrArg (· * x.val j) (faceColumn_pair H i ⟨_,c j⟩)

lemma branch_read (s : X.IsSymm) (c : ∀ j, X.col j ∈ H) :
    branchRead H (branchRestrict H X) = X := by
  ext i j
  change branchRestrict H X (faceColumn H i) (faceColumn H j) = _
  rw [branch_eval s c]
  simp_rw [mul_comm (X _ i)]
  rw [s.apply j i]
  exact faceColumn_pair H j ⟨_,c i⟩

lemma branch_restrict_symm (s : X.IsSymm) (x y : H) :
    branchRestrict H X x y = branchRestrict H X y x := by
  change Matrix.toBilin' X x.val y.val = Matrix.toBilin' X y.val x.val
  rw [Matrix.toBilin'_apply,Matrix.toBilin'_apply,sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [s.apply j i]
  ring

lemma branch_face_ne : faceColumn H i ≠ 0 ↔ columnActive H i := by
  constructor
  · intro h
    by_contra n
    exact h (Subtype.ext (funext fun j => by
      change outerFrame H j i = 0
      rw [(outer_frame_symm H).apply i j]
      exact outer_frame_inactive H n j))
  rintro ⟨f,hf,z⟩ e
  have a := faceColumn_pair H i ⟨f,hf⟩
  rw [e] at a
  exact z (by simpa using a.symm)

lemma branch_full (H : Submodule ℚ (V → ℚ)) (T : Submodule ℚ H)
    (c : ∀ i, faceColumn H i ∈ T) : T = ⊤ := by
  by_contra n
  have d := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr n)
  rw [finrank_top] at d
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq T
  have e : T.dualAnnihilator = ⊥ := by
    refine eq_bot_iff.mpr fun f m => ?_
    obtain ⟨x,rfl⟩ := (faceDual H).surjective f
    have z : x = 0 := by
      refine Subtype.ext (funext fun i => ?_)
      have b := (Submodule.mem_dualAnnihilator _).mp m _ (c i)
      change ∑ j, x.val j * (faceColumn H i).val j = 0 at b
      simp_rw [mul_comm (x.val _)] at b
      exact (faceColumn_pair H i x).symm.trans b
    rw [z,map_zero]
    exact Submodule.zero_mem _
  rw [e,finrank_bot] at a
  omega

lemma line_radical (h : G.IsSRGWith 99 14 1 2) (w : H ≤ eigenspaceF G)
    (p : X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ i j, G.Adj i j → X i j = 0) ∧ ∀ j, X.col j ∈ H)
    (n : branchRestrict H X ≠ 0) :
    finrank ℚ (LinearMap.ker (branchRestrict H X)) + 4 ≤ finrank ℚ H := by
  let B := branchRestrict H X
  let F := H.subtype.comp (faceDual H).symm.toLinearMap
  let U := (LinearMap.range B).map F
  have y (j : V) : X.col j ∈ U := by
    refine ⟨_,⟨faceColumn H j,rfl⟩,?_⟩
    have e : B (faceColumn H j) = faceDual H ⟨_,p.2.2.2 j⟩ := by
      exact LinearMap.ext (branch_eval p.1 p.2.2.2 j)
    rw [e]
    exact congrArg H.subtype ((faceDual H).symm_apply_apply _)
  have l : U ≤ H := by rintro _ ⟨f,_,rfl⟩; exact ((faceDual H).symm f).property
  have c := negative_column_bound h U (l.trans w) (Submodule.span ℚ {X}) (by
    intro Y m
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp m
    exact ⟨p.1.smul r,fun k => by simp [p.2.1],fun a b q => by simp [p.2.2.1 a b q],
      fun j => U.smul_mem r (y j)⟩)
  have b := B.finrank_range_add_finrank_ker
  have e := Submodule.finrank_map_le F (LinearMap.range B)
  have r : X ≠ 0 := fun z => n (by rw [z,map_zero])
  rw [finrank_span_singleton r] at c
  by_contra! no
  change finrank ℚ H < finrank ℚ (LinearMap.ker B) + 4 at no
  have a := Nat.choose_le_choose 2 (show finrank ℚ U - 2 ≤ 1 by unfold U; omega)
  rw [show (1 : ℕ).choose 2 = 0 by decide] at a
  omega

lemma branch_radical (h : G.IsSRGWith 99 14 1 2) (w : H ≤ eigenspaceF G)
    (d : finrank ℚ H = 5)
    (p : X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ i j, G.Adj i j → X i j = 0) ∧ ∀ j, X.col j ∈ H)
    (n : branchRestrict H X ≠ 0) :
    finrank ℚ (LinearMap.ker (branchRestrict H X)) ≤ 1 := by
  have b := line_radical h w p n
  omega

end Conway99.Correspondence
