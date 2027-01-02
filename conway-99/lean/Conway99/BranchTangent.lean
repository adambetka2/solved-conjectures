module

public import Conway99.BranchModel

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {H : Submodule ℚ (V → ℚ)} {R : Submodule ℚ (Matrix V V ℚ)}
  {X : Matrix V V ℚ} {i j : V}
  {Q : Submodule ℚ (H →ₗ[ℚ] H →ₗ[ℚ] ℚ)}

theorem branch_tangent (h : G.IsSRGWith 99 14 1 2) (w : H ≤ eigenspaceF G)
    (d : finrank ℚ H = 5)
    (p : ∀ X ∈ R, X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ i j, G.Adj i j → X i j = 0) ∧
        ∀ j, X.col j ∈ H)
    (e : Q = R.map (branchRestrict H)) (q : finrank ℚ Q = 3) (i : V)
    (z : faceColumn H i ≠ 0) : finrank ℚ (branchTangent Q (faceColumn H i)) ≤ 3 := by
  let f : (H →ₗ[ℚ] H →ₗ[ℚ] ℚ) →ₗ[ℚ] Dual ℚ H := LinearMap.applyₗ (faceColumn H i)
  let A := R ⊓ LinearMap.ker (pairCutColumn i)
  let U := H ⊓ LinearMap.ker (LinearMap.proj i)
  have l : Q ⊓ LinearMap.ker f ≤ A.map (branchRestrict H) := by
    rw [e]
    rintro _ ⟨⟨X,m,rfl⟩,k⟩
    refine ⟨X,⟨m,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    funext j
    have eq := LinearMap.congr_fun (LinearMap.mem_ker.mp k) (faceColumn H j)
    change branchRead H (branchRestrict H X) i j = 0 at eq
    rw [branch_read (p X m).1 (p X m).2.2.2,(p X m).1.apply j i] at eq
    exact eq
  have b := negative_column_bound h U (le_trans inf_le_left w) A (by
    intro X y
    obtain ⟨s,a,b,c⟩ := p X y.1
    refine ⟨s,a,b,fun j => ⟨c j,?_⟩⟩
    change X i j = 0
    rw [s.apply j i]
    exact congrFun (show pairCutColumn i X = 0 from y.2) j)
  obtain ⟨x,hx,n⟩ := branch_face_ne.mp z
  have a : U < H := lt_of_le_not_ge inf_le_left (fun g => n (g hx).2)
  have u := Submodule.finrank_lt_finrank_of_lt a
  have r := Nat.choose_le_choose 2 (show finrank ℚ U - 2 ≤ 2 by omega)
  rw [Nat.choose_self] at r
  have t := branch_tangent_rank Q (faceColumn H i)
  rw [q,d] at t
  change _ + 3 = 5 + finrank ℚ ↥(Q ⊓ LinearMap.ker f) at t
  have y := (Submodule.finrank_mono l).trans (Submodule.finrank_map_le _ _)
  omega

omit [DecidableRel G.Adj] in
theorem line_size
    (p : ∀ X ∈ R, X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ i j, G.Adj i j → X i j = 0) ∧
        ∀ j, X.col j ∈ H)
    (e : Q = R.map (branchRestrict H)) :
    finrank ℚ Q = finrank ℚ R := by
  subst Q
  let Q := R.map (branchRestrict H)
  have e : R ≤ Q.map (branchRead H) := fun X m =>
    ⟨_,⟨X,m,rfl⟩,branch_read (p X m).1 (p X m).2.2.2⟩
  have a := (Submodule.finrank_mono e).trans (Submodule.finrank_map_le _ _)
  have b : finrank ℚ Q ≤ finrank ℚ R := Submodule.finrank_map_le _ _
  exact le_antisymm b a

theorem line_geometry (h : G.IsSRGWith 99 14 1 2) (w : H ≤ eigenspaceF G)
    (d : 5 ≤ finrank ℚ H)
    (p : ∀ X ∈ R, X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ i j, G.Adj i j → X i j = 0) ∧
        ∀ j, X.col j ∈ H)
    (e : Q = R.map (branchRestrict H))
    (tan : ∀ i, faceColumn H i ≠ 0 → finrank ℚ (branchTangent Q (faceColumn H i)) ≤ 3) :
    LineSpace (faceColumn H) Q ∧
      ∀ B ∈ Q, ∀ i j, G.Adj i j → B (faceColumn H i) (faceColumn H j) = 0 := by
  subst Q
  let Q := R.map (branchRestrict H)
  have sm : ∀ B ∈ Q, ∀ x y, B x y = B y x := by
    rintro _ ⟨X,m,rfl⟩
    exact branch_restrict_symm (p X m).1
  have edge : ∀ B ∈ Q, ∀ i j, G.Adj i j → B (faceColumn H i) (faceColumn H j) = 0 := by
    rintro _ ⟨X,m,rfl⟩ i j a
    change branchRead H (branchRestrict H X) i j = 0
    rw [branch_read (p X m).1 (p X m).2.2.2]
    exact (p X m).2.2.1 i j a
  refine ⟨⟨d,sm,?_,tan,?_⟩,edge⟩
  · rintro _ ⟨X,m,rfl⟩ i
    change branchRead H (branchRestrict H X) i i = 0
    rw [branch_read (p X m).1 (p X m).2.2.2]
    exact (p X m).2.1 i
  rintro T t ⟨i,z,m⟩ n
  let P (j : V) := faceColumn H j ∈ T
  have step : ∀ a b, columnActive H a → columnActive H b → G.Adj a b → P a → P b := by
    intro a b ca _ adj u
    have l : T ≤ branchTangent Q (faceColumn H a) :=
      fun _ y B q => branch_polar (sm B q) (n B q) u y
    have eq := Submodule.eq_of_le_of_finrank_le l (by rw [t]; exact tan a (branch_face_ne.mpr ca))
    unfold P
    rw [eq]
    exact fun B q => edge B q a b adj
  have e : T = ⊤ := by
    refine branch_full H T fun j => ?_
    by_cases v : faceColumn H j = 0
    · rw [v]; exact T.zero_mem
    exact negative_component h w P (branch_face_ne.mp z) (branch_face_ne.mp v) step m
  rw [e,finrank_top] at t
  omega

theorem branch_geometry (h : G.IsSRGWith 99 14 1 2) (w : H ≤ eigenspaceF G)
    (d : finrank ℚ H = 5)
    (p : ∀ X ∈ R, X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ i j, G.Adj i j → X i j = 0) ∧
        ∀ j, X.col j ∈ H)
    (r : finrank ℚ R = 3) :
    ∃ Q : Submodule ℚ (H →ₗ[ℚ] H →ₗ[ℚ] ℚ), BranchSpace (faceColumn H) Q ∧
      ∀ B ∈ Q, ∀ i j, G.Adj i j → B (faceColumn H i) (faceColumn H j) = 0 := by
  let Q := R.map (branchRestrict H)
  have size : finrank ℚ Q = 3 := (line_size p rfl).trans r
  obtain ⟨s,a⟩ := line_geometry h w d.ge p (Q := Q) rfl (branch_tangent h w d p rfl size)
  refine ⟨Q,⟨d,size,s.symm,?_,s.zero,s.tangent,s.plane⟩,a⟩
  rintro _ ⟨X,m,rfl⟩
  exact branch_radical h w d (p X m)

end Conway99.Correspondence
