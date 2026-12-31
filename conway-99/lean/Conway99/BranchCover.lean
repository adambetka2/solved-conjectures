module

public import Conway99.BranchProjection
public import Conway99.BranchModel

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module Finset TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {H : Submodule ℚ (V → ℚ)} {Q : Submodule ℚ (H →ₗ[ℚ] H →ₗ[ℚ] ℚ)}

local notation "v" => faceColumn H

theorem line_cover (h : G.IsSRGWith 99 14 1 2) (w : H ≤ eigenspaceF G)
    (s : LineSpace v Q)
    (edge : ∀ B ∈ Q, ∀ i j, G.Adj i j → B (v i) (v j) = 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ (L : Fin n → Submodule ℚ H) (Γ : _root_.SimpleGraph (Fin n)),
      BranchLines v Q L Γ ∧ (∀ a, Submodule.span ℚ {x | ∃ i, v i = x ∧ v i ∈ L a} = L a) ∧
      (∀ i j, i = j ∨ G.Adj i j → ∃ a, v i ∈ L a ∧ v j ∈ L a) := by
  classical
  let P (i : V) := Submodule.span ℚ {v i}
  have pm (i : V) : v i ∈ P i := Submodule.subset_span (by simp)
  have pl (i : V) (T : Submodule ℚ H) : P i ≤ T ↔ v i ∈ T :=
    Submodule.span_singleton_le_iff_mem _ _
  let lines := (univ.filter (fun ij : V × V => G.Adj ij.1 ij.2 ∧ v ij.1 ≠ 0 ∧ v ij.2 ∉ P ij.1)).image
    (fun ij => P ij.1 ⊔ P ij.2)
  let n := Fintype.card ↥lines
  let f : Fin n ≃ ↥lines := (Fintype.equivFin ↥lines).symm
  let L (a : Fin n) := (f a).val
  have rep (a : Fin n) :
      ∃ i j, G.Adj i j ∧ v i ≠ 0 ∧ v j ∉ P i ∧ P i ⊔ P j = L a := by
    obtain ⟨⟨i,j⟩,m,e⟩ := mem_image.mp (f a).property
    obtain ⟨d,x,y⟩ := (mem_filter.mp m).2
    exact ⟨i,j,d,x,y,e⟩
  have both (i j : V) (e : G.Adj i j) (z : v i ≠ 0) (k : v j ∉ P i) :
      ∃ a, v i ∈ L a ∧ v j ∈ L a := by
    have m : P i ⊔ P j ∈ lines :=
      mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,e,z,k⟩,rfl⟩
    obtain ⟨a,u⟩ := f.surjective ⟨_,m⟩
    refine ⟨a,?_⟩
    rw [show L a = P i ⊔ P j from congrArg Subtype.val u]
    exact ⟨Submodule.mem_sup_left (pm i),Submodule.mem_sup_right (pm j)⟩
  have act (i : V) (z : v i ≠ 0) : ∃ a, v i ∈ L a := by
    by_contra! no
    have step (j k : V) (hj : columnActive H j) (_hk : columnActive H k)
        (e : G.Adj j k) (p : v j ∈ P i) : v k ∈ P i := by
      have u := branch_face_ne.mpr hj
      have eq := Submodule.eq_of_le_of_finrank_le ((pl j (P i)).mpr p)
        ((finrank_span_singleton z).trans (finrank_span_singleton u).symm).le
      rw [← eq]
      by_contra nk
      obtain ⟨a,m,_⟩ := both j k e u nk
      exact no a ((eq.ge.trans ((pl j _).mpr m)) (pm i))
    have top := branch_full H (P i) (fun j => by
      by_cases y : v j = 0
      · rw [y]; exact Submodule.zero_mem _
      exact negative_component h w (fun k => v k ∈ P i) (branch_face_ne.mp z)
        (branch_face_ne.mp y) step (pm i))
    have one : finrank ℚ (P i) = 1 := finrank_span_singleton z
    rw [top,finrank_top] at one
    have := s.wide
    omega
  obtain ⟨u,nz⟩ : ∃ i, v i ≠ 0 := by
    by_contra! no
    have t := branch_full H ⊥ (fun i => by rw [no]; exact Submodule.zero_mem _)
    have d := congrArg (fun T : Submodule ℚ H => finrank ℚ T) t
    rw [finrank_bot,finrank_top] at d
    have := s.wide
    omega
  obtain ⟨a,_⟩ := act u nz
  have cover (i : V) : ∃ b, v i ∈ L b := by
    by_cases z : v i = 0
    · exact ⟨a,by rw [z]; exact Submodule.zero_mem _⟩
    exact act i z
  let Γ : _root_.SimpleGraph (Fin n) :=
    { Adj := fun b c => b ≠ c ∧ ∃ i, v i ≠ 0 ∧ v i ∈ L b ∧ v i ∈ L c
      symm := by
        constructor
        rintro b c ⟨bc,i,ni,mb,mc⟩
        exact ⟨bc.symm,i,ni,mc,mb⟩
      loopless := ⟨fun _ e => e.1 rfl⟩ }
  refine ⟨n,Nat.zero_lt_of_lt a.isLt,L,Γ,⟨fun _ _ q => f.injective (Subtype.ext q),?_,?_,
    fun _ _ => Iff.rfl⟩,?_,?_⟩
  · intro b
    obtain ⟨i,j,_,ni,nj,eq⟩ := rep b
    rw [← eq]
    exact branch_expand (finrank_span_singleton ni) nj
  · intro B r b x m
    obtain ⟨i,j,e,_,_,eq⟩ := rep b
    rw [← eq] at m
    obtain ⟨y,yi,z,zj,rfl⟩ := Submodule.mem_sup.mp m
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp yi
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp zj
    simp [map_add,edge B r i j e,edge B r j i e.symm,s.zero B r]
  · intro b
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i,rfl,m⟩
      exact m
    obtain ⟨i,j,_,_,_,eq⟩ := rep b
    rw [← eq]
    exact sup_le ((pl i _).mpr (Submodule.subset_span ⟨i,rfl,Submodule.mem_sup_left (pm i)⟩))
      ((pl j _).mpr (Submodule.subset_span ⟨j,rfl,Submodule.mem_sup_right (pm j)⟩))
  intro i j e
  by_cases z : v i = 0
  · obtain ⟨b,m⟩ := cover j
    exact ⟨b,by rw [z]; exact Submodule.zero_mem _,m⟩
  obtain ⟨b,m⟩ := act i z
  rcases e with rfl|e
  · exact ⟨b,m,m⟩
  by_cases k : v j ∈ P i
  · exact ⟨b,m,(pl i _).mpr m k⟩
  exact both i j e z k

theorem branch_cover (h : G.IsSRGWith 99 14 1 2) (w : H ≤ eigenspaceF G)
    (s : BranchSpace v Q)
    (edge : ∀ B ∈ Q, ∀ i j, G.Adj i j → B (v i) (v j) = 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ (L : Fin n → Submodule ℚ H) (Γ : _root_.SimpleGraph (Fin n)),
      BranchLines v Q L Γ ∧ (∀ a, Submodule.span ℚ {x | ∃ i, v i = x ∧ v i ∈ L a} = L a) ∧
      (∀ i j, i = j ∨ G.Adj i j → ∃ a, v i ∈ L a ∧ v j ∈ L a) := line_cover h w s.toLineSpace edge

end Conway99.Correspondence
