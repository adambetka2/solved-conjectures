module

public import Conway99.BranchCover
public import Conway99.BranchCycles
public import Conway99.BranchSections
public import Conway99.BranchTangent

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S T E F : Finset V}

local notation "modes" => siteModes (eigenspaceF G)

theorem branch_five (h : G.IsSRGWith 99 14 1 2) (d : finrank ℚ (modes S) = 5) :
    finrank ℚ (outerRemainder G S) ≤ 2 := by
  classical
  by_contra! no
  have b := outer_remainder_bound h S
  rw [d,show (5 - 2 : ℕ).choose 2 = 3 by decide] at b
  have w : modes S ≤ eigenspaceF G := fun _ p => p.1
  obtain ⟨Q,s,e⟩ := branch_geometry h w d (R := outerRemainder G S) (fun _ q => q) (by omega)
  obtain ⟨n,np,L,Γ,l,sp,cover⟩ := branch_cover h w s e
  let : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  obtain ⟨lo,hm,hp⟩ := branch_sections h (S := S) rfl s l sp cover
  exact branch_cycle_false s l (branch_degree s l) lo hm hp (branch_color s l)

lemma branch_delete (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (l : S ⊆ outerPoints G T) (n : outerRemainder G S ≠ ⊥) :
    ∃ i, finrank ℚ (modes (S.erase i)) + 1 = finrank ℚ (modes S) ∧
      finrank ℚ (outerRemainder G S) + 3 + (if 8 ≤ finrank ℚ (modes S) then 1 else 0) ≤
        finrank ℚ (outerRemainder G (S.erase i)) + finrank ℚ (modes S) := by
  let H := modes S
  let R := outerRemainder G S
  have w : H ≤ eigenspaceF G := fun _ q => q.1
  obtain ⟨i,m,c⟩ : ∃ i, columnActive H i ∧ finrank ℚ (R.map (pairCutColumn i)) + 3 +
      (if 8 ≤ finrank ℚ H then 1 else 0) ≤ finrank ℚ H := by
    by_cases b : 8 ≤ finrank ℚ H
    · simp only [ite_eq_left b]
      by_contra! no
      have u : activeSites H ⊆ outerPoints G T := by
        intro j mj
        obtain ⟨f,p,z⟩ := active_sites_mem.mp mj
        exact l (by by_contra x; exact z (p.2 j x))
      refine frame_obstruction h t w u b ?_
      intro i m
      refine ⟨R.map (pairCutColumn i),?_,by have := no i (active_sites_mem.mp m); omega,?_⟩
      · rintro _ ⟨X,hX,rfl⟩
        exact hX.2.2.2 i
      rintro _ ⟨X,hX,rfl⟩
      exact ⟨hX.2.1 i,fun j e => hX.2.2.1 j i e.symm⟩
    simp only [ite_eq_right b,add_zero]
    exact negative_pivot h w (S := R) (fun _ q => q) n
  have e : modes (S.erase i) = H ⊓ LinearMap.ker (LinearMap.proj i) := by
    ext x
    exact ⟨fun p => ⟨⟨p.1,fun j g => p.2 j (fun a => g (mem_erase.mp a).2)⟩,
      p.2 i (notMem_erase i S)⟩,fun p => ⟨p.1.1,fun j g => by
        by_cases k : j = i
        · subst j; exact p.2
        exact p.1.2 j (fun a => g (mem_erase.mpr ⟨k,a⟩))⟩⟩
  refine ⟨i,?_,?_⟩
  · obtain ⟨f,hf,fi⟩ := m
    have g : H ⊓ LinearMap.ker (LinearMap.proj i) < H :=
      lt_of_le_not_ge inf_le_left (fun q => fi (q hf).2)
    have a := Submodule.finrank_lt_finrank_of_lt g
    have u := restrict_rank H (LinearMap.proj i)
    have v := (H.map (LinearMap.proj i)).finrank_le
    rw [Module.finrank_self] at v
    rw [e]
    change _ + 1 = finrank ℚ H
    omega
  have a : R ⊓ LinearMap.ker (pairCutColumn i) ≤ outerRemainder G (S.erase i) := by
    intro X y
    obtain ⟨s,u,v,f⟩ := y.1
    refine ⟨s,u,v,fun j => ?_⟩
    rw [e]
    refine ⟨f j,?_⟩
    change X i j = 0
    rw [s.apply j i]
    exact congrFun (show pairCutColumn i X = 0 from y.2) j
  have u := Submodule.finrank_mono a
  have r := restrict_rank R (pairCutColumn i)
  unfold R H at *
  omega

theorem branch_saving (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (l : S ⊆ outerPoints G T) (k : 5 ≤ finrank ℚ (modes S)) :
    let d := finrank ℚ (modes S)
    finrank ℚ (outerRemainder G S) + (d - 7) + 1 ≤ (d - 2).choose 2 := by
  dsimp only
  induction hd : finrank ℚ (modes S) using Nat.strong_induction_on generalizing S with
  | ind d ih =>
    by_cases b : d = 5
    · have a := branch_five h (hd.trans b)
      rw [b,show (5 - 2 : ℕ).choose 2 = 3 by decide]
      omega
    by_cases n : outerRemainder G S = ⊥
    · rw [n,finrank_bot,Nat.choose_two_right]
      have a := Nat.mul_le_mul_right (d-3) (show 2 ≤ d-2 by omega)
      rw [show d-2-1 = d-3 by omega]
      omega
    obtain ⟨i,e,c⟩ := branch_delete h t l n
    have a := ih (d-1) (by omega) ((erase_subset i S).trans l) (by omega) (by omega)
    rw [show d-2 = (d-3).succ by omega,Nat.choose_succ_succ,Nat.choose_one_right]
    rw [show d-1-2 = d-3 by omega] at a
    change _ ≤ d-3 + (d-3).choose 2
    split at c <;> omega

end Conway99.Correspondence
