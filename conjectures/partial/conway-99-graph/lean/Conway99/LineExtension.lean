module

public import Conway99.LineRestriction

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module Finset TriangleForest

variable {V W α : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {v : V → W} {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {L : α → Submodule ℚ W} {Γ : _root_.SimpleGraph α}

lemma line_grow (s : LineSpace v Q) {T : Submodule ℚ W} {i j : V}
    (m : v i ∈ T) (n : v i ≠ 0) (z : ∀ B ∈ Q, B (v j) (v i) = 0) :
    finrank ℚ (lineVanishing Q T) + 1 ≤ finrank ℚ T +
      finrank ℚ (lineVanishing Q (T ⊔ Submodule.span ℚ {v j})) := by
  let f : (W →ₗ[ℚ] W →ₗ[ℚ] ℚ) →ₗ[ℚ] Dual ℚ T :=
    T.dualRestrict.comp (LinearMap.applyₗ (v j))
  let p : T := ⟨v i,m⟩
  let U := Submodule.span ℚ {p}
  have pd : finrank ℚ U = 1 := finrank_span_singleton
    (show p ≠ 0 from fun e => n (congrArg Subtype.val e))
  have a : (lineVanishing Q T).map f ≤ U.dualAnnihilator := by
    rintro _ ⟨B,h,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr
      (show U ≤ LinearMap.ker (f B) from (Submodule.span_singleton_le_iff_mem _ _).mpr (z B h.1))
  have b : lineVanishing Q T ⊓ LinearMap.ker f ≤ lineVanishing Q (T ⊔ Submodule.span ℚ {v j}) := by
    intro B h
    have e (y : W) (p : y ∈ T) : B (v j) y = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp h.2) (⟨y,p⟩ : T)
    have c : T ⊔ Submodule.span ℚ {v j} ≤ LinearMap.ker (B (v j)) :=
      sup_le e ((Submodule.span_singleton_le_iff_mem _ _).mpr (s.zero B h.1.1 j))
    refine ⟨h.1.1,fun x hx =>
      show T ⊔ Submodule.span ℚ {v j} ≤ LinearMap.ker (B x) from
        sup_le (fun y hy => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)⟩
    · have r : T ⊔ Submodule.span ℚ {v j} ≤ LinearMap.ker (B y) := sup_le (h.1.2 y hy)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ((s.symm B h.1.1 y _).trans (e y hy)))
      exact (s.symm B h.1.1 x y).trans (r hx)
    exact (s.symm B h.1.1 x _).trans (c hx)
  have r := restrict_rank (lineVanishing Q T) f
  have t := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [pd] at t
  have i' := (Nat.add_le_add_left (Submodule.finrank_mono a) 1).trans t.le
  have b' := Submodule.finrank_mono b
  omega

variable [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {H : Submodule ℚ (V → ℚ)} {P : Submodule ℚ (H →ₗ[ℚ] H →ₗ[ℚ] ℚ)}

local notation "u" => faceColumn H

lemma line_exit (h : G.IsSRGWith 99 14 1 2) (w : H ≤ eigenspaceF G)
    (s : LineSpace u P) (edge : ∀ B ∈ P, ∀ i j, G.Adj i j → B (u i) (u j) = 0)
    (T : Submodule ℚ H) (dt : finrank ℚ T < finrank ℚ H)
    (hit : ∃ i, u i ≠ 0 ∧ u i ∈ T) :
    ∃ U : Submodule ℚ H, T ≤ U ∧ finrank ℚ U = finrank ℚ T + 1 ∧
      finrank ℚ (lineVanishing P T) + 1 ≤ finrank ℚ T + finrank ℚ (lineVanishing P U) := by
  obtain ⟨i,ni,mi⟩ := hit
  have ext : ∃ j k, u j ≠ 0 ∧ u j ∈ T ∧ u k ∉ T ∧ G.Adj j k := by
    by_contra! no
    have e : T = ⊤ := by
      refine branch_full H T fun j => ?_
      by_cases n : u j = 0
      · rw [n]; exact T.zero_mem
      refine negative_component h w (fun k => u k ∈ T) (branch_face_ne.mp ni)
        (branch_face_ne.mp n) ?_ mi
      intro a b ca _ adj m
      by_contra nb
      exact no a b (branch_face_ne.mpr ca) m nb adj
    rw [e,finrank_top] at dt
    exact lt_irrefl _ dt
  obtain ⟨j,k,nj,mj,nk,jk⟩ := ext
  exact ⟨_,le_sup_left,Submodule.finrank_sup_span_singleton nk,
    line_grow s mj nj (j := k) (fun B m => edge B m k j jk.symm)⟩

lemma line_restrictions [Fintype α] [DecidableRel Γ.Adj] (h : G.IsSRGWith 99 14 1 2) (w : H ≤ eigenspaceF G)
    (s : LineSpace u P) (edge : ∀ B ∈ P, ∀ i j, G.Adj i j → B (u i) (u j) = 0)
    (hd : finrank ℚ H = 7)
    (rad : ∀ B ∈ P, B ≠ 0 → finrank ℚ (LinearMap.ker B) + 4 ≤ finrank ℚ H)
    {M : α → Submodule ℚ H} (l : BranchLines u P M Γ)
    (lo : ∀ a, 2 ≤ Γ.degree a) :
    (∀ T, (∃ i, M i ≤ T) → finrank ℚ T = 4 → finrank ℚ (lineVanishing P T) ≤ 7) ∧
    (∀ T, (∃ i, M i ≤ T) → finrank ℚ T = 5 → finrank ℚ (lineVanishing P T) ≤ 4) := by
  have step (T : Submodule ℚ H) (hit : ∃ i, M i ≤ T) (small : finrank ℚ T < 7) :=
    line_exit h w s edge T (small.trans_eq hd.symm) (by
      obtain ⟨a,m⟩ := hit
      obtain ⟨b,bm⟩ := Finset.card_pos.mp (show 0 < (Γ.neighborFinset a).card by
        exact lt_of_lt_of_le (by decide : 0 < 2) (lo a))
      obtain ⟨_,i,n,r,_⟩ := (l.adj a b).mp ((Γ.mem_neighborFinset _ _).mp bm)
      exact ⟨i,n,m r⟩)
  have five (T : Submodule ℚ H) (hit : ∃ i, M i ≤ T) (dt : finrank ℚ T = 5) :
      finrank ℚ (lineVanishing P T) ≤ 4 := by
    obtain ⟨U,_,du,b⟩ := step T hit (by omega)
    rw [line_vanish_six hd rad U (by omega)] at b
    omega
  refine ⟨?_,five⟩
  intro T hit dt
  obtain ⟨U,tu,du,b⟩ := step T hit (by omega)
  obtain ⟨a,ma⟩ := hit
  have y := five U ⟨a,ma.trans tu⟩ (by omega)
  omega

end Conway99.Correspondence
