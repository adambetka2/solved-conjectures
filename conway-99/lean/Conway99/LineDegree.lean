module

public import Conway99.BranchPlanes

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module Finset

variable {V W α : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {v : V → W} {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {L : α → Submodule ℚ W} {G : _root_.SimpleGraph α}

theorem line_degree [Fintype α] [DecidableRel G.Adj]
    (s : LineSpace v Q) (l : BranchLines v Q L G)
    (size : finrank ℚ Q = 9) (hd : finrank ℚ W = 7)
    (free : ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj a d → b ≠ c → b ≠ d → c ≠ d →
      5 ≤ finrank ℚ ↥(L a ⊔ L b ⊔ L c ⊔ L d))
    (pair : ∀ i j, v i ≠ 0 → v j ∉ Submodule.span ℚ {v i} →
      finrank ℚ ↥(Q ⊓ LinearMap.ker (LinearMap.applyₗ (R := ℚ) (M₂ := Dual ℚ W) (v i)) ⊓
        LinearMap.ker (LinearMap.applyₗ (R := ℚ) (M₂ := Dual ℚ W) (v j))) ≤ 2) :
    (∀ i, G.degree i ≤ 3) ∧
    (∀ a b, G.degree a = 3 → a ≠ b → (L a ⊓ L b : Submodule ℚ W) ≠ ⊥ → G.Adj a b) := by
  let row : W →ₗ[ℚ] (W →ₗ[ℚ] W →ₗ[ℚ] ℚ) →ₗ[ℚ] Dual ℚ W := LinearMap.applyₗ
  have blocked (a b c d e : α) (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
      (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
      (ae : a ≠ e) (be : b ≠ e) (ce : c ≠ e) (de : d ≠ e)
      (meet : L a ⊓ L e ≠ ⊥) : False := by
    obtain ⟨p,⟨pa,pe⟩,pn⟩ := (Submodule.ne_bot_iff _).mp meet
    let K := Q ⊓ LinearMap.ker (row p)
    have incl (t : α) (m : p ∈ L t) : L t ≤ branchTangent Q p :=
      fun _ h B r => branch_polar (s.symm B r) (l.null B r t) m h
    have low := (branch_sup_gt (l.dim a) (l.dim e) (l.inj.ne ae)).trans_le
      (Submodule.finrank_mono (sup_le (incl a pa) (incl e pe)))
    have rank := branch_tangent_rank Q p
    rw [size,hd] at rank
    change _ + 9 = 7 + finrank ℚ K at rank
    have span {t : α} (at' : G.Adj a t) (te : t ≠ e)
        {i : V} (nz : v i ≠ 0) (ia : v i ∈ L a) (it : v i ∈ L t) :
        L a = Submodule.span ℚ {p} ⊔ Submodule.span ℚ {v i} := by
      have n : v i ∉ Submodule.span ℚ {p} := fun m =>
        te (line_two s l nz ia it (((Submodule.span_singleton_le_iff_mem _ _).mpr pe) m) at'.ne ae)
      exact (branch_extend (finrank_span_singleton pn) ((Submodule.span_singleton_le_iff_mem _ _).mpr pa)
        (l.dim a).le ia n).symm
    obtain ⟨_,i,ni,ia,ib⟩ := (l.adj _ _).mp ab
    obtain ⟨_,j,nj,ja,jc⟩ := (l.adj _ _).mp ac
    have ind : v j ∉ Submodule.span ℚ {v i} := fun m =>
      bc (line_two s l nj ja (((Submodule.span_singleton_le_iff_mem _ _).mpr ib) m) jc ab.ne ac.ne)
    have cap : finrank ℚ ↥(K ⊓ LinearMap.ker (row (v i))) ≤ 2 := by
      refine le_trans (Submodule.finrank_mono ?_) (pair i j ni ind)
      intro B m
      have kill : L a ≤ LinearMap.ker B := by
        rw [span ab be ni ia ib]
        exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr m.1.2)
          ((Submodule.span_singleton_le_iff_mem _ _).mpr m.2)
      exact ⟨⟨m.1.1,m.2⟩,kill ja⟩
    have around {t : α} (at' : G.Adj a t) (te : t ≠ e) :
        L t ≤ branchTangent K (v i) := by
      obtain ⟨_,u,nu,ua,ut⟩ := (l.adj _ _).mp at'
      intro y my B h
      rw [s.symm B h.1]
      have orth : L a ≤ LinearMap.ker (B y) := by
        rw [span at' te nu ua ut]
        refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
          ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
        · change B y p = 0
          rw [s.symm B h.1,show B p = 0 from h.2,LinearMap.zero_apply]
        exact branch_polar (s.symm B h.1) (l.null B h.1 t) my ut
      exact orth ia
    have center : L a ≤ branchTangent K (v i) :=
      fun _ h B r => branch_polar (s.symm B r.1) (l.null B r.1 a) ia h
    have high := (free a b c d ab ac ad bc bd cd).trans (Submodule.finrank_mono
      (sup_le (sup_le (sup_le center (around ab be)) (around ac ce)) (around ad de)))
    have rt := branch_tangent_rank K (v i)
    rw [hd] at rt
    change _ + finrank ℚ K = 7 + finrank ℚ ↥(K ⊓ LinearMap.ker (row (v i))) at rt
    omega
  constructor
  · intro a
    by_contra! no
    obtain ⟨b,hb,c,hc,d,hd',e,he,bc,bd,be,cd,ce,de⟩ :=
      three_lt_card.mp (show 3 < (G.neighborFinset a).card from no)
    have ae := (G.mem_neighborFinset _ _).mp he
    obtain ⟨_,i,ni,ia,ie⟩ := (l.adj _ _).mp ae
    exact blocked a b c d e ((G.mem_neighborFinset _ _).mp hb) ((G.mem_neighborFinset _ _).mp hc)
      ((G.mem_neighborFinset _ _).mp hd') bc bd cd ae.ne be ce de
      ((Submodule.ne_bot_iff _).mpr ⟨v i,⟨ia,ie⟩,ni⟩)
  intro a e da ae meet
  obtain ⟨b,hb,c,hc,d,hd',bc,bd,cd⟩ :=
    two_lt_card.mp (show 2 < (G.neighborFinset a).card by rw [G.card_neighborFinset_eq_degree,da]; decide)
  have ab := (G.mem_neighborFinset _ _).mp hb
  have ac := (G.mem_neighborFinset _ _).mp hc
  have ad := (G.mem_neighborFinset _ _).mp hd'
  by_contra no
  exact blocked a b c d e ab ac ad bc bd cd ae
    (fun h => no (h ▸ ab)) (fun h => no (h ▸ ac)) (fun h => no (h ▸ ad)) meet

end Conway99.Correspondence
