module

public import Conway99.BranchGirth
public import Conway99.BranchPlanes

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module Finset

variable {V W α : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {v : V → W} {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {L : α → Submodule ℚ W} {G : _root_.SimpleGraph α}

theorem branch_cycle_false [Fintype α] [DecidableEq α] [Nonempty α] [DecidableRel G.Adj]
    (s : BranchSpace v Q) (l : BranchLines v Q L G)
    (d : ∀ i, G.degree i ≤ 3) (lo : 2 * Fintype.card α ≤ 5 + G.edgeFinset.card)
    (hmin : ∀ i, 2 ≤ G.degree i)
    (hpair : ∀ i j, G.Adj i j → G.degree i = 2 → G.degree j = 2 → False)
    (col : ∀ a b, G.Adj a b → ∃ f : α → Bool,
      ∀ k m, k ≠ a → k ≠ b → m ≠ a → m ≠ b →
        (G.Adj k m ∨ (k ≠ m ∧ G.Adj a k ∧ G.Adj a m)) → f k ≠ f m) : False := by
  have meet {a b : α} (e : G.Adj a b) :
      finrank ℚ (L a ⊓ L b : Submodule ℚ W) = 1 ∧
        finrank ℚ (L a ⊔ L b : Submodule ℚ W) = 3 := by
    obtain ⟨_,i,ni,ai,bi⟩ := (l.adj _ _).mp e
    have pos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr
      (show L a ⊓ L b ≠ ⊥ from (Submodule.ne_bot_iff _).mpr ⟨v i,⟨ai,bi⟩,ni⟩))
    rw [finrank_bot] at pos
    have low := branch_sup_gt (l.dim a) (l.dim b) (l.inj.ne e.ne)
    have sum := Submodule.finrank_sup_add_finrank_inf_eq (L a) (L b)
    rw [l.dim,l.dim] at sum
    omega
  have tri (a b c : α) (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False := by
    obtain ⟨_,i,ni,bi,ci⟩ := (l.adj _ _).mp bc
    have na : v i ∉ L a := fun ai => bc.ne (branch_two s l ni ai bi ci ab.ne ac.ne)
    have span := branch_extend (meet ac).1 inf_le_right (l.dim c).le ci
      (show v i ∉ L a ⊓ L c from fun m => na m.1)
    refine branch_planar s l ab.ne ac.ne bc.ne (meet ab).2.le
      ⟨i,ni,Submodule.mem_sup_right bi⟩ le_sup_left le_sup_right ?_
    rw [← span]
    exact sup_le (inf_le_left.trans le_sup_left)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_sup_right bi))
  have square (a b c e : α) (ab : a ≠ b) (ce : c ≠ e)
      (ac : G.Adj a c) (bc : G.Adj b c) (ae : G.Adj a e) (be : G.Adj b e)
      (da : 2 < G.degree a) : False := by
    obtain ⟨x,ax,avoid⟩ := exists_mem_notMem_of_card_lt_card
      (show ({c,e} : Finset α).card < (G.neighborFinset a).card by rw [card_pair ce]; exact da)
    simp only [mem_insert,mem_singleton,not_or] at avoid
    have edge := (G.mem_neighborFinset _ _).mp ax
    have bx : b ≠ x := fun t => tri a b c (t.symm ▸ edge) ac bc
    obtain ⟨f,ok⟩ := col a x edge
    have neg := ok c e ac.ne.symm (Ne.symm avoid.1) ae.ne.symm (Ne.symm avoid.2) (Or.inr ⟨ce,ac,ae⟩)
    have cf := ok c b ac.ne.symm (Ne.symm avoid.1) ab.symm bx (Or.inl bc.symm)
    have ef := ok e b ae.ne.symm (Ne.symm avoid.2) ab.symm bx (Or.inl be.symm)
    exact neg ((Bool.eq_not_of_ne cf).trans (Bool.eq_not_of_ne ef).symm)
  refine branch_girth_false G d lo hmin hpair tri ?_ ?_
  · intro a b c e ab ac bc ae be
    by_contra ce
    have ra := square a b c e ab ce ac bc ae be
    have rc := square c e a b ce ab ac.symm ae.symm bc.symm be.symm
    exact hpair a c ac (le_antisymm (le_of_not_gt ra) (hmin a))
      (le_antisymm (le_of_not_gt rc) (hmin c))
  intro a b ab
  obtain ⟨f,ok⟩ := col a b ab
  exact ⟨f,fun k m ka kb ma mb km => ok k m ka kb ma mb (Or.inl km)⟩

end Conway99.Correspondence
