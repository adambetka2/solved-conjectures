module

public import Conway99.LineRestriction
public import Conway99.LineCorners

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module

variable {V W α : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {v : V → W} {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {L : α → Submodule ℚ W} {G : _root_.SimpleGraph α}

private lemma line_meet_three (l : BranchLines v Q L G) {a b : α} (e : G.Adj a b) :
    finrank ℚ ↥(L a ⊔ L b) = 3 := by
  obtain ⟨_,i,z,ha,hb⟩ := (l.adj _ _).mp e
  have pos := Submodule.finrank_mono
    ((Submodule.span_singleton_le_iff_mem (v i) (L a ⊓ L b)).mpr ⟨ha,hb⟩)
  rw [finrank_span_singleton z] at pos
  have low := branch_sup_gt (l.dim a) (l.dim b) (l.inj.ne e.ne)
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (L a) (L b)
  rw [l.dim,l.dim] at sum
  omega

theorem line_tri (s : LineSpace v Q) (l : BranchLines v Q L G)
    (a b c : α) (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False := by
  exact absurd ((line_meet_three l ac).symm.trans (line_corner_wide s l ab bc ac.ne)) (by decide)

theorem line_free (s : LineSpace v Q) (l : BranchLines v Q L G)
    (size : finrank ℚ Q = 9)
    (k4 : ∀ T, (∃ i, L i ≤ T) → finrank ℚ T = 4 → finrank ℚ (lineVanishing Q T) ≤ 7)
    (a b c d : α) (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    5 ≤ finrank ℚ ↥(L a ⊔ L b ⊔ L c ⊔ L d) := by
  let T := L a ⊔ L b ⊔ L c ⊔ L d
  change 5 ≤ finrank ℚ T
  by_contra! h
  have ta : L a ≤ T := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have tb : L b ≤ T := le_sup_right.trans (le_sup_left.trans le_sup_left)
  have tc : L c ≤ T := le_sup_right.trans le_sup_left
  have td : L d ≤ T := le_sup_right
  have wide {u w : α} (au : G.Adj a u) (aw : G.Adj a w) (uw : u ≠ w)
      (tu : L u ≤ T) (tw : L w ≤ T) : L u ⊔ L w = T :=
    Submodule.eq_of_le_of_finrank_le (sup_le tu tw)
      (by rw [line_corner_wide s l au.symm aw uw]; omega)
  have cover := wide ab ad bd tb td
  have dt : finrank ℚ T = 4 := cover ▸ line_corner_wide s l ab.symm ad bd
  have outside {u w : α} (au : G.Adj a u) (aw : G.Adj a w) (uw : u ≠ w) :
      ¬ L w ≤ L a ⊔ L u := by
    intro m
    have le := Submodule.finrank_mono (sup_le (show L u ≤ L a ⊔ L u from le_sup_right) m)
    rw [line_corner_wide s l au.symm aw uw,line_meet_three l au] at le
    omega
  have ne : L a ⊔ L b ≠ L a ⊔ L c := fun eq => outside ab ac bc (le_sup_right.trans eq.ge)
  obtain ⟨x,xd,xb,xc⟩ := branch_outside (outside ab ad bd) (outside ac ad cd)
  obtain ⟨_,p,zp,pa,pd⟩ := (l.adj _ _).mp ad
  obtain ⟨_,q,zq,qa,qb⟩ := (l.adj _ _).mp ab
  obtain ⟨y,yb,yq⟩ : ∃ y ∈ L b, y ∉ Submodule.span ℚ {v q} := by
    by_contra! sub
    have le := Submodule.finrank_mono (show L b ≤ Submodule.span ℚ {v q} from sub)
    rw [l.dim,finrank_span_singleton zq] at le
    omega
  have span : L b = lineSide (v q) y :=
    (branch_extend (finrank_span_singleton zq) ((Submodule.span_singleton_le_iff_mem _ _).mpr qb)
      (l.dim b).le yb yq).symm
  have det : ∀ B ∈ Q, lineChord (v p) y B = 0 → ∀ w ∈ T, B w w = 0 := by
    intro B m zero
    have sym := s.symm B m
    have rad : T ≤ LinearMap.ker (B (v p)) := by
      rw [← cover]
      exact sup_le (span.le.trans (lineSide_le (branch_polar sym (l.null B m a) pa qa) zero))
        (fun _ n => branch_polar sym (l.null B m d) pd n)
    have vanish {u : α} (au : G.Adj a u) (ud : u ≠ d) (tu : L u ≤ T) :
        ∀ w ∈ L a ⊔ L u, B w w = 0 := by
      have out : v p ∉ L u := fun pu => ud (line_two s l zp pa pu pd au.ne ad.ne)
      have join := branch_extend (l.dim u) le_sup_right (line_meet_three l au).le
        (Submodule.mem_sup_left pa) out
      intro w mw
      rw [← join] at mw
      obtain ⟨t,mt,r,mr,rfl⟩ := Submodule.mem_sup.mp mw
      obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp mr
      have pt : B (v p) t = 0 := rad (tu mt)
      simp [map_add,l.null B m u t mt,pt,sym t (v p),l.null B m d (v p) pd]
    exact branch_hyperplanes sym (line_meet_three l ab) (line_meet_three l ac) ne dt.le
      (sup_le ta tb) (sup_le ta tc) (vanish ab bd tb) (vanish ac cd tc)
      (td xd) xb xc (l.null B m d x xd)
  have rank := line_read_bound (line_vanish_mem (Q := Q)) s.symm size _ det
  have cap := k4 T ⟨a,ta⟩ dt
  have one := (Q.map (lineChord (v p) y)).finrank_le
  rw [finrank_self] at one
  omega

end Conway99.Correspondence
