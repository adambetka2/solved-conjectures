module

public import Conway99.LineProducts
public import Conway99.LineEdges

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module Finset

variable {V W α : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {v : V → W} {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {L : α → Submodule ℚ W} {G : _root_.SimpleGraph α}
  {K : Submodule ℚ W → Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {a b c : α} {i j : V} {x y : W} {T : Submodule ℚ W}

omit [Module.Finite ℚ W] in
lemma lineSide_le (p : x ∈ T) (q : y ∈ T) : lineSide x y ≤ T :=
  sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr p)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr q)

lemma line_corner_side (s : LineSpace v Q) (l : BranchLines v Q L G)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (zi : v i ≠ 0) (zj : v j ≠ 0)
    (ia : v i ∈ L a) (ib : v i ∈ L b) (jb : v j ∈ L b) (jc : v j ∈ L c) :
    L b = lineSide (v i) (v j) := by
  have n : v j ∉ Submodule.span ℚ {v i} := by
    intro m
    have h := (Submodule.span_singleton_le_iff_mem _ _).mpr ia m
    exact ac (line_two s l zj jb h jc ab.symm bc)
  exact branch_extend (finrank_span_singleton zi) ((Submodule.span_singleton_le_iff_mem _ _).mpr ib)
    (l.dim b).le jb n |>.symm

lemma line_corner_wide (s : LineSpace v Q) (l : BranchLines v Q L G)
    (ab : G.Adj a b) (bc : G.Adj b c) (ac : a ≠ c) :
    finrank ℚ ↥(L a ⊔ L c) = 4 := by
  have r := Submodule.finrank_sup_add_finrank_inf_eq (L a) (L c)
  rw [l.dim,l.dim] at r
  by_contra! no
  obtain ⟨_,i,zi,ia,ib⟩ := (l.adj _ _).mp ab
  obtain ⟨_,j,zj,jb,jc⟩ := (l.adj _ _).mp bc
  have e := line_corner_side s l ab.ne bc.ne ac zi zj ia ib jb jc
  exact line_planar s l ab.ne ac bc.ne (by omega : finrank ℚ ↥(L a ⊔ L c) ≤ 3)
    ⟨i,zi,Submodule.mem_sup_left ia⟩ le_sup_left
    (e.le.trans (lineSide_le (Submodule.mem_sup_left ia) (Submodule.mem_sup_right jc))) le_sup_right

lemma line_corner_away (d : finrank ℚ T = 2) (z : x ≠ 0)
    (w : finrank ℚ ↥(T ⊔ lineSide x y) = 4) : y ∉ T ⊔ Submodule.span ℚ {x} := by
  intro m
  have l : T ⊔ lineSide x y ≤ T ⊔ Submodule.span ℚ {x} :=
    sup_le le_sup_left (lineSide_le (Submodule.mem_sup_right (Submodule.subset_span (by simp))) m)
  have f := Submodule.finrank_mono l
  have r := Submodule.finrank_sup_add_finrank_inf_eq T (Submodule.span ℚ {x})
  rw [d,finrank_span_singleton z] at r
  omega

variable (s : LineSpace v Q) (l : BranchLines v Q L G) (size : finrank ℚ Q = 9)
  [Fintype α] [DecidableEq α] [DecidableRel G.Adj]
  (hd : finrank ℚ W = 7) (budget : LineSectionBound L G) (deg : ∀ i, G.degree i ≤ 3)
  (quad : ∀ i j k l, i ≠ j → G.Adj i k → G.Adj j k → G.Adj i l → G.Adj j l → k = l)
  (hidden : ∀ i j, G.degree i = 3 → i ≠ j → (L i ⊓ L j : Submodule ℚ W) ≠ ⊥ → G.Adj i j)
  (km : ∀ T B, B ∈ K T ↔ B ∈ Q ∧ ∀ x ∈ T, ∀ y ∈ T, B x y = 0)
  (k4 : ∀ T, (∃ i, L i ≤ T) → finrank ℚ T = 4 → finrank ℚ (K T) ≤ 7)
  (k5 : ∀ T, (∃ i, L i ≤ T) → finrank ℚ T = 5 → finrank ℚ (K T) ≤ 4)
  (k6 : ∀ T, (∃ i, L i ≤ T) → finrank ℚ T = 6 → finrank ℚ (K T) = 0)

omit [Module.Finite ℚ W] [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
include l in
lemma line_corner_null (r : L a = lineSide x y) : ∀ B ∈ Q, ∀ u ∈ lineSide x y, B u u = 0 :=
  fun B h => r ▸ l.null B h a

omit [Fintype α] [DecidableRel G.Adj] in
include s l size km k4 k5 in
theorem line_corners_five (a b c d e : α) (nd : [a,b,c,d,e].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a) :
    ∃ T : Submodule ℚ W, finrank ℚ T = 5 ∧
      (∀ i ∈ ({a,b,c,d,e} : Finset α), L i ≤ T) ∧ finrank ℚ (K T) = 4 ∧
      ∀ x ∈ T, (∀ B ∈ Q, B x x = 0) → ∃ i ∈ ({a,b,c,d,e} : Finset α), x ∈ L i := by
  obtain ⟨_,p,zp,pe,pa⟩ := (l.adj _ _).mp ea
  obtain ⟨_,q,zq,qa,qb⟩ := (l.adj _ _).mp ab
  obtain ⟨_,r,zr,rb,rc⟩ := (l.adj _ _).mp bc
  obtain ⟨_,t,zt,tc,td⟩ := (l.adj _ _).mp cd
  obtain ⟨_,u,zu,ud,ue⟩ := (l.adj _ _).mp de
  simp at nd
  have sa := line_corner_side s l ea.ne ab.ne (by grind) zp zq pe pa qa qb
  have sb := line_corner_side s l ab.ne bc.ne (by grind) zq zr qa qb rb rc
  have sc := line_corner_side s l bc.ne cd.ne (by grind) zr zt rb rc tc td
  have sd := line_corner_side s l cd.ne de.ne (by grind) zt zu tc td ud ue
  have se := line_corner_side s l de.ne ea.ne (by grind) zu zp ud ue pe pa
  have four := line_corner_wide s l ab bc (by grind)
  have bd := line_corner_wide s l bc cd (by grind)
  have ad := line_corner_wide s l ea.symm de.symm (by grind)
  rw [sa,sc] at four
  rw [sd] at bd ad
  have out := line_corner_away (l.dim b) zt bd
  have far := line_corner_away (l.dim a) zt ad
  rw [sb] at out
  rw [sa] at far
  obtain ⟨dim,k,cover⟩ := line_pentagon km s.symm size
    (fun T m => k4 T ⟨a,sa.le.trans m⟩) (fun T m => k5 T ⟨a,sa.le.trans m⟩)
    four out far (line_corner_null l sa) (line_corner_null l sb) (line_corner_null l sc)
    (line_corner_null l sd) (line_corner_null l se)
  let T := lineFive (v p) (v q) (v r) (v t) (v u)
  refine ⟨T,dim,?_,k,?_⟩
  · have ia : L a ≤ T := sa.le.trans (le_trans le_sup_left le_sup_left)
    have ic : L c ≤ T := sc.le.trans (le_trans le_sup_right le_sup_left)
    have ui : v u ∈ T := Submodule.mem_sup_right (Submodule.subset_span (by simp))
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨ia,sb.le.trans (lineSide_le (ia qa) (ic rc)),ic,
      sd.le.trans (lineSide_le (ic tc) ui),se.le.trans (lineSide_le ui (ia pa))⟩
  intro x m z
  simpa only [exists_mem_insert,mem_singleton,exists_eq_left,sa,sb,sc,sd,se] using cover x m z

include s l size hd budget deg quad hidden km k4 k5 k6 in
theorem line_corners_six (a b c d e f : α) (nd : [a,b,c,d,e,f].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ef : G.Adj e f) (fa : G.Adj f a) :
    ∃ T : Submodule ℚ W, finrank ℚ T = 6 ∧
      (∀ i ∈ ({a,b,c,d,e,f} : Finset α), L i ≤ T) ∧
      ∀ x ∈ T, (∀ B ∈ Q, B x x = 0) → ∃ i ∈ ({a,b,c,d,e,f} : Finset α), x ∈ L i := by
  have da := line_six_degrees s l hd budget deg a b c d e f nd ab bc cd de ef fa a (by simp)
  obtain ⟨_,p,zp,pf,pa⟩ := (l.adj _ _).mp fa
  obtain ⟨_,q,zq,qa,qb⟩ := (l.adj _ _).mp ab
  obtain ⟨_,r,zr,rb,rc⟩ := (l.adj _ _).mp bc
  obtain ⟨_,t,zt,tc,td⟩ := (l.adj _ _).mp cd
  obtain ⟨_,u,zu,ud,ue⟩ := (l.adj _ _).mp de
  obtain ⟨_,w,zw,we,wf⟩ := (l.adj _ _).mp ef
  simp at nd
  have sa := line_corner_side s l fa.ne ab.ne (by grind) zp zq pf pa qa qb
  have sb := line_corner_side s l ab.ne bc.ne (by grind) zq zr qa qb rb rc
  have sc := line_corner_side s l bc.ne cd.ne (by grind) zr zt rb rc tc td
  have sd := line_corner_side s l cd.ne de.ne (by grind) zt zu tc td ud ue
  have se := line_corner_side s l de.ne ef.ne (by grind) zu zw ud ue we wf
  have sf := line_corner_side s l ef.ne fa.ne (by grind) zw zp we wf pf pa
  have four := line_corner_wide s l ab bc (by grind)
  have bd := line_corner_wide s l bc cd (by grind)
  have ae := line_corner_wide s l fa.symm ef.symm (by grind)
  have df := line_corner_wide s l de ef (by grind)
  have dis : L a ⊓ L d = ⊥ := by
    by_contra n
    have ead := hidden a d da (by grind) n
    have ne : b ≠ d := by grind
    exact ne (quad a c b d (by grind) ab bc.symm ead cd)
  have ad := Submodule.finrank_sup_add_finrank_inf_eq (L a) (L d)
  rw [dis,finrank_bot,Nat.add_zero,l.dim,l.dim] at ad
  rw [sa,sc] at four
  rw [sd] at bd ad
  rw [se] at ae
  rw [sf,lineSide,sup_comm (Submodule.span ℚ {v w})] at df
  have out := line_corner_away (l.dim b) zt bd
  have far := line_corner_away (l.dim a) zt ad
  have left := line_corner_away (l.dim a) zu ae
  have right := line_corner_away (l.dim d) zp (y := v w) df
  rw [sb] at out
  rw [sa] at far left
  rw [sd] at right
  obtain ⟨dim,_,cover⟩ := line_hexagon km s.symm size
    (fun T m => k4 T ⟨a,sa.le.trans m⟩) (fun T m => k5 T ⟨a,sa.le.trans m⟩)
    (fun T m => k6 T ⟨a,sa.le.trans m⟩) four out far left right
    (line_corner_null l sa) (line_corner_null l sb) (line_corner_null l sc)
    (line_corner_null l sd) (line_corner_null l se) (line_corner_null l sf)
  let T := lineSix (v p) (v q) (v r) (v t) (v u) (v w)
  refine ⟨T,dim,?_,?_⟩
  · have ia : L a ≤ T := sa.le.trans (le_trans (le_trans le_sup_left le_sup_left) le_sup_left)
    have ic : L c ≤ T := sc.le.trans (le_trans (le_trans le_sup_right le_sup_left) le_sup_left)
    have ui : v u ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
    have wi : v w ∈ T := Submodule.mem_sup_right (Submodule.subset_span (by simp))
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨ia,sb.le.trans (lineSide_le (ia qa) (ic rc)),ic,
      sd.le.trans (lineSide_le (ic tc) ui),se.le.trans (lineSide_le ui wi),
      sf.le.trans (lineSide_le wi (ia pa))⟩
  intro x m z
  simpa only [exists_mem_insert,mem_singleton,exists_eq_left,sa,sb,sc,sd,se,sf] using cover x m z

end Conway99.Correspondence
