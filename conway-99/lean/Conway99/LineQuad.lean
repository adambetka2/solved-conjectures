module

public import Conway99.BranchPlanes

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module Finset

variable {V W α : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {v : V → W} {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {L : α → Submodule ℚ W} {G : _root_.SimpleGraph α}

private lemma quad_extend (l : BranchLines v Q L G) {a b : α} (e : G.Adj a b)
    {p : W} (pa : p ∈ L a) (pb : p ∉ L b) {T : Submodule ℚ W}
    (bt : L b ≤ T) (pt : p ∈ T) : L a ≤ T := by
  obtain ⟨_,i,z,ha,hb⟩ := (l.adj _ _).mp e
  have m := (Submodule.span_singleton_le_iff_mem (v i) (L a)).mpr ha
  have n := (Submodule.span_singleton_le_iff_mem (v i) (L b)).mpr hb
  have k := branch_extend (finrank_span_singleton z) m (l.dim a).le pa (fun t => pb (n t))
  exact k.ge.trans (sup_le (n.trans bt) ((Submodule.span_singleton_le_iff_mem _ _).mpr pt))

private lemma quad_bridge (s : LineSpace v Q) (l : BranchLines v Q L G)
    {a b c : α} (ab : G.Adj a b) (ac : G.Adj a c) (bc : b ≠ c)
    {T : Submodule ℚ W} (bt : L b ≤ T) (ct : L c ≤ T) : L a ≤ T := by
  obtain ⟨_,i,z,ha,hc⟩ := (l.adj _ _).mp ac
  exact quad_extend l ab ha (fun hb => bc (line_two s l z ha hb hc ab.ne ac.ne)) bt (ct hc)

omit [Module.Finite ℚ W] in
private lemma quad_independent {x y : W} {T : Submodule ℚ W} (nx : x ≠ 0)
    (ny : y ≠ 0) (out : x ∉ T) (mem : y ∈ T) : y ∉ Submodule.span ℚ {x} := by
  intro h
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem y (Submodule.span ℚ {x})).mpr h)
    ((finrank_span_singleton nx).trans (finrank_span_singleton ny).symm).le
  have m := (Submodule.span_singleton_le_iff_mem y T).mpr mem
  rw [eq] at m
  exact out ((Submodule.span_singleton_le_iff_mem _ _).mp m)

theorem line_quad [Fintype α] [DecidableEq α] [DecidableRel G.Adj]
    (s : LineSpace v Q) (l : BranchLines v Q L G)
    (size : finrank ℚ Q = 9) (hd : finrank ℚ W = 7)
    (hpair : ∀ i j, G.Adj i j → G.degree i = 2 → G.degree j = 2 → False)
    (hmin : ∀ i, 2 ≤ G.degree i)
    (tri : ∀ i j k, G.Adj i j → G.Adj i k → G.Adj j k → False)
    (free : ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj a d → b ≠ c → b ≠ d → c ≠ d →
      5 ≤ finrank ℚ ↥(L a ⊔ L b ⊔ L c ⊔ L d))
    (pair : ∀ i j, v i ≠ 0 → v j ∉ Submodule.span ℚ {v i} →
      finrank ℚ ↥(Q ⊓ LinearMap.ker (LinearMap.applyₗ (R := ℚ) (M₂ := Dual ℚ W) (v i)) ⊓
        LinearMap.ker (LinearMap.applyₗ (R := ℚ) (M₂ := Dual ℚ W) (v j))) ≤ 2) :
    ∀ i j k l, i ≠ j → G.Adj i k → G.Adj j k → G.Adj i l → G.Adj j l → k = l := by
  have third {a b c : α} (bc : b ≠ c) (da : 2 < G.degree a) :
      ∃ t, G.Adj a t ∧ b ≠ t ∧ c ≠ t := by
    obtain ⟨x,ax,avoid⟩ := exists_mem_notMem_of_card_lt_card
      (show ({b,c} : Finset α).card < (G.neighborFinset a).card by rw [card_pair bc]; exact da)
    simp only [mem_insert,mem_singleton,not_or] at avoid
    exact ⟨x,(G.mem_neighborFinset _ _).mp ax,Ne.symm avoid.1,Ne.symm avoid.2⟩
  have square (a b c d : α) (ac : a ≠ c) (bd : b ≠ d)
      (ab : G.Adj a b) (cb : G.Adj c b) (ad : G.Adj a d) (cd : G.Adj c d)
      (da : 2 < G.degree a) : False := by
    obtain ⟨x,ax,bx,dx⟩ := third bd da
    obtain ⟨_,i,z,pa,px⟩ := (l.adj _ _).mp ax
    have nb : v i ∉ L b := fun u => bx (line_two s l z pa u px ab.ne ax.ne)
    have nd : v i ∉ L d := fun u => dx (line_two s l z pa u px ad.ne ax.ne)
    have nc : v i ∉ L c := fun u => tri a b c ab ((l.adj _ _).mpr ⟨ac,i,z,pa,u⟩) cb.symm
    let f (r : V) : (W →ₗ[ℚ] W →ₗ[ℚ] ℚ) →ₗ[ℚ] Dual ℚ W := LinearMap.applyₗ (v r)
    let K := Q ⊓ LinearMap.ker (f i)
    have incl (t : α) (m : v i ∈ L t) : L t ≤ branchTangent Q (v i) :=
      fun _ h B r => branch_polar (s.symm B r) (l.null B r t) m h
    have low := (branch_sup_gt (l.dim a) (l.dim x) (l.inj.ne ax.ne)).trans_le
      (Submodule.finrank_mono (sup_le (incl a pa) (incl x px)))
    have rank := branch_tangent_rank Q (v i)
    rw [size,hd] at rank
    change _ + 9 = 7 + finrank ℚ K at rank
    have k5 : 5 ≤ finrank ℚ K := by omega
    let ort (u t : α) := ∀ w ∈ L u, L t ≤ branchTangent K w
    have flip {u t : α} (o : ort u t) : ort t u := by
      intro w hw r hr B hB
      rw [s.symm B hB.1 w r]
      exact o r hr hw B hB
    have diag (u : α) : ort u u :=
      fun _ hw _ hr B hB => branch_polar (s.symm B hB.1) (l.null B hB.1 u) hw hr
    have pin (w : W) : v i ∈ branchTangent K w := by
      intro B hB
      have z' : B (v i) = 0 := hB.2
      rw [s.symm B hB.1 w,z',LinearMap.zero_apply]
    have ba : ort b a := fun w m => quad_extend l ab pa nb (diag b w m) (pin w)
    have da' : ort d a := fun w m => quad_extend l ad pa nd (diag d w m) (pin w)
    have ca : ort c a := flip (show ort a c from
      fun w m => quad_bridge s l cb cd bd (flip ba w m) (flip da' w m))
    have coB : ort c b := fun w m => quad_bridge s l ab.symm cb.symm ac (ca w m) (diag c w m)
    have coD : ort c d := fun w m => quad_bridge s l ad.symm cd.symm ac (ca w m) (diag c w m)
    have blocked (u t r : α) (ut : G.Adj u t) (ur : G.Adj u r) (tr : t ≠ r)
        (no : v i ∉ L u) (ot : ort u t) (ore : ort u r) (du : 2 < G.degree u) : False := by
      obtain ⟨e,ue,te,re⟩ := third tr du
      obtain ⟨_,j,nj,ju,je⟩ := (l.adj _ _).mp ue
      have cap := pair i j z (quad_independent z nj no ju)
      change finrank ℚ ↥(K ⊓ LinearMap.ker (f j)) ≤ 2 at cap
      have dim := branch_tangent_rank K (v j)
      rw [hd] at dim
      change _ + finrank ℚ K = 7 + finrank ℚ ↥(K ⊓ LinearMap.ker (f j)) at dim
      have inc : L u ⊔ L t ⊔ L r ⊔ L e ≤ branchTangent K (v j) :=
        sup_le (sup_le (sup_le (diag u _ ju) (ot _ ju)) (ore _ ju)) (diag e _ je)
      have lb := (free u t r e ut ur ue tr te re).trans (Submodule.finrank_mono inc)
      omega
    have db := blocked b a c ab.symm cb.symm ac nb ba (flip coB)
    have dc := blocked c b d cb cd bd nc coB coD
    exact hpair b c cb.symm (le_antisymm (le_of_not_gt db) (hmin b))
      (le_antisymm (le_of_not_gt dc) (hmin c))
  intro a c b d ac ab cb ad cd
  by_contra bd
  have da := square a b c d ac bd ab cb ad cd
  have db := square b a d c bd ac ab.symm ad.symm cb.symm cd.symm
  exact hpair a b ab (le_antisymm (le_of_not_gt da) (hmin a))
    (le_antisymm (le_of_not_gt db) (hmin b))

end Conway99.Correspondence
