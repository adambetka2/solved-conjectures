module

public import Conway99.LineEdges
public import Conway99.LineFibers

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module Finset

variable {V W α : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {v : V → W} {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {K : Submodule ℚ W → Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {L : α → Submodule ℚ W} {G : _root_.SimpleGraph α}
  {T : Submodule ℚ W} {C : Finset α} {i j : α} {x : W}

variable [Fintype α] [DecidableEq α] [DecidableRel G.Adj]
  (s : LineSpace v Q) (l : BranchLines v Q L G)
  (hidden : ∀ a b, G.degree a = 3 → a ≠ b → (L a ⊓ L b : Submodule ℚ W) ≠ ⊥ → G.Adj a b)
  (deg : ∀ i ∈ C, G.degree i = 3)
  (null : ∀ x ∈ T, (∀ B ∈ Q, B x x = 0) → ∃ i ∈ C, x ∈ L i)

omit [Module.Finite ℚ W] [DecidableEq α] in
include l hidden deg null in
lemma line_cycle_contact (ni : i ∉ C) (m : x ∈ L i) (t : x ∈ T) (n : x ≠ 0) :
    ∃ a ∈ C, G.Adj i a ∧ x ∈ L a := by
  obtain ⟨a,ma,u⟩ := null x t (fun B h => l.null B h i x m)
  have ne : a ≠ i := by rintro rfl; exact ni ma
  have p := hidden a i (deg a ma) ne ((Submodule.ne_bot_iff _).mpr ⟨x,⟨u,m⟩,n⟩)
  exact ⟨a,ma,p.symm,u⟩

theorem line_six_exclude (l : BranchLines v Q L G)
    (hd : finrank ℚ W = 7) (budget : LineSectionBound L G)
    (deg : ∀ i, G.degree i ≤ 3) (order : Fintype.card α = 14)
    (hidden : ∀ a b, G.degree a = 3 → a ≠ b → (L a ⊓ L b : Submodule ℚ W) ≠ ⊥ → G.Adj a b)
    (a b c d e f : α) (nd : [a,b,c,d,e,f].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ef : G.Adj e f) (fa : G.Adj f a)
    (T : Submodule ℚ W) (td : finrank ℚ T = 6)
    (tc : ∀ x ∈ ({a,b,c,d,e,f} : Finset α), L x ≤ T)
    (null : ∀ x ∈ T, (∀ B ∈ Q, B x x = 0) → ∃ i ∈ ({a,b,c,d,e,f} : Finset α), x ∈ L i) :
    False := by
  have sat := line_saturated deg (budget _ T (by omega) tc) (line_six_inner a b c d e f nd ab bc cd de ef fa)
  refine line_six_false G deg order a b c d e f nd ab bc cd de ef fa ?_
  intro i ni
  have z : L i ⊓ T ≠ ⊥ := by
    intro eq
    have d := Submodule.finrank_sup_add_finrank_inf_eq (L i) T
    rw [eq,finrank_bot,l.dim] at d
    have u := (L i ⊔ T : Submodule ℚ W).finrank_le
    omega
  obtain ⟨x,⟨m,t⟩,n⟩ := (Submodule.ne_bot_iff _).mp z
  obtain ⟨j,hj,e,_⟩ := line_cycle_contact l hidden (fun x mx => (sat x mx).1) null ni m t n
  exact ⟨j,hj,e⟩

variable (km : ∀ T B, B ∈ K T ↔ B ∈ Q ∧ ∀ x ∈ T, ∀ y ∈ T, B x y = 0)
  (kr : ∀ T : Submodule ℚ W, finrank ℚ T = 5 → ∀ x, x ∉ T →
    ∀ B ∈ K T, (∀ y ∈ T, B x y = 0) → B = 0)
  (td : finrank ℚ T = 5) (tc : ∀ a ∈ C, L a ≤ T) (tk : finrank ℚ (K T) = 4)

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] [Module.Finite ℚ W] in
include s l km tc in
lemma line_touch_tangent (a : α) (ma : a ∈ C) (ia : G.Adj i a)
    (u : x ∈ L i) :
    ∃ r, v r ≠ 0 ∧ v r ∈ L i ∧ v r ∈ L a ∧ v r ∈ (T ⊓ branchTangent (K T) x : Submodule ℚ W) := by
  obtain ⟨_,r,n,ri,ra⟩ := (l.adj i a).mp ia
  refine ⟨r,n,ri,ra,tc a ma ra,fun B m => ?_⟩
  have b := ((km T B).mp m).1
  exact branch_polar (s.symm B b) (l.null B b i) u ri

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
include s l km kr td tc tk null in
lemma line_cycle_separate (i j : α) (ni : i ∉ C) (nj : j ∉ C)
    (ei : ∃ a ∈ C, G.Adj i a) (ej : ∃ b ∈ C, G.Adj j b) : ¬ G.Adj i j := by
  intro adj
  obtain ⟨ne,r,n,ri,rj⟩ := (l.adj i j).mp adj
  have nx : v r ∉ T := by
    intro m
    obtain ⟨a,ma,ra⟩ := null _ m (fun B h => s.zero B h r)
    have ai : a ≠ i := by rintro rfl; exact ni ma
    have aj : a ≠ j := by rintro rfl; exact nj ma
    exact ne (line_two s l n ra ri rj ai aj)
  obtain ⟨a,ma,ia⟩ := ei
  obtain ⟨b,mb,jb⟩ := ej
  obtain ⟨k,nk,ki,_,kt⟩ := line_touch_tangent s l km tc a ma ia ri
  obtain ⟨u,nu,uj,ub,ut⟩ := line_touch_tangent s l km tc b mb jb rj
  have ui := line_fiber_le kr td tk nx nk kt ki ut
  have ib : i ≠ b := by rintro rfl; exact ni mb
  exact ib (line_two s l nu uj ui ub ne.symm jb.ne)

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
include l in
lemma line_meets_outside
    (sp : ∀ a, Submodule.span ℚ {x | ∃ i, v i = x ∧ v i ∈ L a} = L a)
    (uni : ∀ {i j y}, i ∈ C → j ∈ C → y ∉ C → G.Adj y i → G.Adj y j → i = j)
    (zero : ∀ x ∈ T, (∀ B ∈ Q, B x x = 0) → ∃ i ∈ C, x ∈ L i)
    {a : α} (ma : a ∈ C) (ni : i ∉ C) (ia : G.Adj i a) : ∃ x ∈ L i, x ∉ T := by
  by_contra! h
  have sub : L i ≤ L a := by
    rw [← sp i]
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl,ri⟩
    by_cases z : v r = 0
    · rw [z]
      exact (L a).zero_mem
    obtain ⟨b,mb,rb⟩ := zero _ (h _ ri) (fun B u => l.null B u i _ ri)
    have ib : i ≠ b := by rintro rfl; exact ni mb
    have e := (l.adj i b).mpr ⟨ib,r,z,ri,rb⟩
    rwa [uni mb ma ni e ia] at rb
  exact ia.ne (l.inj (Submodule.eq_of_le_of_finrank_le sub (by rw [l.dim,l.dim])))

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
include s l in
lemma line_exit_plane {a b c : α} (ma : a ∈ C) (mb : b ∈ C) (mc : c ∈ C)
    (ab : G.Adj a b) (bc : G.Adj b c) (ac : a ≠ c)
    (Z : Submodule ℚ W) (zd : finrank ℚ Z ≤ 2)
    (exit : ∀ i ∈ C, ∃ r, v r ≠ 0 ∧ v r ∈ L i ∧ v r ∈ Z ∧
      ∀ j ∈ C, i ≠ j → v r ∉ L j) : False := by
  obtain ⟨r,n,rb,rz,_⟩ := exit b mb
  have pos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr
    (show Z ⊓ L b ≠ ⊥ from (Submodule.ne_bot_iff _).mpr ⟨_,⟨rz,rb⟩,n⟩))
  rw [finrank_bot] at pos
  have eq := Submodule.finrank_sup_add_finrank_inf_eq Z (L b)
  rw [l.dim] at eq
  have sub (i : α) (mi : i ∈ C) (e : G.Adj i b) : L i ≤ Z ⊔ L b := by
    obtain ⟨_,j,nj,ji,jb⟩ := (l.adj i b).mp e
    obtain ⟨k,_,ki,kz,other⟩ := exit i mi
    have u := (Submodule.span_singleton_le_iff_mem _ _).mpr ji
    have w := (Submodule.span_singleton_le_iff_mem _ _).mpr jb
    rw [← branch_extend (finrank_span_singleton nj) u (l.dim i).le ki
      (fun p => other b mb e.ne (w p))]
    exact sup_le (w.trans le_sup_right)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_sup_left kz))
  exact line_planar s l ab.ne ac bc.ne (T := Z ⊔ L b) (by omega)
    ⟨r,n,Submodule.mem_sup_left rz⟩ (sub a ma ab) le_sup_right (sub c mc bc.symm)

theorem line_five_exclude (s : LineSpace v Q) (l : BranchLines v Q L G)
    (hd : finrank ℚ W = 7)
    (sp : ∀ a, Submodule.span ℚ {x | ∃ i, v i = x ∧ v i ∈ L a} = L a)
    (budget : LineSectionBound L G) (deg : ∀ i, G.degree i ≤ 3) (lo : ∀ i, 2 ≤ G.degree i)
    (tri : ∀ i j k, G.Adj i j → G.Adj i k → G.Adj j k → False)
    (quad : ∀ i j k l, i ≠ j → G.Adj i k → G.Adj j k → G.Adj i l → G.Adj j l → k = l)
    (hidden : ∀ a b, G.degree a = 3 → a ≠ b → (L a ⊓ L b : Submodule ℚ W) ≠ ⊥ → G.Adj a b)
    (km : ∀ T B, B ∈ K T ↔ B ∈ Q ∧ ∀ x ∈ T, ∀ y ∈ T, B x y = 0)
    (kr : ∀ T : Submodule ℚ W, finrank ℚ T = 5 → ∀ x, x ∉ T →
      ∀ B ∈ K T, (∀ y ∈ T, B x y = 0) → B = 0)
    (a b c d e : α) (nd : [a,b,c,d,e].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a)
    (T : Submodule ℚ W) (td : finrank ℚ T = 5)
    (tc : ∀ x ∈ ({a,b,c,d,e} : Finset α), L x ≤ T)
    (tk : finrank ℚ (K T) = 4)
    (null : ∀ x ∈ T, (∀ B ∈ Q, B x x = 0) → ∃ i ∈ ({a,b,c,d,e} : Finset α), x ∈ L i) :
    False := by
  let C : Finset α := {a,b,c,d,e}
  have size : C.card = 5 := by simpa [C] using List.toFinset_card_of_nodup nd
  have inner := line_five_inner a b c d e nd ab bc cd de ea
  have sat := line_saturated deg (budget C T (by omega) tc) inner
  refine line_five_false l hd budget deg lo tri quad a b c d e nd ab bc cd de ea T td tc
    (line_cycle_separate s l null km kr td tc tk) ?_
  intro i j ni nj ia ja
  by_contra ne
  have dis (k : α) (nk : k ∉ C) (h : ∀ x ∈ C, ¬ G.Adj k x) : L k ⊓ T = ⊥ := by
    by_contra no
    obtain ⟨x,⟨m,t⟩,n⟩ := (Submodule.ne_bot_iff _).mp no
    obtain ⟨u,mu,e,_⟩ := line_cycle_contact l hidden (fun x mx => (sat x mx).1) null nk m t n
    exact h u mu e
  obtain ⟨Z,zd,z⟩ := line_fiber_plane km s.symm kr td tk hd (l.dim i) (l.dim j) (l.inj.ne ne)
    (dis i ni ia) (dis j nj ja) (fun B m => l.null B m i) (fun B m => l.null B m j)
  have ac : a ≠ c := by simp at nd; grind
  refine line_exit_plane s l (C := C) (by simp [C]) (by simp [C]) (by simp [C])
    ab bc ac Z zd ?_
  intro k mk
  obtain ⟨y,my⟩ := card_pos.mp (show 0 < (G.neighborFinset k \ C).card by
    rw [(sat k mk).2.2]; decide)
  obtain ⟨u,ny⟩ := mem_sdiff.mp my
  have yk := ((G.mem_neighborFinset _ _).mp u).symm
  obtain ⟨x,xy,nx⟩ := line_meets_outside l sp (fun p q t =>
    line_unique_neighbor size inner tri quad p q t) null mk ny yk
  obtain ⟨r,n,ry,rk,rt⟩ := line_touch_tangent s l km tc k mk yk xy
  refine ⟨r,n,rk,z x nx rt,fun q mq kq rq => ?_⟩
  have yq : y ≠ q := by rintro rfl; exact ny mq
  exact kq (line_two s l n ry rk rq yk.ne yq)

end Conway99.Correspondence
