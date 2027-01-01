module

public import Conway99.BranchSpace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module

variable {V W α : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

def branchGlue (v : V → W) (L : α → Submodule ℚ W) : Submodule ℚ (V → ℚ) where
  carrier := {f | ∀ a, ∃ φ : W →ₗ[ℚ] ℚ, ∀ i, v i ∈ L a → f i = φ (v i)}
  zero_mem' := fun _ => ⟨0,fun _ _ => rfl⟩
  add_mem' := by
    intro f g p q a
    obtain ⟨u,h⟩ := p a
    obtain ⟨w,k⟩ := q a
    exact ⟨u+w,fun i t => by rw [Pi.add_apply,LinearMap.add_apply,h i t,k i t]⟩
  smul_mem' := by
    intro r f p a
    obtain ⟨u,h⟩ := p a
    exact ⟨r • u,fun i t => by rw [Pi.smul_apply,LinearMap.smul_apply,h i t]⟩

def branchLocal (v : V → W) (L : α → Submodule ℚ W) (S : Finset α) :
    Submodule ℚ (V → ℚ) where
  carrier := {f | f ∈ branchGlue v L ∧ ∀ a ∉ S, ∀ i, v i ∈ L a → f i = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ _ _ => rfl⟩
  add_mem' := fun p q => ⟨Submodule.add_mem _ p.1 q.1,fun a m i t => by
    rw [Pi.add_apply,p.2 a m i t,q.2 a m i t,add_zero]⟩
  smul_mem' := fun r _ p => ⟨Submodule.smul_mem _ r p.1,fun a m i t => by
    rw [Pi.smul_apply,p.2 a m i t,smul_zero]⟩

variable {v : V → W}
  {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)} {L : α → Submodule ℚ W}
  {G : _root_.SimpleGraph α} {a b : α}

lemma branchGlue_intersection (l : BranchLines v Q L G) (d : a ≠ b)
    {x : W} (h : x ≠ 0) (p : x ∈ L a) (q : x ∈ L b) :
    L a ⊓ L b = Submodule.span ℚ {x} := by
  have f : L a ⊓ L b < L a := by
    refine lt_of_le_of_ne inf_le_left fun e => d (l.inj ?_)
    apply Submodule.eq_of_le_of_finrank_le
    · exact e ▸ (inf_le_right : L a ⊓ L b ≤ L b)
    rw [l.dim,l.dim]
  have r := Submodule.finrank_lt_finrank_of_lt f
  rw [l.dim] at r
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨p,q⟩
  rw [finrank_span_singleton h]
  omega

variable [Fintype V] [Fintype α] [DecidableEq α] [DecidableRel G.Adj]

theorem branchGlue_local (l : BranchLines v Q L G)
    (cover : ∀ i, ∃ a, v i ∈ L a)
    (sp : ∀ a, Submodule.span ℚ {x | ∃ i, v i = x ∧ v i ∈ L a} = L a)
    (S : Finset α) (T : Finset (Sym2 α))
    (sub : T ⊆ G.edgeFinset)
    (inc : ∀ a ∈ S, ∀ b, G.Adj a b → s(a,b) ∈ T) :
    2 * S.card ≤ finrank ℚ (branchLocal v L S) + T.card := by
  classical
  let E := ∀ a : ↥S, ↥(L a.val) →ₗ[ℚ] ℚ
  have dim : finrank ℚ E = 2 * S.card := by
    unfold E
    rw [finrank_pi_fintype]
    simp [l.dim,mul_comm]
  choose P hP using fun a => LinearMap.exists_leftInverse_of_injective (L a).subtype
    (LinearMap.ker_eq_bot.mpr (L a).subtype_injective)
  let u (f : E) (a : α) : W →ₗ[ℚ] ℚ :=
    if m : a ∈ S then (f ⟨a,m⟩).comp (P a) else 0
  let w (a : α) (x : W) : E →ₗ[ℚ] ℚ :=
    { toFun := fun f => u f a x
      map_add' := by
        intro f g
        by_cases m : a ∈ S
        · simp only [u,dite_eq_left m]
          rfl
        simp [u,m]
      map_smul' := by
        intro r f
        by_cases m : a ∈ S
        · simp only [u,dite_eq_left m]
          rfl
        simp [u,m] }
  have witness (e : ↥T) :
      ∃ a b : α, s(a,b) = e.val ∧ ∃ x : W, x ≠ 0 ∧ x ∈ L a ∧ x ∈ L b := by
    obtain ⟨⟨a,b⟩,q⟩ := Sym2.mk_surjective e.val
    change s(a,b) = e.val at q
    have t : G.Adj a b :=
      (G.mem_edgeSet).mp (_root_.SimpleGraph.mem_edgeFinset.mp (q.symm ▸ sub e.property))
    obtain ⟨i,p⟩ := ((l.adj a b).mp t).2
    exact ⟨a,b,q,v i,p⟩
  choose A B eq x h using witness
  let D : E →ₗ[ℚ] (↥T → ℚ) := LinearMap.pi fun e => w (A e) (x e) - w (B e) (x e)
  have agree (f : LinearMap.ker D) (a b : α) (i : V)
      (p : v i ∈ L a) (q : v i ∈ L b) : u f.val a (v i) = u f.val b (v i) := by
    by_cases c : a = b
    · rw [c]
    by_cases z : v i = 0
    · rw [z,map_zero,map_zero]
    have adj := (l.adj a b).mpr ⟨c,i,z,p,q⟩
    by_cases m : s(a,b) ∈ T
    · let e : ↥T := ⟨s(a,b),m⟩
      have t := congrFun (show D f.val = 0 from f.property) e
      change u f.val (A e) (x e) - u f.val (B e) (x e) = 0 at t
      have k := sub_eq_zero.mp t
      obtain ⟨hx,pa,pb⟩ := h e
      have g : u f.val a (x e) = u f.val b (x e) ∧ x e ∈ L a ∧ x e ∈ L b := by
        rcases Sym2.eq_iff.mp (show s(A e,B e) = s(a,b) from eq e) with ⟨y,r⟩|⟨y,r⟩
        · simp only [y,r] at k pa pb
          exact ⟨k,pa,pb⟩
        simp only [y,r] at k pa pb
        exact ⟨k.symm,pb,pa⟩
      have d : v i ∈ L a ⊓ L b := ⟨p,q⟩
      rw [branchGlue_intersection l c hx g.2.1 g.2.2,Submodule.mem_span_singleton] at d
      obtain ⟨r,y⟩ := d
      rw [← y,map_smul,map_smul,g.1]
    have na : a ∉ S := fun r => m (inc a r b adj)
    have nb : b ∉ S := fun r => m (by rw [Sym2.eq_swap]; exact inc b r a adj.symm)
    simp [u,na,nb]
  choose k hk using cover
  let Y : LinearMap.ker D →ₗ[ℚ] (V → ℚ) :=
    (LinearMap.pi fun i => w (k i) (v i)).comp (LinearMap.ker D).subtype
  have val (f : LinearMap.ker D) (a : α) (i : V) (p : v i ∈ L a) :
      Y f i = u f.val a (v i) := agree f _ _ _ (hk i) p
  have into (f : LinearMap.ker D) : Y f ∈ branchLocal v L S := by
    refine ⟨fun a => ⟨u f.val a,val f a⟩,fun a m i p => ?_⟩
    rw [val f a i p]
    simp [u,m]
  have inj : Function.Injective Y := by
    refine (injective_iff_map_eq_zero Y).mpr fun f r => ?_
    apply Subtype.ext
    funext a
    apply LinearMap.ext
    intro y
    have z : L a.val ≤ LinearMap.ker (u f.val a.val) := by
      rw [← sp a.val]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl,p⟩
      change u f.val a.val (v i) = 0
      rw [← val f _ _ p,r,Pi.zero_apply]
    have d := LinearMap.mem_ker.mp (z y.property)
    have j : P a.val y.val = y := DFunLike.congr_fun (hP a.val) y
    change (f.val a) y = 0
    simpa [u,a.property,j] using d
  have yr := LinearMap.finrank_le_finrank_of_injective
    (f := Y.codRestrict (branchLocal v L S) into) (fun _ _ h => inj (congrArg Subtype.val h))
  have dr := (LinearMap.range D).finrank_le
  rw [finrank_pi,Fintype.card_coe] at dr
  have n := D.finrank_range_add_finrank_ker
  omega

variable (l : BranchLines v Q L G) (cover : ∀ i, ∃ a, v i ∈ L a)
  (sp : ∀ a, Submodule.span ℚ {x | ∃ i, v i = x ∧ v i ∈ L a} = L a)

include l cover sp

theorem branchGlue_rank :
    2 * Fintype.card α ≤ finrank ℚ (branchGlue v L) + G.edgeFinset.card := by
  have u := branchGlue_local l cover sp univ G.edgeFinset (Subset.refl _)
    (fun _ _ _ e => _root_.SimpleGraph.mem_edgeFinset.mpr ((G.mem_edgeSet).mpr e))
  rw [card_univ] at u
  exact u.trans (Nat.add_le_add_right
    (Submodule.finrank_mono (show branchLocal v L univ ≤ branchGlue v L from fun _ p => p.1)) _)

theorem branchGlue_single (d : G.degree a ≤ 1) :
    ∃ f ∈ branchGlue v L, f ≠ 0 ∧ ∀ c, c ≠ a → ∀ i, v i ∈ L c → f i = 0 := by
  have t : G.incidenceFinset a ⊆ G.edgeFinset :=
    fun _ e => _root_.SimpleGraph.mem_edgeFinset.mpr (_root_.SimpleGraph.mem_incidenceFinset.mp e).1
  have r := branchGlue_local l cover sp {a} (G.incidenceFinset a) t (by
    intro c m b e
    rw [mem_singleton] at m
    subst c
    exact _root_.SimpleGraph.mem_incidenceFinset.mpr ((G.mem_incidenceSet _ _).mpr e))
  rw [card_singleton,G.card_incidenceFinset_eq_degree] at r
  obtain ⟨f,n⟩ := finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank ℚ (branchLocal v L {a}) by omega)
  exact ⟨f.val,f.property.1,fun h => n (Subtype.ext h),
    fun c k => f.property.2 c (by simpa using k)⟩

theorem branchGlue_pair (e : G.Adj a b) (da : G.degree a = 2) (db : G.degree b = 2) :
    ∃ f ∈ branchGlue v L, f ≠ 0 ∧ ∀ c, c ≠ a → c ≠ b → ∀ i, v i ∈ L c → f i = 0 := by
  have t (j : α) : G.incidenceFinset j ⊆ G.edgeFinset :=
    fun _ m => _root_.SimpleGraph.mem_edgeFinset.mpr (_root_.SimpleGraph.mem_incidenceFinset.mp m).1
  have r := branchGlue_local l cover sp {a,b} (G.incidenceFinset a ∪ G.incidenceFinset b)
    (union_subset (t a) (t b)) (by
      intro c m x h
      have p := _root_.SimpleGraph.mem_incidenceFinset.mpr ((G.mem_incidenceSet c x).mpr h)
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact mem_union_left _ p
      exact mem_union_right _ p)
  rw [card_insert_of_notMem (by simpa using e.ne),card_singleton] at r
  have h : 0 < (G.incidenceFinset a ∩ G.incidenceFinset b).card := by
    refine card_pos.mpr ⟨s(a,b),mem_inter.mpr ⟨?_,?_⟩⟩
    · exact _root_.SimpleGraph.mem_incidenceFinset.mpr ((G.mem_incidenceSet _ _).mpr e)
    rw [Sym2.eq_swap]
    exact _root_.SimpleGraph.mem_incidenceFinset.mpr ((G.mem_incidenceSet _ _).mpr e.symm)
  have k := card_union_add_card_inter (G.incidenceFinset a) (G.incidenceFinset b)
  rw [G.card_incidenceFinset_eq_degree,G.card_incidenceFinset_eq_degree,da,db] at k
  obtain ⟨f,n⟩ := finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank ℚ (branchLocal v L {a,b}) by omega)
  exact ⟨f.val,f.property.1,fun p => n (Subtype.ext p),
    fun c u w => f.property.2 c (by simp [u,w])⟩

end Conway99.Correspondence
