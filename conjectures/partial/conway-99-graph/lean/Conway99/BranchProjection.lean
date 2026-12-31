module

public import Conway99.BranchPlanes

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module

variable {V W α : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {v : V → W} {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {L : α → Submodule ℚ W} {G : _root_.SimpleGraph α}
  {A C T : Submodule ℚ W} {B : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {n : ℕ} {p : W}

lemma branch_ruling (s : BranchSpace v Q) (h : B ∈ Q) (nz : B ≠ 0)
    (da : finrank ℚ A = 3) (dc : finrank ℚ C = 3) (dt : finrank ℚ T = 3)
    (za : ∀ x ∈ A, B x x = 0) (zc : ∀ x ∈ C, B x x = 0) (zt : ∀ x ∈ T, B x x = 0)
    (ac : finrank ℚ ↥(A ⊓ C) = 2) :
    (finrank ℚ ↥(T ⊓ A) = 2) ↔ ¬ (finrank ℚ ↥(T ⊓ C) = 2) := by
  have sm := s.symm B h
  have rd := s.rad B h nz
  have dw := s.dim
  have d : finrank ℚ ↥(A ⊔ C) = 4 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq A C
    omega
  have ne : A ≠ C := by rintro rfl; rw [inf_idem] at ac; omega
  have excl (x : W) (m : x ∈ T ⊓ (A ⊔ C)) (na : x ∉ A) (nc : x ∉ C) : False := by
    have u := branch_hyperplanes sm da dc ne d.le le_sup_left le_sup_right za zc m.2 na nc (zt x m.1)
    have l : (A ⊔ C : Submodule ℚ W).map B ≤ (A ⊔ C : Submodule ℚ W).dualAnnihilator := by
      rintro _ ⟨y,hy,rfl⟩
      exact (Submodule.mem_dualAnnihilator _).mpr fun _ hw => branch_polar sm u hy hw
    have i := Submodule.finrank_mono l
    have j := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊔ C : Submodule ℚ W)
    have k := restrict_rank (A ⊔ C) B
    have r := Submodule.finrank_mono
      (show (A ⊔ C) ⊓ LinearMap.ker B ≤ LinearMap.ker B from inf_le_right)
    rw [d,dw] at j
    have ie := i.trans (show finrank ℚ (A ⊔ C : Submodule ℚ W).dualAnnihilator ≤ 1 from by omega)
    omega
  by_cases ta : T = A
  · rw [ta,inf_idem,da,ac]; decide
  by_cases tc : T = C
  · rw [tc,inf_idem,dc,inf_comm,ac]; decide
  have side : T ⊓ (A ⊔ C) ≤ A ∨ T ⊓ (A ⊔ C) ≤ C := by
    by_contra! no
    obtain ⟨x,m,a,c⟩ := branch_outside no.1 no.2
    exact excl x m a c
  have big : T ⊔ (A ⊔ C) = ⊤ := by
    have nl : ¬ T ≤ A ⊔ C := by
      intro q
      rw [inf_eq_left.mpr q] at side
      rcases side with a|c
      · exact ta (Submodule.eq_of_le_of_finrank_le a (by omega))
      exact tc (Submodule.eq_of_le_of_finrank_le c (by omega))
    have lt : A ⊔ C < T ⊔ (A ⊔ C) :=
      lt_of_le_not_ge le_sup_right fun g => nl (le_trans le_sup_left g)
    have r := Submodule.finrank_lt_finrank_of_lt lt
    have u := (T ⊔ (A ⊔ C) : Submodule ℚ W).finrank_le
    exact Submodule.eq_top_of_finrank_eq (by omega)
  have f : finrank ℚ ↥(T ⊓ (A ⊔ C)) = 2 := by
    have b := Submodule.finrank_sup_add_finrank_inf_eq T (A ⊔ C)
    rw [big,finrank_top] at b
    omega
  have la : T ⊓ A ≤ T ⊓ (A ⊔ C) := inf_le_inf_left _ le_sup_left
  have lc : T ⊓ C ≤ T ⊓ (A ⊔ C) := inf_le_inf_left _ le_sup_right
  constructor
  · intro a c
    have ea := Submodule.eq_of_le_of_finrank_le la (f.trans a.symm).le
    have ec := Submodule.eq_of_le_of_finrank_le lc (f.trans c.symm).le
    have l : T ⊓ (A ⊔ C) ≤ LinearMap.ker B := by
      intro x m
      have ax : x ∈ T ⊓ A := ea.symm ▸ m
      have cx : x ∈ T ⊓ C := ec.symm ▸ m
      refine LinearMap.mem_ker.mpr ?_
      ext y
      obtain ⟨t,mt,w,mw,rfl⟩ := Submodule.mem_sup.mp
        (show y ∈ T ⊔ (A ⊔ C) by rw [big]; trivial)
      obtain ⟨u,mu,z,mz,rfl⟩ := Submodule.mem_sup.mp mw
      simp only [map_add,branch_polar sm zt m.1 mt,branch_polar sm za ax.2 mu,
        branch_polar sm zc cx.2 mz,add_zero,LinearMap.zero_apply]
    have := Submodule.finrank_mono l
    omega
  intro nc
  rcases side with a|c
  · rwa [le_antisymm la (le_inf inf_le_left a)]
  exact (nc ((congrArg (fun S : Submodule ℚ W => finrank ℚ S)
    (le_antisymm lc (le_inf inf_le_left c))).trans f)).elim

lemma branch_expand (da : finrank ℚ A = n) (pa : p ∉ A) :
    finrank ℚ ↥(A ⊔ Submodule.span ℚ {p}) = n + 1 := by
  have pn : p ≠ 0 := by intro z; exact pa (z ▸ A.zero_mem)
  have h : A < A ⊔ Submodule.span ℚ {p} := lt_of_le_not_ge le_sup_left
    (fun e => pa (e (Submodule.mem_sup_right (Submodule.subset_span (by simp)))))
  have u := Submodule.finrank_lt_finrank_of_lt h
  have r := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span ℚ {p})
  rw [finrank_span_singleton pn] at r
  omega

lemma branch_color (s : BranchSpace v Q) (l : BranchLines v Q L G)
    (a b : α) (ab : G.Adj a b) :
    ∃ f : α → Bool, ∀ k m, k ≠ a → k ≠ b → m ≠ a → m ≠ b →
      (G.Adj k m ∨ (k ≠ m ∧ G.Adj a k ∧ G.Adj a m)) → f k ≠ f m := by
  classical
  by_cases ex : ∃ t, t ≠ a ∧ t ≠ b
  swap
  · exact ⟨fun _ => false, fun k _ ka kb => (ex ⟨k,ka,kb⟩).elim⟩
  obtain ⟨t,ta,tb⟩ := ex
  obtain ⟨nab,i,z,ha,hb⟩ := (l.adj a b).mp ab
  obtain ⟨B,h,nz,r⟩ := branch_project s l z ha hb nab
  let P := Submodule.span ℚ {v i}
  let U (k : α) := L k ⊔ P
  have up (k : α) : v i ∈ U k := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have ul (k : α) : L k ≤ U k := le_sup_left
  have out (k : α) (ka : k ≠ a) (kb : k ≠ b) : v i ∉ L k :=
    fun m => kb (branch_two s l z ha m hb ka.symm nab)
  have dim (k : α) (ka : k ≠ a) (kb : k ≠ b) : finrank ℚ (U k) = 3 :=
    branch_expand (l.dim k) (out k ka kb)
  have null (k : α) (x : W) (m : x ∈ U k) : B x x = 0 := by
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp m
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [map_add,l.null B h k u hu,s.symm B h u (v i),r]
  have meet (k : α) (ka : k ≠ a) (kb : k ≠ b) (e : G.Adj a k) : L a ≤ U k := by
    obtain ⟨_,j,y,jm,jn⟩ := (l.adj a k).mp e
    have m := (Submodule.span_singleton_le_iff_mem (v j) (L a)).mpr jm
    have n := (Submodule.span_singleton_le_iff_mem (v j) (L k)).mpr jn
    have eq := branch_extend (finrank_span_singleton y) m (l.dim a).le ha (fun w => out k ka kb (n w))
    exact eq.ge.trans (sup_le_sup_right n P)
  refine ⟨fun k => decide (finrank ℚ ↥(U t ⊓ U k) = 2), ?_⟩
  intro k m ka kb ma mb hkm
  have dk := dim k ka kb
  have dm := dim m ma mb
  have ne : k ≠ m := hkm.elim (fun q => q.ne) (fun q => q.1)
  have diff : U k ≠ U m := by
    intro eq
    exact branch_exclude s l ne dk.le ⟨i,z,up k⟩ (ul k) ((ul m).trans eq.ge)
      (up k) (out k ka kb) (out m ma mb) (fun F f => s.zero F f i)
  have lower : 2 ≤ finrank ℚ ↥(U k ⊓ U m) := by
    rcases hkm with e|⟨_,ek,em⟩
    · obtain ⟨_,j,y,jk,jm⟩ := (l.adj k m).mp e
      have n := (Submodule.span_singleton_le_iff_mem (v j) (L k)).mpr jk
      have o := (Submodule.span_singleton_le_iff_mem (v j) (L m)).mpr jm
      have d := branch_expand (finrank_span_singleton y) (fun w => out k ka kb (n w))
      exact d.ge.trans (Submodule.finrank_mono (le_inf (sup_le_sup_right n P) (sup_le_sup_right o P)))
    exact (l.dim a).ge.trans (Submodule.finrank_mono (le_inf (meet k ka kb ek) (meet m ma mb em)))
  have two : finrank ℚ ↥(U k ⊓ U m) = 2 := by
    have g := branch_sup_gt dk dm diff
    have u := Submodule.finrank_sup_add_finrank_inf_eq (U k) (U m)
    omega
  have p := branch_ruling s h nz dk dm (dim t ta tb) (null k) (null m) (null t) two
  by_cases ep : finrank ℚ ↥(U t ⊓ U k) = 2
  · simp [ep,p.mp ep]
  have en : finrank ℚ ↥(U t ⊓ U m) = 2 := Classical.byContradiction fun n => ep (p.mpr n)
  simp [ep,en]

lemma branch_degree [Fintype α] [DecidableRel G.Adj] (s : BranchSpace v Q)
    (l : BranchLines v Q L G) : ∀ a, G.degree a ≤ 3 := by
  classical
  intro a
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
  by_cases z : (G.neighborFinset a).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp z,Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨b,hb⟩ := z
  obtain ⟨f,col⟩ := branch_color s l a b (by simpa using hb)
  have c : ((G.neighborFinset a).erase b).card ≤ (Finset.univ : Finset Bool).card := by
    refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
    intro x hx y hy eq
    obtain ⟨xb,xh⟩ := Finset.mem_erase.mp hx
    obtain ⟨yb,yh⟩ := Finset.mem_erase.mp hy
    have ax : G.Adj a x := by simpa using xh
    have ay : G.Adj a y := by simpa using yh
    by_contra xy
    exact col x y ax.ne.symm xb ay.ne.symm yb (Or.inr ⟨xy,ax,ay⟩) eq
  rw [Finset.card_erase_of_mem hb,Finset.card_univ,Fintype.card_bool] at c
  omega

end Conway99.Correspondence
