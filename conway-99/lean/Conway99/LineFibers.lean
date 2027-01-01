module

public import Conway99.BranchPlanes

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module

variable {W : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {K : Submodule ℚ W → Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {T M N : Submodule ℚ W} {x y z p : W}

variable (km : ∀ T B, B ∈ K T ↔ B ∈ Q ∧ ∀ x ∈ T, ∀ y ∈ T, B x y = 0)
  (sym : ∀ B ∈ Q, ∀ x y, B x y = B y x)
  (kr : ∀ T : Submodule ℚ W, finrank ℚ T = 5 → ∀ x, x ∉ T → ∀ B ∈ K T, (∀ y ∈ T, B x y = 0) → B = 0)
  (td : finrank ℚ T = 5) (tk : finrank ℚ (K T) = 4)

include kr td tk in
lemma line_fiber_small (nx : x ∉ T) :
    finrank ℚ (T ⊓ branchTangent (K T) x : Submodule ℚ W) ≤ 1 := by
  let F : (W →ₗ[ℚ] W →ₗ[ℚ] ℚ) →ₗ[ℚ] Dual ℚ W := LinearMap.applyₗ x
  let D := T.dualAnnihilator
  let R := (K T).map F
  have zero : ∀ B ∈ K T, F B ∈ D → B = 0 :=
    fun B m b => kr T td x nx B m ((Submodule.mem_dualAnnihilator _).mp b)
  have ker : (K T) ⊓ LinearMap.ker F = ⊥ := by
    refine eq_bot_iff.mpr fun B b => zero B b.1 ?_
    rw [LinearMap.mem_ker.mp b.2]
    exact D.zero_mem
  have inter : R ⊓ D = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨B,m,rfl⟩,b⟩
    rw [zero B m b,map_zero]
    exact Submodule.zero_mem _
  have incl : R ⊔ D ≤ (T ⊓ branchTangent (K T) x : Submodule ℚ W).dualAnnihilator := by
    apply sup_le
    · rintro _ ⟨B,m,rfl⟩
      exact (Submodule.mem_dualAnnihilator _).mpr fun _ a => a.2 B m
    intro f h
    exact (Submodule.mem_dualAnnihilator _).mpr fun y a =>
      (Submodule.mem_dualAnnihilator _).mp h y a.1
  have a := Submodule.finrank_mono incl
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq T
  have c := Subspace.finrank_add_finrank_dualAnnihilator_eq (T ⊓ branchTangent (K T) x)
  have d := Submodule.finrank_sup_add_finrank_inf_eq R D
  rw [inter,finrank_bot] at d
  have e := restrict_rank (K T) F
  rw [ker,finrank_bot] at e
  change finrank ℚ T + finrank ℚ D = finrank ℚ W at b
  change finrank ℚ R + 0 = finrank ℚ (K T) at e
  omega

include kr td tk in
lemma line_fiber_le (nx : x ∉ T) (ny : y ≠ 0)
    (hy : y ∈ T ⊓ branchTangent (K T) x) (my : y ∈ M) :
    (T ⊓ branchTangent (K T) x : Submodule ℚ W) ≤ M := by
  have u := (Submodule.span_singleton_le_iff_mem _ _).mpr hy
  have e := Submodule.eq_of_le_of_finrank_le u (by
    rw [finrank_span_singleton ny]
    exact line_fiber_small kr td tk nx)
  exact e.ge.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr my)

omit [Module.Finite ℚ W] in
include km sym in
lemma line_fiber_diff (xy : x - y ∈ T) (xz : x - z ∈ T)
    (yn : ∀ B ∈ Q, B y y = 0) (zn : ∀ B ∈ Q, B z z = 0) :
    y-z ∈ T ⊓ branchTangent (K T) x := by
  refine ⟨by simpa using T.sub_mem xz xy,fun B m => ?_⟩
  obtain ⟨b,h⟩ := (km T B).mp m
  have u := h _ xy _ xy
  have w := h _ xz _ xz
  simp only [map_sub,LinearMap.sub_apply,yn B b,zn B b,sym B b y x,sym B b z x] at u w ⊢
  linarith

include kr td tk in
lemma line_fiber_shared {V : Submodule ℚ W} (sub : V ⊓ T = ⊥) (d : finrank ℚ V ≤ 1) :
    ∃ E : Submodule ℚ W, finrank ℚ E ≤ finrank ℚ V ∧
      ∀ y ∈ V, y ≠ 0 → (T ⊓ branchTangent (K T) y : Submodule ℚ W) ≤ E := by
  by_cases z : V = ⊥
  · rw [z]
    exact ⟨⊥,le_rfl,fun _ h n => (n h).elim⟩
  obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  have nx : x ∉ T := fun h => n (show x ∈ (⊥ : Submodule ℚ W) from
    sub ▸ (show x ∈ V ⊓ T from ⟨m,h⟩))
  have s := (Submodule.span_singleton_le_iff_mem _ _).mpr m
  have eq := Submodule.eq_of_le_of_finrank_le s (by rw [finrank_span_singleton n]; exact d)
  have size := finrank_span_singleton (K := ℚ) n
  rw [eq] at size
  refine ⟨T ⊓ branchTangent (K T) x,by rw [size]; exact line_fiber_small kr td tk nx,?_⟩
  intro y u ny w p
  have k := Submodule.mem_span_singleton.mp (show y ∈ Submodule.span ℚ {x} from eq.ge u)
  obtain ⟨r,rfl⟩ := k
  have nr : r ≠ 0 := by intro e; exact ny (by rw [e,zero_smul])
  refine ⟨p.1,fun B b => ?_⟩
  have a := p.2 B b
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul] at a
  exact (mul_eq_zero.mp a).resolve_left nr

include td in
lemma line_fiber_top (hd : finrank ℚ W = 7) (dm : finrank ℚ M = 2)
    (mt : M ⊓ T = ⊥) : M ⊔ T = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have a := Submodule.finrank_sup_add_finrank_inf_eq M T
  rw [mt,finrank_bot] at a
  omega

include km sym kr td tk in
lemma line_fiber_plane (hd : finrank ℚ W = 7) (dm : finrank ℚ M = 2)
    (dn : finrank ℚ N = 2) (mn : M ≠ N)
    (mt : M ⊓ T = ⊥) (nt : N ⊓ T = ⊥)
    (nm : ∀ B ∈ Q, ∀ x ∈ M, B x x = 0) (nn : ∀ B ∈ Q, ∀ x ∈ N, B x x = 0) :
    ∃ Z : Submodule ℚ W, finrank ℚ Z ≤ 2 ∧
      ∀ x ∉ T, (T ⊓ branchTangent (K T) x : Submodule ℚ W) ≤ Z := by
  have m := line_fiber_top td hd dm mt
  have n := line_fiber_top td hd dn nt
  have vs : (M ⊓ N : Submodule ℚ W) ⊓ T = ⊥ := by rw [inf_right_comm,mt,bot_inf_eq]
  have sum := Submodule.finrank_sup_add_finrank_inf_eq M N
  have v := branch_sup_gt dm dn mn
  obtain ⟨E,ed,ex⟩ := line_fiber_shared kr td tk vs (by omega)
  let D := (M ⊔ N : Submodule ℚ W) ⊓ T
  have top : (M ⊔ N : Submodule ℚ W) ⊔ T = ⊤ :=
    top_unique (m.ge.trans (sup_le_sup_right le_sup_left T))
  have ds := Submodule.finrank_sup_add_finrank_inf_eq (M ⊔ N) T
  rw [top,finrank_top] at ds
  have de := Submodule.finrank_sup_add_finrank_inf_eq D E
  refine ⟨D ⊔ E,by unfold D at *; omega,?_⟩
  intro x nx
  obtain ⟨y,ym,u,ut,a⟩ := Submodule.mem_sup.mp (show x ∈ M ⊔ T by rw [m]; trivial)
  obtain ⟨z,zn,w,wt,b⟩ := Submodule.mem_sup.mp (show x ∈ N ⊔ T by rw [n]; trivial)
  have xy : x-y ∈ T := by rw [← a,add_sub_cancel_left]; exact ut
  have xz : x-z ∈ T := by rw [← b,add_sub_cancel_left]; exact wt
  by_cases eq : y = z
  · subst z
    have ny : y ≠ 0 := by intro e; exact nx (by simpa [e] using xy)
    refine le_trans ?_ ((ex y ⟨ym,zn⟩ ny).trans le_sup_right)
    intro p hp
    refine ⟨hp.1,fun B r => ?_⟩
    have k := ((km T B).mp r).2 _ xy _ hp.1
    rw [map_sub,LinearMap.sub_apply,hp.2 B r,zero_sub,neg_eq_zero] at k
    exact k
  have h := line_fiber_diff km sym xy xz (fun B r => nm B r y ym) (fun B r => nn B r z zn)
  refine (line_fiber_le kr td tk nx (sub_ne_zero.mpr eq) h (M := D) ?_).trans le_sup_left
  exact ⟨Submodule.sub_mem _ (Submodule.mem_sup_left ym) (Submodule.mem_sup_right zn),h.1⟩

end Conway99.Correspondence
