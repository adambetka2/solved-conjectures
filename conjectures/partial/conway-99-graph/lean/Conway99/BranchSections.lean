module

public import Conway99.BranchGlue
public import Conway99.BranchPlanes
public import Conway99.BranchRayleigh

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest

variable {V α : Type*} [Fintype V] [DecidableEq V]
  {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {H : Submodule ℚ (V → ℚ)} {S : Finset V}
  {Q : Submodule ℚ (H →ₗ[ℚ] H →ₗ[ℚ] ℚ)} {L : α → Submodule ℚ H}
  {Γ : _root_.SimpleGraph α} {i : V} {f : V → ℚ}

local notation "v" => faceColumn H

lemma branch_section_eval (φ : H →ₗ[ℚ] ℚ) (i : V) :
    ((faceDual H).symm φ).val i = φ (v i) := by
  have e := LinearMap.congr_fun ((faceDual H).apply_symm_apply φ) (v i)
  change ((faceDual H).symm φ).val ⬝ᵥ (v i).val = _ at e
  rw [dotProduct_comm] at e
  exact (faceColumn_pair H i ((faceDual H).symm φ)).symm.trans e

lemma branch_section_patch (l : BranchLines v Q L Γ) (p : f ∈ branchGlue v L)
    {a b : α} (z : v i ≠ 0) (u : v i ∈ L a) (w : v i ∈ L b) (d : a ≠ b) :
    ∃ φ : H →ₗ[ℚ] ℚ, ∀ j, v j ∈ L a ∨ v j ∈ L b → f j = φ (v j) := by
  obtain ⟨A,hA⟩ := p a
  obtain ⟨B,hB⟩ := p b
  have k : A - B ∈ (L a ⊓ L b : Submodule ℚ H).dualAnnihilator := by
    rw [branchGlue_intersection l d z u w]
    refine (Submodule.mem_dualAnnihilator _).mpr fun x m => ?_
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp m
    rw [LinearMap.sub_apply,map_smul,map_smul,← hA i u,← hB i w,sub_self]
  rw [Subspace.dualAnnihilator_inf_eq] at k
  obtain ⟨C,c,D,r,t⟩ := Submodule.mem_sup.mp k
  refine ⟨A-C,fun j q => ?_⟩
  rw [LinearMap.sub_apply]
  rcases q with ma|mb
  · rw [(Submodule.mem_dualAnnihilator _).mp c _ ma,sub_zero,hA j ma]
  have e := LinearMap.congr_fun t (v j)
  rw [LinearMap.add_apply,LinearMap.sub_apply,(Submodule.mem_dualAnnihilator _).mp r _ mb] at e
  rw [hB j mb]
  linarith

variable (s : LineSpace (faceColumn H) Q) (l : BranchLines (faceColumn H) Q L Γ)
  (cover : ∀ i j, i = j ∨ G.Adj i j → ∃ a, (faceColumn H) i ∈ L a ∧ (faceColumn H) j ∈ L a)

omit [DecidableRel G.Adj] in
include s l cover in
lemma branch_section_near (p : f ∈ branchGlue v L) (n : f i ≠ 0) :
    ∃ φ : H →ₗ[ℚ] ℚ, ∀ j, i = j ∨ G.Adj i j → f j = φ (v j) := by
  obtain ⟨a,u,_⟩ := cover i i (.inl rfl)
  obtain ⟨A,hA⟩ := p a
  have z : v i ≠ 0 := by
    intro t
    exact n ((hA i u).trans (by rw [t,map_zero]))
  by_cases d : ∃ b, a ≠ b ∧ v i ∈ L b
  · obtain ⟨b,ab,w⟩ := d
    obtain ⟨φ,hφ⟩ := branch_section_patch l p z u w ab
    refine ⟨φ,fun j e => hφ j ?_⟩
    obtain ⟨c,m,k⟩ := cover i j e
    by_cases ac : a = c
    · exact .inl (ac.symm ▸ k)
    exact .inr ((line_two s l z u w m ab ac).symm ▸ k)
  refine ⟨A,fun j e => hA j ?_⟩
  obtain ⟨c,m,k⟩ := cover i j e
  have ac : a = c := by by_contra t; exact d ⟨c,t,m⟩
  exact ac.symm ▸ k

include s l cover in
lemma branch_section_eigen (m : H = siteModes (eigenspaceF G) S)
    (p : f ∈ branchGlue v L) (n : f i ≠ 0) :
    (G.adjMatrix ℚ *ᵥ f) i = -4 * f i := by
  obtain ⟨φ,hφ⟩ := branch_section_near s l cover p n
  let g := (faceDual H).symm φ
  have q : g.val ∈ siteModes (eigenspaceF G) S := m ▸ g.property
  have r := congrFun ((mem_eigenspaceF_iff _).mp q.1) i
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul] at r
  have t (j : V) (w : i = j ∨ G.Adj i j) : f j = g.val j :=
    (hφ j w).trans (branch_section_eval φ j).symm
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,t i (.inl rfl),← r]
  exact sum_congr rfl fun j w => t j (.inr ((G.mem_neighborFinset _ _).mp w))

include s l cover in
lemma branch_section_mem (h : G.IsSRGWith 99 14 1 2)
    (m : H = siteModes (eigenspaceF G) S) : branchGlue v L ≤ H := by
  intro f p
  have eig := branch_rayleigh h f (fun i n => branch_section_eigen (i := i) s l cover m p n)
  refine m.ge ⟨eig,fun i mi => ?_⟩
  obtain ⟨a,t,_⟩ := cover i i (.inl rfl)
  obtain ⟨φ,k⟩ := p a
  have q : ((faceDual H).symm φ).val ∈ siteModes (eigenspaceF G) S :=
    m ▸ ((faceDual H).symm φ).property
  exact ((k i t).trans (branch_section_eval φ i).symm).trans (q.2 i mi)

include s l cover in
lemma line_section_zero (h : G.IsSRGWith 99 14 1 2)
    (m : H = siteModes (eigenspaceF G) S) (p : f ∈ branchGlue v L)
    (Z : Submodule ℚ H) (d : finrank ℚ Z < finrank ℚ H)
    (supp : ∀ c i, v i ∈ L c → f i ≠ 0 → L c ≤ Z) : f = 0 := by
  by_contra n
  have e := Subspace.finrank_add_finrank_dualAnnihilator_eq Z
  have z : 0 < finrank ℚ Z.dualAnnihilator := by omega
  obtain ⟨φ,nφ⟩ := finrank_pos_iff_exists_ne_zero.mp z
  let g := (faceDual H).symm φ.val
  have ng : g.val ≠ 0 := by
    intro q
    have t : g = 0 := Subtype.ext q
    exact nφ (Subtype.ext ((faceDual H).symm.injective (by simp only [Submodule.coe_zero,map_zero]; exact t)))
  have van (i j : V) (fi : f i ≠ 0) (r : i = j ∨ G.Adj i j) : g.val j = 0 := by
    obtain ⟨c,u,w⟩ := cover i j r
    have y : v j ∈ Z := supp c i u fi w
    exact (branch_section_eval φ.val j).trans
      ((Submodule.mem_dualAnnihilator _).mp φ.property _ y)
  let K := Submodule.span ℚ ({f,g.val} : Set (V → ℚ))
  have rf : f ∈ K := Submodule.subset_span (by simp)
  have rg : g.val ∈ K := Submodule.subset_span (by simp)
  have le : K ≤ eigenspaceF G := by
    have kh : K ≤ H := by
      apply Submodule.span_le.mpr
      intro y t
      rcases (show y = f ∨ y = g.val from t) with rfl|rfl
      · exact branch_section_mem s l cover h m p
      exact g.property
    exact kh.trans (by rw [m]; exact fun _ u => u.1)
  obtain ⟨i,hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra! h
    exact n (funext h)
  obtain ⟨j,hj⟩ : ∃ j, g.val j ≠ 0 := by
    by_contra! h
    exact ng (funext h)
  have step (r t : V) (_ : columnActive K r) (ct : columnActive K t) (adj : G.Adj r t)
      (hr : f r ≠ 0) : f t ≠ 0 := by
    intro ft
    obtain ⟨y,k,b⟩ := ct
    obtain ⟨c,d,rfl⟩ := Submodule.mem_span_pair.mp k
    exact b (by simp [ft,van r t hr (.inr adj)])
  have fj := negative_component (i := i) (j := j) h le (fun k => f k ≠ 0)
    ⟨f,rf,hi⟩ ⟨g.val,rg,hj⟩ step hi
  exact hj (van j j fj (.inl rfl))

include s l cover in
lemma branch_section_no_pair (h : G.IsSRGWith 99 14 1 2)
    (m : H = siteModes (eigenspaceF G) S) {a b : α} (p : f ∈ branchGlue v L)
    (n : f ≠ 0) (sil : ∀ c, c ≠ a → c ≠ b → ∀ i, v i ∈ L c → f i = 0) : False := by
  have d := Submodule.finrank_sup_add_finrank_inf_eq (L a) (L b)
  rw [l.dim a,l.dim b] at d
  have u := s.wide
  refine n (line_section_zero s l cover h m p (L a ⊔ L b) (by omega) ?_)
  intro c i p fi
  by_cases ca : c = a
  · rw [ca]
    exact le_sup_left
  by_cases cb : c = b
  · rw [cb]
    exact le_sup_right
  exact (fi (sil c ca cb i p)).elim

variable [Fintype α] [DecidableEq α] [DecidableRel Γ.Adj]

theorem line_sections (h : G.IsSRGWith 99 14 1 2) (m : H = siteModes (eigenspaceF G) S)
    (s : LineSpace v Q) (l : BranchLines v Q L Γ)
    (sp : ∀ a, Submodule.span ℚ {x | ∃ i, v i = x ∧ v i ∈ L a} = L a)
    (cover : ∀ i j, i = j ∨ G.Adj i j → ∃ a, v i ∈ L a ∧ v j ∈ L a) :
    2 * Fintype.card α ≤ finrank ℚ H + Γ.edgeFinset.card ∧ (∀ i, 2 ≤ Γ.degree i) ∧
      (∀ i j, Γ.Adj i j → Γ.degree i = 2 → Γ.degree j = 2 → False) := by
  have acover : ∀ i, ∃ a, v i ∈ L a := by
    intro i
    obtain ⟨a,u,_⟩ := cover i i (.inl rfl)
    exact ⟨a,u⟩
  have r := branchGlue_rank l acover sp
  have t := Submodule.finrank_mono (branch_section_mem s l cover h m)
  refine ⟨r.trans (Nat.add_le_add_right t _),?_,?_⟩
  · intro a
    by_contra! d
    obtain ⟨f,p,n,z⟩ := branchGlue_single (a := a) l acover sp (by omega)
    exact branch_section_no_pair (a := a) (b := a) s l cover h m p n (fun c q _ => z c q)
  intro a b adj da db
  obtain ⟨f,p,n,z⟩ := branchGlue_pair l acover sp adj da db
  exact branch_section_no_pair s l cover h m p n z

theorem branch_sections (h : G.IsSRGWith 99 14 1 2) (m : H = siteModes (eigenspaceF G) S)
    (s : BranchSpace v Q) (l : BranchLines v Q L Γ)
    (sp : ∀ a, Submodule.span ℚ {x | ∃ i, v i = x ∧ v i ∈ L a} = L a)
    (cover : ∀ i j, i = j ∨ G.Adj i j → ∃ a, v i ∈ L a ∧ v j ∈ L a) :
    2 * Fintype.card α ≤ 5 + Γ.edgeFinset.card ∧ (∀ i, 2 ≤ Γ.degree i) ∧
      (∀ i j, Γ.Adj i j → Γ.degree i = 2 → Γ.degree j = 2 → False) := by
  simpa only [s.dim] using line_sections h m s.toLineSpace l sp cover

end Conway99.Correspondence
