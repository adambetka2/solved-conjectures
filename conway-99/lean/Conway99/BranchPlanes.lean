module

public import Conway99.BranchForm

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module

variable {V W α : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {v : V → W} {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {L : α → Submodule ℚ W} {G : _root_.SimpleGraph α}
  {A C T : Submodule ℚ W} {B : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {n : ℕ} {p : W}

lemma branch_sup_gt (da : finrank ℚ A = n) (dc : finrank ℚ C = n) (ne : A ≠ C) :
    n < finrank ℚ (A ⊔ C : Submodule ℚ W) := by
  by_contra! h
  exact ne ((Submodule.eq_of_le_of_finrank_le le_sup_left (h.trans da.ge)).trans
    (Submodule.eq_of_le_of_finrank_le le_sup_right (h.trans dc.ge)).symm)

lemma branch_extend (da : finrank ℚ A = n) (ta : A ≤ T) (td : finrank ℚ T ≤ n + 1)
    (pt : p ∈ T) (pa : p ∉ A) : A ⊔ Submodule.span ℚ {p} = T := by
  have h : A < A ⊔ Submodule.span ℚ {p} := lt_of_le_not_ge le_sup_left
    (fun e => pa (e (Submodule.mem_sup_right (Submodule.subset_span (by simp)))))
  have u := Submodule.finrank_lt_finrank_of_lt h
  exact Submodule.eq_of_le_of_finrank_le
    (sup_le ta ((Submodule.span_singleton_le_iff_mem p T).mpr pt)) (by omega)

omit [Module.Finite ℚ W] in
lemma branch_outside (nla : ¬ T ≤ A) (nlc : ¬ T ≤ C) :
    ∃ x ∈ T, x ∉ A ∧ x ∉ C := by
  obtain ⟨x,hx,ax⟩ : ∃ x ∈ T, x ∉ A := by by_contra! no; exact nla no
  obtain ⟨y,hy,cy⟩ : ∃ y ∈ T, y ∉ C := by by_contra! no; exact nlc no
  by_cases cx : x ∈ C
  · by_cases ay : y ∈ A
    · exact ⟨x+y,T.add_mem hx hy,fun h => ax (by simpa using A.sub_mem h ay),
        fun h => cy (by simpa using C.sub_mem h cx)⟩
    exact ⟨y,hy,ay,cy⟩
  exact ⟨x,hx,ax,cx⟩

lemma branch_hyperplanes (s : ∀ x y, B x y = B y x)
    (da : finrank ℚ A = n) (dc : finrank ℚ C = n) (ne : A ≠ C)
    (td : finrank ℚ T ≤ n + 1) (ta : A ≤ T) (tc : C ≤ T)
    (za : ∀ x ∈ A, B x x = 0) (zc : ∀ x ∈ C, B x x = 0)
    (pt : p ∈ T) (pa : p ∉ A) (pc : p ∉ C) (zp : B p p = 0) :
    ∀ x ∈ T, B x x = 0 := by
  have e : A ⊔ C = T :=
    Submodule.eq_of_le_of_finrank_le (sup_le ta tc) (td.trans (branch_sup_gt da dc ne))
  have ort (a : W) (ha : a ∈ A) : B a p = 0 := by
    by_cases h : a ∈ C
    · obtain ⟨x,hx,y,hy,xy⟩ := Submodule.mem_sup.mp (e.symm ▸ pt : p ∈ A ⊔ C)
      rw [← xy,map_add,branch_polar s za ha hx,branch_polar s zc h hy,add_zero]
    have at' : a ∈ C ⊔ Submodule.span ℚ {p} := by rw [branch_extend dc tc td pt pc]; exact ta ha
    obtain ⟨c,hc,y,hy,rfl⟩ := Submodule.mem_sup.mp at'
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have r0 : r ≠ 0 := fun h0 => h (by simpa [h0] using hc)
    have z := za _ ha
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      zp,zc c hc,s p c] at z ⊢
    have : B c p = 0 := (mul_eq_zero.mp (show r * B c p = 0 by linarith)).resolve_left r0
    simp [this]
  intro x hx
  rw [← branch_extend da ta td pt pa] at hx
  obtain ⟨a,ha,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp [map_add,za a ha,ort a ha,s p a,zp]

lemma line_exclude (s : LineSpace v Q) (l : BranchLines v Q L G)
    {a b : α} (ab : a ≠ b) {T : Submodule ℚ W} (td : finrank ℚ T ≤ 3)
    (hit : ∃ i, v i ≠ 0 ∧ v i ∈ T) (ta : L a ≤ T) (tb : L b ≤ T)
    (pt : p ∈ T) (pa : p ∉ L a) (pb : p ∉ L b) (zp : ∀ B ∈ Q, B p p = 0) : False := by
  have ne := l.inj.ne ab
  have e := (branch_sup_gt (l.dim a) (l.dim b) ne).trans_le (Submodule.finrank_mono (sup_le ta tb))
  refine s.plane T (by omega) hit fun B h =>
    branch_hyperplanes (s.symm B h) (l.dim a) (l.dim b) ne td ta tb (l.null B h a)
      (l.null B h b) pt pa pb (zp B h)

lemma line_planar (s : LineSpace v Q) (l : BranchLines v Q L G) {a b c : α}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {T : Submodule ℚ W}
    (td : finrank ℚ T ≤ 3) (hit : ∃ i, v i ≠ 0 ∧ v i ∈ T)
    (ta : L a ≤ T) (tb : L b ≤ T) (tc : L c ≤ T) : False := by
  have nle (d : α) (nd : d ≠ c) : ¬ L c ≤ L d := fun h =>
    nd (l.inj (Submodule.eq_of_le_of_finrank_le h (by rw [l.dim,l.dim])).symm)
  obtain ⟨x,hx,ax,bx⟩ := branch_outside (nle a ac) (nle b bc)
  exact line_exclude s l ab td hit ta tb (tc hx) ax bx (fun B h => l.null B h c x hx)

lemma line_two (s : LineSpace v Q) (l : BranchLines v Q L G)
    {a b c : α} {i : V} (z : v i ≠ 0) (ha : v i ∈ L a) (hb : v i ∈ L b)
    (hc : v i ∈ L c) (ab : a ≠ b) (ac : a ≠ c) : b = c := by
  have t (d : α) (h : v i ∈ L d) : L d ≤ branchTangent Q (v i) :=
    fun _ m B r => branch_polar (s.symm B r) (l.null B r d) h m
  by_contra bc
  exact line_planar s l ab ac bc (s.tangent i z) ⟨i,z,t a ha ha⟩ (t a ha) (t b hb) (t c hc)

lemma branch_exclude (s : BranchSpace v Q) (l : BranchLines v Q L G)
    {a b : α} (ab : a ≠ b) {T : Submodule ℚ W} (td : finrank ℚ T ≤ 3)
    (hit : ∃ i, v i ≠ 0 ∧ v i ∈ T) (ta : L a ≤ T) (tb : L b ≤ T)
    (pt : p ∈ T) (pa : p ∉ L a) (pb : p ∉ L b) (zp : ∀ B ∈ Q, B p p = 0) : False :=
  line_exclude s.toLineSpace l ab td hit ta tb pt pa pb zp

lemma branch_planar (s : BranchSpace v Q) (l : BranchLines v Q L G) {a b c : α}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {T : Submodule ℚ W}
    (td : finrank ℚ T ≤ 3) (hit : ∃ i, v i ≠ 0 ∧ v i ∈ T)
    (ta : L a ≤ T) (tb : L b ≤ T) (tc : L c ≤ T) : False :=
  line_planar s.toLineSpace l ab ac bc td hit ta tb tc

lemma branch_two (s : BranchSpace v Q) (l : BranchLines v Q L G)
    {a b c : α} {i : V} (z : v i ≠ 0) (ha : v i ∈ L a) (hb : v i ∈ L b)
    (hc : v i ∈ L c) (ab : a ≠ b) (ac : a ≠ c) : b = c :=
  line_two s.toLineSpace l z ha hb hc ab ac

end Conway99.Correspondence
