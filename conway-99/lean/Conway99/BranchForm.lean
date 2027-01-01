module

public import Conway99.BranchSpace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest

variable {V W α : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

  {v : V → W} {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {L : α → Submodule ℚ W} {G : _root_.SimpleGraph α}

omit [Module.Finite ℚ W] in
lemma branch_polar {B : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} (s : ∀ x y, B x y = B y x)
    {T : Submodule ℚ W} (n : ∀ x ∈ T, B x x = 0) {x y : W} (a : x ∈ T) (b : y ∈ T) :
    B x y = 0 := by
  have e := n _ (T.add_mem a b)
  simp only [map_add,LinearMap.add_apply,n x a,n y b,s y x] at e
  linarith

lemma branch_tangent_rank (Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)) (x : W) :
    finrank ℚ (branchTangent Q x) + finrank ℚ Q =
      finrank ℚ W + finrank ℚ ↥(Q ⊓ LinearMap.ker (LinearMap.applyₗ (R := ℚ) (M₂ := Dual ℚ W) x)) := by
  let f : (W →ₗ[ℚ] W →ₗ[ℚ] ℚ) →ₗ[ℚ] Dual ℚ W := LinearMap.applyₗ x
  have e : (Q.map f).dualCoannihilator = branchTangent Q x := by
    ext y
    rw [Submodule.mem_dualCoannihilator]
    constructor
    · exact fun h B b => h _ ⟨B,b,rfl⟩
    rintro h _ ⟨B,b,rfl⟩
    exact h B b
  have a := Subspace.finrank_add_finrank_dualCoannihilator_eq (Q.map f)
  rw [e] at a
  have b := restrict_rank Q f
  change _ = _ + finrank ℚ ↥(Q ⊓ LinearMap.ker f)
  omega

lemma branch_project (s : BranchSpace v Q) (l : BranchLines v Q L G)
    {a b : α} {i : V} (_z : v i ≠ 0) (ha : v i ∈ L a) (hb : v i ∈ L b) (ab : a ≠ b) :
    ∃ B ∈ Q, B ≠ 0 ∧ B (v i) = 0 := by
  have u (c : α) (m : v i ∈ L c) : L c ≤ branchTangent Q (v i) := by
    intro x h B q
    exact branch_polar (s.symm B q) (l.null B q c) m h
  have d : 3 ≤ finrank ℚ (branchTangent Q (v i)) := by
    by_contra! h
    have e (c : α) (m : v i ∈ L c) := Submodule.eq_of_le_of_finrank_le (u c m)
      (by rw [l.dim c]; omega)
    exact ab (l.inj ((e a ha).trans (e b hb).symm))
  let f : (W →ₗ[ℚ] W →ₗ[ℚ] ℚ) →ₗ[ℚ] Dual ℚ W := LinearMap.applyₗ (v i)
  have e := branch_tangent_rank Q (v i)
  rw [s.dim,s.size] at e
  have nz : Q ⊓ LinearMap.ker f ≠ ⊥ := by
    intro n
    change _ = _ + finrank ℚ ↥(Q ⊓ LinearMap.ker f) at e
    rw [n,finrank_bot] at e
    omega
  obtain ⟨B,p,k⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  exact ⟨B,p.1,k,p.2⟩

end Conway99.Correspondence
