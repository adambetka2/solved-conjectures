module

public import Gromov.CurvedNonlinear.Tools.Precision

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Differential.Growth

open Gromov.Curved.Descent Gromov.Curved.Conormal

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    {p : A →+* K} {N W : Submodule A M}

omit [Algebra K A] [Module K M] [IsScalarTower K A M] in
theorem strictly_decreasing [IsNoetherianRing A] [Module.Finite A M]
    (hp : (RingHom.ker p).IsPrime)
    (h : ∀ i : ℕ, ¬(RingHom.ker p ^ i • W) ≤ sat N hp) (i : ℕ) :
    ¬(RingHom.ker p ^ i • W) ≤ N ⊔ RingHom.ker p ^ (i+1) • W := by
  intro he
  rw [pow_succ',Submodule.mul_smul] at he
  exact h i (Local.eliminate hp (IsNoetherian.noetherian _) le_rfl
    (le_sup_right.trans (le_sat _ _)) (he.trans (le_sat _ _)))

def sample (p : A →+* K) (N W : Submodule A M) (d : ℕ) :=
  (W.map (N ⊔ RingHom.ker p ^ d • ⊤).mkQ).restrictScalars K

set_option maxHeartbeats 650000 in
theorem lower [IsNoetherianRing A] [Module.Finite A M]
    (hs : ∀ t, p (algebraMap K A t) = t) (hn : N ≤ W)
    (h : ∀ i : ℕ, ¬(RingHom.ker p ^ i • W) ≤ sat N (RingHom.ker_isPrime p)) :
    ∃ c : ℕ, ∀ d : ℕ, d ≤ Module.finrank K (sample p N W d) + c := by
  let J := RingHom.ker p
  obtain ⟨c,hc⟩ := Precision.window J W (Module.Finite.fg_top (R := A) (M := M))
  refine ⟨c,fun d => ?_⟩
  let B : Submodule A M := N ⊔ J ^ d • ⊤
  have : Module.Finite K (M ⧸ (J ^ d • (⊤ : Submodule A M))) := Fiber.finite_jets hs d
  have hf : Module.Finite K (M ⧸ B) :=
    Module.Finite.of_surjective ((Submodule.factor (le_sup_right :
      J ^ d • (⊤ : Submodule A M) ≤ B)).restrictScalars K) (Submodule.factor_surjective le_sup_right)
  let L (i : ℕ) := ((J ^ i • W).map B.mkQ).restrictScalars K
  have hlt : ∀ i, i+c < d → L (i+1) < L i := by
    intro i hi
    apply (Submodule.restrictScalars_lt K).mpr
    refine lt_of_le_not_ge (Submodule.map_mono
      (Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_succ i)) le_rfl)) ?_
    intro he
    have hu := Submodule.comap_mono (f := B.mkQ) he
    rw [Submodule.comap_map_mkQ,Submodule.comap_map_mkQ] at hu
    apply strictly_decreasing (RingHom.ker_isPrime p) h i
    intro x hx
    have hx' : x ∈ W := (show J ^ i • W ≤ W from
      Submodule.smul_le.mpr fun a _ _ hy => W.smul_mem a hy) hx
    obtain ⟨z,hz,w,hw,hzw⟩ := Submodule.mem_sup.mp (hu (Submodule.mem_sup_right hx))
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hz
    have hw' : w ∈ W := (show J ^ (i+1) • W ≤ W from
      Submodule.smul_le.mpr fun a _ _ hy => W.smul_mem a hy) hw
    have hb' : b ∈ W := by
      rw [← hzw,← hab] at hx'
      exact (W.add_mem_iff_right (hn ha)).mp ((W.add_mem_iff_left hw').mp hx')
    have hh := hc (i+1) ⟨Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_rfl hb,hb'⟩
    rw [← hzw,← hab,add_assoc]
    exact Submodule.add_mem_sup ha (Submodule.add_mem _ hh hw)
  have he (i : ℕ) (hi : i ≤ d-c) :
      Module.finrank K (L i) + i ≤ Module.finrank K (L 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := Submodule.finrank_lt_finrank_of_lt (hlt i (by omega))
      have ht := ih (by omega)
      omega
  have hl : L 0 = sample p N W d := by
    simp only [L,pow_zero,one_smul]
    rfl
  have hh := he (d-c) le_rfl
  rw [hl] at hh
  exact Nat.sub_le_iff_le_add.mp ((Nat.le_add_left _ _).trans hh)

end Gromov.Differential.Growth
end
