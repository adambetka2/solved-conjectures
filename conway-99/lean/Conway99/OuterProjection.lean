module

public import Conway99.RationalSurfaces

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module

variable {F V : Type*} [Fintype F] (H : Submodule ℚ (F → ℚ))

def facePair : (F → ℚ) →ₗ[ℚ] (H →ₗ[ℚ] ℚ) where
  toFun u :=
    { toFun := fun v => u ⬝ᵥ v.val
      map_add' := by intro a b; exact dotProduct_add _ _ _
      map_smul' := by intro r v; exact dotProduct_smul _ _ _ }
  map_add' := by intro a b; ext v; exact add_dotProduct _ _ _
  map_smul' := by intro r a; ext v; exact smul_dotProduct _ _ _

noncomputable def faceDual : H ≃ₗ[ℚ] (H →ₗ[ℚ] ℚ) := by
  let L := (facePair H).comp H.subtype
  have i : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro u hu
    have e : ∑ f, u.val f ^ 2 = 0 := by
      have h := LinearMap.congr_fun hu u
      change u.val ⬝ᵥ u.val = 0 at h
      simpa only [dotProduct, sq] using h
    have z := (sum_eq_zero_iff_of_nonneg fun f _ => sq_nonneg (u.val f)).mp e
    ext f
    exact sq_eq_zero_iff.mp (z f (mem_univ f))
  have d : finrank ℚ H = finrank ℚ (H →ₗ[ℚ] ℚ) := by
    rw [finrank_linearMap ℚ ℚ, finrank_self, mul_one]
  exact LinearEquiv.ofBijective L
    ⟨i, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp i⟩

noncomputable def faceProject : (F → ℚ) →ₗ[ℚ] H :=
  (faceDual H).symm.toLinearMap.comp (facePair H)

lemma faceProject_fix : (faceProject H).comp H.subtype = LinearMap.id := by
  apply LinearMap.ext
  intro u
  exact (faceDual H).symm_apply_apply u

variable [DecidableEq F]

noncomputable def faceColumn (f : F) : H := faceProject H (Pi.single f 1)

noncomputable def faceMass (f : F) : ℚ := (faceColumn H f).val f

lemma faceColumn_pair (f : F) (u : H) :
    ∑ g, (faceColumn H f).val g * u.val g = u.val f := by
  have e := LinearMap.congr_fun ((faceDual H).apply_symm_apply
    (facePair H (Pi.single f 1))) u
  change (faceColumn H f).val ⬝ᵥ u.val = Pi.single f (1 : ℚ) ⬝ᵥ u.val at e
  simpa [dotProduct, Pi.single_apply] using e

lemma faceMass_energy (f : F) : ∑ g, (faceColumn H f).val g ^ 2 = faceMass H f := by
  simpa only [faceMass, sq] using faceColumn_pair H f (faceColumn H f)

lemma faceMass_nonneg (f : F) : 0 ≤ faceMass H f := by
  rw [← faceMass_energy]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma faceMass_le (f : F) : faceMass H f ≤ 1 := by
  have h : faceMass H f ^ 2 ≤ ∑ g, (faceColumn H f).val g ^ 2 :=
    single_le_sum (f := fun g => (faceColumn H f).val g ^ 2) (fun _ _ => sq_nonneg _) (mem_univ f)
  rw [faceMass_energy] at h
  nlinarith [sq_nonneg (faceMass H f - 1)]

lemma faceMass_eval (f : F) (u : H) :
    u.val f ^ 2 ≤ faceMass H f * ∑ g, u.val g ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (faceColumn H f).val u.val
  rwa [faceColumn_pair, faceMass_energy] at h

lemma faceMass_sum : ∑ f, faceMass H f = (finrank ℚ H : ℚ) := by
  have e := LinearMap.trace_comp_comm' (faceProject H) H.subtype
  rw [faceProject_fix, LinearMap.trace_id, LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ F)] at e
  simpa only [Matrix.trace, diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, LinearMap.comp_apply, Submodule.subtype_apply, faceMass, faceColumn] using e

def cornerCharge (s c : ℚ) : ℚ := 2 * c / (s * (s - (s - 2) * c))

lemma cornerCharge_bound {s p c t : ℚ} (hs : 2 ≤ s) (hc : 0 ≤ c) (hu : c ≤ 1)
    (ht : 0 ≤ t) (h : p^2 ≤ c*t) :
    4*p + (s-2)*p^2 ≤ s*(t + 2*cornerCharge s c) := by
  have sp : 0 < s := by linarith
  have dp : 0 < s - (s-2)*c := by nlinarith
  rcases hc.eq_or_lt with z | cp
  · subst c
    have e : p = 0 := by nlinarith
    simpa [e, cornerCharge] using mul_nonneg sp.le ht
  have ce : s * (t + 2 * cornerCharge s c) = s*t + 4*c/(s-(s-2)*c) := by
    unfold cornerCharge
    field_simp
    ring
  rw [ce, ← sub_le_iff_le_add', le_div_iff₀ dp]
  apply le_of_mul_le_mul_left _ cp
  nlinarith only [sq_nonneg ((s-(s-2)*c)*p-2*c),
    mul_nonneg (mul_pos sp dp).le (sub_nonneg.mpr h)]

variable [DecidableEq V] (v : F → Finset V) (L : V → Submodule ℚ (F → ℚ))

def faceSlice (x : V) (u : F → ℚ) : F → ℚ := fun f => if x ∈ v f then u f else 0

lemma faceSlice_energy (f : F) (ov : ∀ g, g ≠ f → (v f ∩ v g).card ≤ 2) :
    ∑ x ∈ v f, ∑ g, faceSlice v x (faceColumn H f).val g ^ 2 ≤
      2 * faceMass H f + ((v f).card - (2 : ℚ)) * faceMass H f ^ 2 := by
  let a := (faceColumn H f).val
  have r (g : F) :
      ∑ x ∈ v f, faceSlice v x a g ^ 2 = ((v f ∩ v g).card : ℚ) * a g ^ 2 := by
    simp only [faceSlice, ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter]
    rw [show (v f).filter (fun x => x ∈ v g) = v f ∩ v g by ext; simp, sum_const, nsmul_eq_mul]
  rw [sum_comm]
  change ∑ g, ∑ x ∈ v f, faceSlice v x a g ^ 2 ≤ _
  simp_rw [r]
  rw [← sum_erase_add _ _ (mem_univ f), inter_self]
  have z : ∑ g ∈ univ.erase f, ((v f ∩ v g).card : ℚ) * a g ^ 2 ≤
      2 * ∑ g ∈ univ.erase f, a g ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun g hg => mul_le_mul_of_nonneg_right
      (by exact_mod_cast ov g (mem_erase.mp hg).1) (sq_nonneg _)
  have e : ∑ g ∈ univ.erase f, a g ^ 2 + a f ^ 2 = faceMass H f := by
    rw [sum_erase_add _ _ (mem_univ f)]
    exact faceMass_energy H f
  change _ ≤ 2 * faceMass H f + _ * (a f)^2
  linarith only [e,z]

lemma faceMass_charge (f : F) (sz : 2 ≤ (v f).card)
    (ov : ∀ g, g ≠ f → (v f ∩ v g).card ≤ 2)
    (loc : ∀ x ∈ v f, ∀ u : H, faceSlice v x u.val ∈ L x) :
    faceMass H f ≤ ∑ x ∈ v f, cornerCharge (v f).card (faceMass (L x) f) := by
  let s : ℚ := (v f).card
  let p := faceMass H f
  have hs : 2 ≤ s := by unfold s; exact_mod_cast sz
  have sp : 0 < s := by linarith
  let t (x : V) := ∑ g, faceSlice v x (faceColumn H f).val g ^ 2
  have b (x : V) (hx : x ∈ v f) :
      4*p + (s-2)*p^2 ≤ s * (t x + 2*cornerCharge s (faceMass (L x) f)) := by
    refine cornerCharge_bound hs (faceMass_nonneg _ _) (faceMass_le _ _)
      (sum_nonneg fun _ _ => sq_nonneg _) ?_
    have a := faceMass_eval (L x) f ⟨_, loc x hx (faceColumn H f)⟩
    change (faceSlice v x (faceColumn H f).val f)^2 ≤ _ * t x at a
    rwa [show faceSlice v x (faceColumn H f).val f = p by simp [faceSlice, hx, p, faceMass]] at a
  have e := sum_le_sum b
  rw [sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib, ← mul_sum] at e
  have r : 4*p + (s-2)*p^2 ≤ (∑ x ∈ v f, t x) +
      2 * ∑ x ∈ v f, cornerCharge s (faceMass (L x) f) := le_of_mul_le_mul_left e sp
  have a : ∑ x ∈ v f, t x ≤ 2*p + (s-2)*p^2 := faceSlice_energy H v f ov
  change p ≤ ∑ x ∈ v f, cornerCharge s (faceMass (L x) f)
  linarith only [a,r]

theorem projected_face_bound (o : Finset V) (b : V → ℚ)
    (sub : ∀ f, v f ⊆ o) (sz : ∀ f, 2 ≤ (v f).card)
    (ov : ∀ f g, g ≠ f → (v f ∩ v g).card ≤ 2)
    (loc : ∀ x ∈ o, ∀ u : H, faceSlice v x u.val ∈ L x)
    (cap : ∀ x ∈ o, ∑ f with x ∈ v f, cornerCharge (v f).card (faceMass (L x) f) ≤ b x) :
    (finrank ℚ H : ℚ) ≤ ∑ x ∈ o, b x := by
  rw [← faceMass_sum]
  refine le_trans ?_ (sum_le_sum cap)
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro f _
  have e : o.filter (fun x => x ∈ v f) = v f := by
    ext x
    exact mem_filter.trans ⟨And.right, fun h => ⟨sub f h,h⟩⟩
  rw [← sum_filter, e]
  exact faceMass_charge H v L f (sz f) (ov f) fun x hx => loc x (sub f hx)

end Conway99.Correspondence
