module

public import Gromov.CurvedNonlinear.Tools.HorizontalGap

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

open Gromov.CurvedNonlinear.Characteristic.Frame Relations Module

variable {n q : ℕ} {K : Type} [Field K] (p : Pol n q →+* K)

abbrev specialised :=
  Specialization.image (MvPolynomial.map p) (Graded.leading n q)

def slotIdeal (s : SymSlot n) : Ideal (Symb n q) :=
  ((specialised p).colon {Pi.single s 1}).comap (MvPolynomial.map p)

def slotRadical (s : SymSlot n) := (slotIdeal p s).radical

lemma slot_power (s : SymSlot n) (G : Symb n q) :
    G ∈ slotRadical p s ↔ ∃ k : ℕ, 0 < k ∧
      (MvPolynomial.map p G)^k • Pi.single s 1 ∈ specialised p := by
  rw [slotRadical,Ideal.mem_radical_iff]
  constructor
  · rintro ⟨k,hk⟩
    have hh := (slotIdeal p s).mul_mem_right G hk
    rw [← pow_succ,slotIdeal,Ideal.mem_comap,map_pow,Submodule.mem_colon_singleton] at hh
    exact ⟨k+1,Nat.succ_pos _,hh⟩
  · rintro ⟨k,_,hk⟩
    exact ⟨k,by rw [slotIdeal,Ideal.mem_comap,map_pow,Submodule.mem_colon_singleton]; exact hk⟩

lemma scalar_slot (s : SymSlot n) : ann n q ≤ slotIdeal p s := by
  intro F hF
  rw [slotIdeal,Ideal.mem_comap,Submodule.mem_colon_singleton]
  refine Submodule.subset_span ⟨F • basic q s,hF _,?_⟩
  funext a
  by_cases h : a = s <;> simp [h,basic]

lemma slot_of_multiplier (hi : ¬I n q ≤ RingHom.ker p) (s : SymSlot n) :
    slotRadical p s = ⊤ := by
  obtain ⟨c,hc,h⟩ := Set.not_subset.mp hi
  have hh := scalar_slot p s (constant_symbol hc)
  rw [slotIdeal,Ideal.mem_comap,map_C,Submodule.mem_colon_singleton] at hh
  have hu : IsUnit (C (σ := Fin n) (p c)) :=
    (isUnit_iff_ne_zero.mpr (show p c ≠ 0 from h)).map C
  have he := (specialised p).smul_mem (↑hu.unit⁻¹ : MvPolynomial (Fin n) K) hh
  rw [smul_smul,IsUnit.val_inv_mul,one_smul] at he
  refine (Ideal.eq_top_iff_one _).mpr (Ideal.le_radical ?_)
  rw [slotIdeal,Ideal.mem_comap,map_one,Submodule.mem_colon_singleton,one_smul]
  exact he

variable {L : Type} [Field L] (j : K →+* L) (η : Fin n → L)

lemma pass_to_fibre {v : SymSlot n → MvPolynomial (Fin n) K} (hv : v ∈ specialised p) :
    eval₂Hom j η ∘ v ∈ fibre p j η := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨u,hu,rfl⟩ := hw
    refine Submodule.subset_span ⟨u,hu,?_⟩
    exact funext fun a => eval₂Hom_map_hom p η j (u a)
  | zero => simp only [Function.comp_def,Pi.zero_apply,map_zero]; exact (fibre p j η).zero_mem
  | add x y _ _ hx hy =>
    simpa [Function.comp_def,Pi.add_def] using (fibre p j η).add_mem hx hy
  | smul a x _ hx =>
    have he : eval₂Hom j η ∘ (a • x) = eval₂Hom j η a • (eval₂Hom j η ∘ x) := by
      funext s
      simp
    rw [he]
    exact Submodule.smul_mem _ _ hx

theorem slot_zero {s : SymSlot n} (hs : Pi.single s (1 : L) ∉ fibre p j η) :
    slotRadical p s ≤ RingHom.ker (eval₂Hom (j.comp p) η) := by
  intro G hG
  obtain ⟨k,_,hk⟩ := (slot_power p s G).mp hG
  have h := pass_to_fibre p j η hk
  have hh : eval₂Hom j η ∘ ((MvPolynomial.map p G)^k • Pi.single s 1) =
      (eval₂Hom (j.comp p) η G)^k • Pi.single s (1 : L) := by
    funext a
    by_cases ha : a = s <;> simp [ha]
  rw [hh] at h
  by_contra hn
  exact hs (((fibre p j η).smul_mem_iff (pow_ne_zero k
    (show eval₂Hom (j.comp p) η G ≠ 0 from hn))).mp h)

end Gromov.CurvedNonlinear.Characteristic.Flow
end
