module

public import Gromov.CurvedNonlinear.Tools.GeometricBound

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

open Gromov.CurvedNonlinear.Characteristic.Frame Relations Module

variable {n q : ℕ} {K : Type} [Field K] (p : Pol n q →+* K)
    (D : ℕ) (T : Finset (Pow n))

variable {L : Type} [Field L] (j : K →+* L) (η : Fin n → L)

def fibre :=
  Specialization.image (eval₂Hom (j.comp p) η) (Graded.leading n q)

theorem missing_slot (ha : ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) η)) :
    ∃ s : SymSlot n, Pi.single s (1 : L) ∉ fibre p j η := by
  by_contra! h
  let ψ := eval₂Hom (j.comp p) η
  have hh (u : Vec n q) : (1 : L) • (ψ ∘ u) ∈ fibre p j η := by
    have he : ψ ∘ u = ∑ s, ψ (u s) • Pi.single s (1 : L) := by
      funext a
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    rw [one_smul,he]
    exact Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _ (h s))
  have hl := Specialization.local_span (σ := ψ) (φ := RingHom.id L)
    (U := Graded.leading n q) (f := 1) (by exact one_ne_zero) hh
  exact annihilator_le (RingHom.ker_isPrime ψ) (e := basic q)
    (fun s => hl Submodule.mem_top) (fun _ hw => ha (Graded.ann_of hw))

theorem reconstruct {x : Output n K} (hx : x ∈ shiftedSpace p D T (Graded.leading n q)) :
    ∃ v : SymSlot n → MvPolynomial (Fin n) K,
      (∀ a : SymSlot n × Pow n, (v a.1).coeff a.2 = x a) ∧
        eval₂Hom j η ∘ v ∈ fibre p j η := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,ht,u,hu,rfl⟩ := hx
    let y := (monomial t 1 : Symb n q) • piece D u
    have hv : y ∈ Graded.leading n q := by
      obtain ⟨v,hv⟩ := (show Lead u from hu)
      exact Submodule.smul_mem _ _ (show piece D u ∈ Graded.leading n q from
        ⟨_,piece_pair hv D⟩)
    refine ⟨MvPolynomial.map p ∘ y,fun a => ?_,Submodule.subset_span ⟨y,hv,?_⟩⟩
    · rw [Function.comp_apply,coeff_map,move_coeffs]; rfl
    · funext a
      exact eval₂Hom_map_hom p η j (y a)
  | zero => exact ⟨0,fun a => by simp,by simp only [Function.comp_def,Pi.zero_apply,map_zero]; exact (fibre p j η).zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,hu'⟩ := hx
    obtain ⟨v,hv,hv'⟩ := hy
    refine ⟨u+v,fun a => by rw [Pi.add_apply,Pi.add_apply,← hu a,← hv a]; rfl,?_⟩
    simpa [Function.comp_def,Pi.add_def] using (fibre p j η).add_mem hu' hv'
  | smul a x _ hx =>
    obtain ⟨v,hv,hv'⟩ := hx
    refine ⟨a • v,fun b => by rw [Pi.smul_apply,Pi.smul_apply,← hv b]; rfl,?_⟩
    have he : eval₂Hom j η ∘ (a • v) = j a • (eval₂Hom j η ∘ v) := by
      funext s
      simp [MvPolynomial.smul_eq_C_mul]
    rw [he]
    exact Submodule.smul_mem _ _ hv'

def spike (s : SymSlot n) (r : Fin n) (k : ℕ) : Output n K :=
  Pi.single (s,Finsupp.single r k) 1

theorem absent {s : SymSlot n} (hs : Pi.single s (1 : L) ∉ fibre p j η)
    {r : Fin n} (hr : η r ≠ 0) (k : ℕ) :
    spike (K := K) s r k ∉ shiftedSpace p D T (Graded.leading n q) := by
  intro h
  obtain ⟨v,hv,hv'⟩ := reconstruct p D T j η h
  have he : v = Pi.single s ((X r : MvPolynomial (Fin n) K) ^ k) := by
    funext a
    ext m
    rw [hv (a,m),X_pow_eq_monomial]
    by_cases ha : a = s <;> simp [ha,spike,Pi.single_apply,coeff_monomial]
  have hw : eval₂Hom j η ∘ v = (η r ^ k) • Pi.single s (1 : L) := by
    funext a
    by_cases ha : a = s <;> simp [he,ha]
  rw [hw] at hv'
  exact hs (((fibre p j η).smul_mem_iff (pow_ne_zero k hr)).mp hv')

end Gromov.CurvedNonlinear.Characteristic.Flow
end
