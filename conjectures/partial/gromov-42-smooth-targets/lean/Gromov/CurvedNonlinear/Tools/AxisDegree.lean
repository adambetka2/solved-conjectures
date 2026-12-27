module

public import Gromov.CurvedNonlinear.Tools.AxisPowers

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
    {ξ : Fin n → K} {F : Symb n q}

variable {P : Ideal (Pol n q)} {B : Ideal (Symb n q)}

def FullDegree (B : Ideal (Symb n q)) (P : Ideal (Pol n q)) (D : ℕ) :=
  ∃ c ∉ P, ∀ m : Fin n →₀ ℕ, m.degree = D →
    ∃ G ∈ B, homogeneousComponent D G = monomial m c

theorem lift_degree (hp : P.IsPrime) {D : ℕ}
    (h : ∀ m : Fin n →₀ ℕ, m.degree = D → ∃ c ∉ P, monomial m c ∈ B ⊔ invisible P) :
    FullDegree B P D := by
  classical
  let α := {m : Fin n →₀ ℕ // m.degree = D}
  have hfin : {m : Fin n →₀ ℕ | m.degree = D}.Finite :=
    (Finsupp.finite_of_degree_le D).subset fun _ he => le_of_eq he
  let _ : Fintype α := hfin.fintype
  let ρ := Ideal.Quotient.mk P
  have hh (a : α) : ∃ c ∉ P, ∃ f ∈ B, MvPolynomial.map ρ f = monomial a.val (ρ c) := by
    obtain ⟨c,hc,hc'⟩ := h a.val a.property
    obtain ⟨f,hf,g,hg,he⟩ := Submodule.mem_sup.mp hc'
    refine ⟨c,hc,f,hf,?_⟩
    have hu : MvPolynomial.map ρ g = 0 := hg
    simpa only [map_add,hu,add_zero,map_monomial] using congrArg (MvPolynomial.map ρ) he
  choose c hc f hf he using hh
  let A : Matrix α α (Pol n q) := Matrix.of fun a b => (f a).coeff b.val
  have ha : ρ.mapMatrix A = Matrix.diagonal (ρ ∘ c) := by
    ext a b
    change ρ ((f a).coeff b.val) = _
    rw [← coeff_map,he,coeff_monomial,Matrix.diagonal_apply]
    by_cases hab : a = b
    · simp [hab]
    simp [hab,Subtype.val_injective.ne (Ne.symm hab)]
  have hd : A.det ∉ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change ρ A.det ≠ 0
    rw [RingHom.map_det,ha,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => mt Ideal.Quotient.eq_zero_iff_mem.mp (hc a)
  refine ⟨A.det,hd,fun m hm => ?_⟩
  let a : α := ⟨m,hm⟩
  let G := ∑ b, C (A.adjugate a b) * f b
  refine ⟨G,Ideal.sum_mem _ (fun b _ => B.mul_mem_left _ (hf b)),?_⟩
  ext t
  rw [coeff_homogeneousComponent,coeff_monomial]
  by_cases ht : t.degree = D
  · let b : α := ⟨t,ht⟩
    have hw : G.coeff t = (A.adjugate * A) a b := by
      simp only [G,coeff_sum,coeff_C_mul,Matrix.mul_apply]
      rfl
    rw [ite_eq_left ht,hw,Matrix.adjugate_mul,Matrix.smul_apply,Matrix.one_apply]
    by_cases htm : t = m
    · simp [htm,show a = b from Subtype.ext htm.symm]
    have hn' : a ≠ b := fun he => htm (congrArg Subtype.val he.symm)
    simp [htm,hn']
  · have hh : t ≠ m := fun he => ht (he ▸ hm)
    simp [ht,hh]

theorem powers_cover (hp : P.IsPrime) {d : ℕ}
    (h : ∀ j : Fin n, ∃ c ∉ P, C c * X j ^ d ∈ B ⊔ invisible P)
    (D : ℕ) (hd : n * d < D) : FullDegree B P D := by
  classical
  apply lift_degree hp
  intro m hm
  obtain ⟨j,hj⟩ : ∃ j, d ≤ m j := by
    by_contra! hh
    have hv : m.degree ≤ n * d := by
      rw [Finsupp.degree_eq_sum]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hh j).le)
    omega
  obtain ⟨c,hc,he⟩ := h j
  have hl : Finsupp.single j d ≤ m := Finsupp.single_le_iff.mpr hj
  refine ⟨c,hc,?_⟩
  have hx := (B ⊔ invisible P).mul_mem_left (monomial (m - Finsupp.single j d) 1) he
  rwa [C_mul_X_pow_eq_monomial,monomial_mul_monomial,tsub_add_cancel_of_le hl,one_mul] at hx

theorem uniform_degree (hn : 0 < n) (hq : slots n < q) :
    ∃ (T : Finset (Probe n q)) (b : ℕ), ∀ (i : Fin n) (P : Ideal (Pol n q)),
      P.IsPrime → ¬Ambient.Tests P → ∀ D > b, FullDegree (table i T) P D := by
  obtain ⟨T,d,h⟩ := uniform_axes hn hq
  exact ⟨T,n*d,fun i P hp ht => powers_cover hp (fun j => h i j P hp ht)⟩

end Gromov.CurvedNonlinear.Characteristic.Flow
end
