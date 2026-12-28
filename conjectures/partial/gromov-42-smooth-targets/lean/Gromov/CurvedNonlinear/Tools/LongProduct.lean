module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Gromov.CurvedNonlinear.Tools.WordBasis

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Module Matrix
open scoped Classical

variable {ι K M : Type} [Field K] [IsAlgClosed K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {A : ι → M →ₗ[K] M}

def preserved (A : ι → M →ₗ[K] M) (S : Submodule K M) :=
  ∀ i x, x ∈ S → A i x ∈ S

def traverse (A : ι → M →ₗ[K] M) : List ι → M → M
  | [], x => x
  | i::l, x => traverse A l (A i x)

omit [FiniteDimensional K M] [IsAlgClosed K] in
lemma traverse_zero (A : ι → M →ₗ[K] M) (l : List ι) : traverse A l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [traverse,map_zero,ih]

lemma partial_eigen (hc : ∀ i j x, A i (A j x) = A j (A i x))
    (s : Finset ι) {S : Submodule K M} (h : preserved A S) (hs : S ≠ ⊥) :
    ∃ v ∈ S, v ≠ 0 ∧ ∀ i ∈ s, ∃ a : K, A i v = a • v := by
  induction s using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
    exact ⟨x,hx,hx',by simp⟩
  | insert i s _ ih =>
    have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hs
    obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue ((A i).restrict (h i))
    obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
    let T := S ⊓ Module.End.eigenspace (A i) a
    have ht : T ≠ ⊥ := by
      intro he
      have hh : v.val ∈ T := ⟨v.property,Module.End.mem_eigenspace_iff.mpr
        (congrArg Subtype.val hv.apply_eq_smul)⟩
      rw [he] at hh
      exact hv.2 (Subtype.ext hh)
    have hh : preserved A T := by
      intro j x hx
      refine ⟨h j _ hx.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [hc,Module.End.mem_eigenspace_iff.mp hx.2,map_smul]
    obtain ⟨w,hw,hw',he⟩ := ih hh ht
    refine ⟨w,hw.1,hw',fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨a,Module.End.mem_eigenspace_iff.mp hw.2⟩
    exact he j hj

theorem long_eigen [Fintype ι] (hc : ∀ i j x, A i (A j x) = A j (A i x))
    (l : List ι) {S : Submodule K M} (h : preserved A S) {x : M} (hx : x ∈ S)
    (hl : finrank K S ≤ l.length) (hz : traverse A l x ≠ 0) :
    ∃ (v : M) (ξ : ι → K), v ≠ 0 ∧ ξ ≠ 0 ∧ ∀ i, A i v = ξ i • v := by
  induction l generalizing S x with
  | nil =>
    have : Nontrivial S := ⟨⟨⟨x,hx⟩,0,fun e => hz (congrArg Subtype.val e)⟩⟩
    exact False.elim ((Module.finrank_pos (R := K) (M := S)).not_ge hl)
  | cons i l ih =>
    have hle : S.map (A i) ≤ S := Submodule.map_le_iff_le_comap.mpr fun y hy => h i y hy
    rcases hle.eq_or_lt with he|ht
    · have hs : S ≠ ⊥ := by
        intro he'
        rw [he'] at hx
        rw [show x = 0 from hx,traverse_zero] at hz
        contradiction
      obtain ⟨v,hv,hv',he'⟩ := partial_eigen hc Finset.univ h hs
      choose ξ hξ using fun j => he' j (Finset.mem_univ _)
      refine ⟨v,ξ,hv',fun hh => ?_,hξ⟩
      have sur : Function.Surjective ((A i).restrict (h i)) := by
        intro y
        have hy : y.val ∈ S.map (A i) := he.symm ▸ y.property
        obtain ⟨z,hz,hz'⟩ := hy
        exact ⟨⟨z,hz⟩,Subtype.ext hz'⟩
      have hi := LinearMap.injective_iff_surjective.mpr sur
      have hu : (A i).restrict (h i) ⟨v,hv⟩ = (A i).restrict (h i) 0 := by
        apply Subtype.ext
        change A i v = A i 0
        rw [hξ,hh,Pi.zero_apply,zero_smul,map_zero]
      exact hv' (congrArg Subtype.val (hi hu))
    have hm : preserved A (S.map (A i)) := by
      rintro j _ ⟨y,hy,rfl⟩
      exact ⟨A j y,h j y hy,hc i j _⟩
    have := Submodule.finrank_lt_finrank_of_lt ht
    rw [List.length_cons] at hl
    exact ih hm (Submodule.mem_map_of_mem hx) (by omega) hz

variable {d n : ℕ} {C : Fin n → Square d K} {z : Term n → Column d K}

omit [IsAlgClosed K] in
lemma traverse_pairing (hz : ∀ i u, z (advance i u) = C i *ᵥ z u)
    (u : Term n) (v : Column d K) :
    v ⬝ᵥ z u =
      traverse (fun i => (C i).vecMulLinear) u.2 v ⬝ᵥ z (u.1,[]) := by
  obtain ⟨s,l⟩ := u
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    change v ⬝ᵥ z (advance i (s,l)) = _
    rw [hz,dotProduct_mulVec,ih]
    rfl

theorem long_word (hc : ∀ i j, Commute (C i) (C j))
    (hz : ∀ i u, z (advance i u) = C i *ᵥ z u)
    {u : Term n} (hl : d ≤ height u) {j : Fin d} (h : z u j ≠ 0) :
    ∃ (v : Column d K) (ξ : Fin n → K), v ≠ 0 ∧ ξ ≠ 0 ∧ ∀ i, v ᵥ* C i = ξ i • v := by
  let T (i : Fin n) := (C i).vecMulLinear
  have he (i j) (v : Column d K) : T i (T j v) = T j (T i v) := by
    change v ᵥ* C j ᵥ* C i = v ᵥ* C i ᵥ* C j
    rw [vecMul_vecMul,vecMul_vecMul,(hc i j).eq]
  have ha : traverse T u.2 (Pi.single j 1) ≠ 0 := by
    intro ht
    have hh := traverse_pairing hz u (Pi.single j 1)
    rw [ht,zero_dotProduct,single_dotProduct,one_mul] at hh
    exact h hh
  have hm : preserved T ⊤ := fun _ _ _ => Submodule.mem_top
  exact long_eigen he u.2 hm Submodule.mem_top
    (by rw [finrank_top,Module.finrank_pi,Fintype.card_fin];exact hl) ha

omit [IsAlgClosed K] in
theorem initial_nonzero (hz : ∀ i u, z (advance i u) = C i *ᵥ z u)
    (hb : ∀ j, ∃ u, z u = Pi.single j 1)
    {v : Column d K} {ξ : Fin n → K} (hv : v ≠ 0) (he : ∀ i, v ᵥ* C i = ξ i • v) :
    (fun s => v ⬝ᵥ z (s,[])) ≠ 0 := by
  intro h
  have hh (u) : v ⬝ᵥ z u = 0 := by
    obtain ⟨s,l⟩ := u
    induction l with
    | nil => exact congrFun h s
    | cons i l ih =>
      change v ⬝ᵥ z (advance i (s,l)) = _
      rw [hz,dotProduct_mulVec,he,smul_dotProduct,ih,smul_zero]
  apply hv
  funext j
  obtain ⟨u,hu⟩ := hb j
  simpa [hu] using hh u

end Gromov.CurvedNonlinear.Characteristic.Simple
end
