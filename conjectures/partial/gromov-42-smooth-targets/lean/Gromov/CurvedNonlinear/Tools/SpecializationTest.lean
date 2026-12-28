module

public import Gromov.CurvedNonlinear.Tools.IntegralWords
public import Gromov.CurvedNonlinear.Tools.NormalPlane
public import Gromov.CurvedNonlinear.Tools.ValuedSolution

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

variable {n q : ℕ} {A : Type} [CommRing A] [Algebra ℚ A]
    {D : Fin n → Derivation ℚ A A} {B : Subring A} {J : Ideal B} {u : Pol n q →+* A}
    {ρ : Pol n q →+* B} {M : Fin n → Fin n → A} {a : A} {v : Fin n → A}
    {y : SymSlot n → A}

def inclusion (D : Fin n → Derivation ℚ A A) (B : Subring A) : integralWords D B →+* B :=
  (integralWords D B).subtype.codRestrict B
    (fun x => (all_words _ _ _).mp x.property [])

lemma target_prime {g : Pol n q →+* integralWords D B}
    (hu : B.subtype.comp ρ = u) (he : (integralWords D B).subtype.comp g = u) :
    (J.comap (inclusion D B)).comap g = J.comap ρ := by
  have hh : (inclusion D B).comp g = ρ := by
    apply RingHom.ext
    intro x
    exact B.subtype_injective (DFunLike.congr_fun (he.trans hu.symm) x)
  rw [Ideal.comap_comap,hh]

lemma track_subring (hr : B.subtype.comp ρ = u) (h : tracked D u (complementary M))
    (hm : ∀ i j, M i j ∈ integralWords D B) (f : Pol n q) :
    u f ∈ integralWords D B := by
  apply words_tracked D B h
  · intro a; rw [← hr]; exact (ρ a).property
  intro i j
  apply Subring.sub_mem _ _ (hm j i)
  split
  · exact Subring.one_mem _
  exact Subring.zero_mem _

lemma inherit {C : Type} [CommRing C] [Algebra ℚ C]
    {T : Fin n → Derivation ℚ C C} {r : Pol n q →+* C}
    {N : Fin n → Fin n → C} (j : C →+* A) (hj : Function.Injective j)
    (hu : j.comp r = u) (hM : ∀ i k, j (N i k) = M i k)
    (hT : ∀ i x, j (T i x) = D i (j x))
    (h : tracked D u (complementary M)) (hs : symmetric D M)
    (hc : Contains (RingHom.ker (subspaceMap u M))) :
    tracked T r (complementary N) ∧ symmetric T N ∧
      Contains (RingHom.ker (subspaceMap r N)) := by
  have he (f : Pol n q) : j (r f) = u f := DFunLike.congr_fun hu f
  refine ⟨?_,?_,?_⟩
  · intro i f
    apply hj
    rw [hT,he,h]
    simp only [map_sum,map_mul,he,complementary,map_sub,hM]
    simp [apply_ite j]
  · intro i k l
    apply hj
    rw [hT,hT,hM,hM,hs]
  intro c d hn
  rw [RingHom.mem_ker,← map_eq_zero_iff (MvPolynomial.map j) (MvPolynomial.map_injective j hj),
    subspace_map,hu,show (fun i k => j (N i k)) = M from funext fun i => funext (hM i)]
  exact hc c d hn

theorem plane_test (hn : 0 < n) (hq : slots n < q) (hJ : J.IsPrime)
    (hr : B.subtype.comp ρ = u) (h : tracked D u (complementary M)) (hs : symmetric D M)
    (hc : Contains (RingHom.ker (subspaceMap u M))) (hz : ∃ i, M i i = 1)
    (hm : ∀ i j, M i j ∈ integralWords D B) : Ambient.Tests (J.comap ρ) := by
  let C := integralWords D B
  let g := u.codRestrict C (track_subring hr h hm)
  let N := fun i j => (⟨M i j,hm i j⟩ : C)
  let _ : Algebra ℚ C := (g.comp (algebraMap ℚ (Pol n q))).toAlgebra
  have he : C.subtype.comp g = u := rfl
  choose T hT using fun i => pull_derivation C.subtype C.subtype_injective (D i)
    (fun x => ⟨⟨_,words_closed D B i x.property⟩,rfl⟩)
  obtain ⟨ht,hs',hc'⟩ := inherit (T := T) (N := N) C.subtype C.subtype_injective
    he (fun _ _ => rfl) hT h hs hc
  by_contra ht'
  rw [← target_prime hr he] at ht'
  obtain ⟨i,hi⟩ := hz
  have hp := hJ.comap (inclusion D B)
  exact no_plane hn hq hp ht' ht hs' hc' ⟨i,i,fun h => hp.one_notMem
    ((show N i i = 1 from Subtype.ext hi) ▸ h)⟩

lemma inherit_projective {C : Type} [CommRing C] [Algebra ℚ C]
    {T : Fin n → Derivation ℚ C C} {r : Pol n q →+* C}
    {c : C} {w : Fin n → C} {b : SymSlot n → C}
    (j : C →+* A) (hj : Function.Injective j) (hu : j.comp r = u)
    (hT : ∀ i x, j (T i x) = D i (j x)) (ha : j c = a)
    (hw : ∀ i, j (w i) = v i) (hb : ∀ s, j (b s) = y s)
    (h : Projective u D a v y) : Projective r T c w b := by
  obtain ⟨hl,hv,⟨s,hs⟩,ht,hc⟩ := h
  have he (f : Pol n q) : j (r f) = u f := DFunLike.congr_fun hu f
  refine ⟨fun x z hx => hj (hl ?_),?_,⟨s,hj ?_⟩,fun k => hj ?_,fun i l => hj ?_⟩
  · have hh := congrArg j (show c * x = c * z from hx)
    rw [map_mul,map_mul,ha] at hh
    exact hh
  · rcases hv with hi|⟨i,hi⟩
    · exact Or.inl (hj (by rw [ha,hi,map_one]))
    exact Or.inr ⟨i,hj (by rw [hw,hi,map_one])⟩
  · rw [hb,hs,map_one]
  · simpa only [map_add,map_mul,map_sum,map_zero,hT,ha,hw,hb,he,second] using ht k
  simpa only [map_sub,map_mul,hT,ha,hw] using hc i l

theorem projective_test (hn : 0 < n) (hq : slots n < q) (hJ : J.IsPrime)
    (hr : B.subtype.comp ρ = u) (hc : Commutes D)
    (hu : ∀ i f, D i (u f) = u (horizontal q i f))
    (h : Projective u D a v y)
    (ha : a ∈ integralWords D B) (hv : ∀ i, v i ∈ integralWords D B)
    (hy : ∀ s, y s ∈ integralWords D B) : Ambient.Tests (J.comap ρ) := by
  let C := integralWords D B
  have hh (f : Pol n q) : u f ∈ B := by rw [← hr]; exact (ρ f).property
  let g := u.codRestrict C (words_horizontal D B hu hh)
  let c : C := ⟨a,ha⟩
  let w := fun i => (⟨v i,hv i⟩ : C)
  let b := fun s => (⟨y s,hy s⟩ : C)
  let _ : Algebra ℚ C := (g.comp (algebraMap ℚ (Pol n q))).toAlgebra
  have he : C.subtype.comp g = u := rfl
  choose T hT using fun i => pull_derivation C.subtype C.subtype_injective (D i)
    (fun x => ⟨⟨_,words_closed D B i x.property⟩,rfl⟩)
  have he' (f : Pol n q) : C.subtype (g f) = u f := rfl
  have ht : Commutes T := fun i j x => C.subtype_injective
    (by rw [hT,hT,hT,hT,hc i j])
  have h₀ (i : Fin n) (f : Pol n q) : T i (g f) = g (horizontal q i f) :=
    C.subtype_injective (by rw [hT,he',hu,he'])
  have h₁ := inherit_projective (c := c) (w := w) (b := b) C.subtype C.subtype_injective
    he hT rfl (fun _ => rfl) (fun _ => rfl) h
  by_contra ht'
  rw [← target_prime hr he] at ht'
  exact no_projective hn hq (hJ.comap (inclusion D B)) ht' ht h₀ h₁

end Gromov.CurvedNonlinear.Characteristic.Simple
end
