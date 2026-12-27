module

public import Gromov.CurvedNonlinear.Tools.DefectLine
public import Gromov.Curved.Mixed.Hamilton

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
    {ξ : Fin n → K} {F : Symb n q}

def preserves (F : Symb n q) (J : Ideal (Symb n q)) :=
  ∀ G ∈ J, poisson (horizontal q) F G ∈ J

def containsFrozen (J : Ideal (Symb n q)) :=
  ∀ c d, Normal c → Frozen U c → Frozen U d → minor U H Sym2.mk c d ∈ J

theorem fixed (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    (hm : containsFrozen (RingHom.ker (eval₂Hom p ξ))) (hf : F ∈ Coisotropic.low n q)
    (hs : preserves F (RingHom.ker (eval₂Hom p ξ))) :
    (fun i => eval₂Hom p ξ (pderiv i F)) = 0 := by
  obtain ⟨ν,hν,⟨A⟩⟩ := adapt p (Adapter.rank ht (Extension.size hn hq))
  have hsing : SingularTests A.bundle (eval₂Hom p ξ) := by
    intro s
    rw [A.sub]
    exact hm _ _ (A.normal_c s) (A.fc s) (A.fd s)
  obtain ⟨b,hb,hb'⟩ := hsing.kernel
  apply Coisotropic.stationary_along _ (no_test_bound _ ht) hq hz hb hb'
    (Coisotropic.tangent_full hb) hf
  intro G _ hg j
  induction j with
  | zero => exact hg
  | succ j ih => rw [Function.iterate_succ_apply']; exact hs _ ih

theorem position (ht : ¬Ambient.Tests (RingHom.ker p)) {L : Type} [Field L]
    (w : coeffRing n K →+* L) : ¬Ambient.Tests (RingHom.ker (w.comp (expand p))) := by
  rcases position_cases (no_test_bound _ ht) w with he|hs
  · rwa [he]
  exact hs

abbrev traceD (p : Pol n q →+* K) (F : Symb n q) :=
  Mixed.hamiltonian shift (transfer p F)

lemma trace_apply (p : Pol n q →+* K) (F G : Symb n q) :
    traceD p F (transfer p G) = transfer p (poisson (horizontal q) F G) := by
  rw [traceD,Mixed.hamiltonian_apply,transfer_bracket,starDataS_bracket]


variable {α : Type}

def orbit (A : α → Symb n q) (p : Pol n q →+* K) (ξ : Fin n → K) :=
  core (fun a => Mixed.hamiltonian (horizontal q) (A a)) (RingHom.ker (eval₂Hom p ξ))

lemma orbit_transfer (A : α → Symb n q) (p : Pol n q →+* K) (ξ : Fin n → K) :
    orbit A p ξ =
      (core (fun a => traceD p (A a)) (RingHom.ker (point (RingHom.id K) ξ))).comap (transfer p) := by
  let D := fun a => Mixed.hamiltonian (horizontal q) (A a)
  let d := fun a => traceD p (A a)
  have he (l : List α) (g : Symb n q) :
      repeatD d l (transfer p g) = transfer p (repeatD D l g) := by
    induction l generalizing g with
    | nil => rfl
    | cons i l ih =>
      rw [repeatD,repeatD,show d i = traceD p (A i) from rfl,trace_apply,ih]
      simp only [D,Mixed.hamiltonian_apply]
  ext g
  change (∀ l, eval₂Hom p ξ (repeatD D l g) = 0) ↔
    ∀ l, point (RingHom.id K) ξ (repeatD d l (transfer p g)) = 0
  refine forall_congr' (fun l => ?_)
  rw [he,← RingHom.comp_apply,point_transfer]
  rfl

abbrev along (F : Symb n q) (p : Pol n q →+* K) (ξ : Fin n → K) :=
  orbit (fun _ : Unit => F) p ξ

omit [CharZero K] in
lemma mem_along (F G : Symb n q) (p : Pol n q →+* K) (ξ : Fin n → K) :
    G ∈ along F p ξ ↔ ∀ k : ℕ, eval₂Hom p ξ ((poisson (horizontal q) F)^[k] G) = 0 := by
  let D := fun _ : Unit => Mixed.hamiltonian (horizontal q) F
  have he (l : List Unit) (g : Symb n q) :
      repeatD D l g = (poisson (horizontal q) F)^[l.length] g := by
    induction l generalizing g with
    | nil => rfl
    | cons i l ih =>
      rw [repeatD,ih,List.length_cons,Function.iterate_succ_apply]
      simp only [D,Mixed.hamiltonian_apply]
  change (∀ l, eval₂Hom p ξ (repeatD D l G) = 0) ↔ _
  simp only [he]
  constructor
  · intro h k
    simpa only [List.length_replicate] using h (List.replicate k ())
  · intro h l
    exact h _

theorem realize (A : α → Symb n q) (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (r : Pol n q →+* L) (η : Fin n → L),
      ¬Ambient.Tests (RingHom.ker r) ∧ η ≠ 0 ∧
      RingHom.ker (eval₂Hom r η) = orbit A p ξ := by
  let D := fun a => traceD p (A a)
  let X₀ := RingHom.ker (point (RingHom.id K) ξ)
  have : X₀.IsPrime := RingHom.ker_isPrime _
  obtain ⟨Y,hY,hYX⟩ := Ideal.exists_minimalPrimes_le (core_le (D := D) (P := X₀))
  obtain ⟨L,hL,π,hπ,_⟩ := fraction_at Y hY.1.1
  let w := π.comp (C : coeffRing n K →+* symbols n K)
  have hc : CharZero L :=
    (RingHom.charZero_iff (w.comp (MvPowerSeries.C : K →+* coeffRing n K)).injective).mp inferInstance
  let r := w.comp (expand p)
  let η := fun i : Fin n => π (X i)
  have he : π.comp (transfer p) = eval₂Hom r η := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,transfer,map_C,eval₂Hom_C]
      rfl
    · intro i
      rw [RingHom.comp_apply,transfer,map_X,eval₂Hom_X']
  have hk : RingHom.ker (eval₂Hom r η) = Y.comap (transfer p) := by
    rw [← he,← hπ]
    rfl
  have hl : RingHom.ker (eval₂Hom r η) ≤ RingHom.ker (eval₂Hom p ξ) := by
    rw [hk]
    intro g hg
    have hh := hYX (show transfer p g ∈ Y from hg)
    change (point (RingHom.id K) ξ) (transfer p g) = 0 at hh
    rw [← RingHom.comp_apply,point_transfer] at hh
    exact hh
  refine ⟨L,hL,hc,r,η,position ht w,?_,?_⟩
  · intro h
    apply hz
    funext i
    have hh := hl (show MvPolynomial.X i ∈ RingHom.ker (eval₂Hom r η) by
      rw [RingHom.mem_ker,eval₂Hom_X',h]; rfl)
    rwa [RingHom.mem_ker,eval₂Hom_X'] at hh
  · rw [hk,orbit_transfer]
    have hs : Stable D Y := fun i => minimal_stable hY (D i) (core_stable i)
    rw [le_antisymm (into_core hYX hs) hY.1.2]

omit [CharZero K] in
lemma invariant (A : α → Symb n q) (a : α) : preserves (A a) (orbit A p ξ) := by
  intro G hg
  rw [← Mixed.hamiltonian_apply]
  exact core_stable (D := fun a => Mixed.hamiltonian (horizontal q) (A a)) a _ hg

theorem frozen_speed (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    {A : α → Symb n q} (hm : containsFrozen (orbit A p ξ))
    (a : α) (hf : A a ∈ Coisotropic.low n q) (i : Fin n) :
    pderiv i (A a) ∈ orbit A p ξ := by
  obtain ⟨L,hL,hc,r,η,hr,he,hk⟩ := realize A ht hz
  have hs := invariant (p := p) (ξ := ξ) A a
  rw [← hk] at hm hs ⊢
  exact congrFun (fixed hn hq hr he hm hf hs) i

theorem orbit_speed (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    {A : α → Symb n q} (hm : Contains (orbit A p ξ))
    (a : α) (hf : A a ∈ Coisotropic.low n q) (i : Fin n) :
    pderiv i (A a) ∈ orbit A p ξ :=
  frozen_speed hn hq ht hz (fun c d hc _ _ => hm c d hc) a hf i

theorem stationary (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    (hf : F ∈ Coisotropic.low n q) (hm : Contains (along F p ξ)) :
    (fun i => eval₂Hom p ξ (pderiv i F)) = 0 := by
  funext i
  exact core_le (orbit_speed hn hq ht hz hm () hf i)

theorem escape (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    (hf : F ∈ Coisotropic.low n q) (hv : (fun i => eval₂Hom p ξ (pderiv i F)) ≠ 0) :
    ∃ (c d : Weight n q) (k : ℕ), Normal c ∧ Frozen U c ∧ Frozen U d ∧
      eval₂Hom p ξ ((poisson (horizontal q) F)^[k] (minor U H Sym2.mk c d)) ≠ 0 := by
  by_contra! h
  have hm : containsFrozen (along F p ξ) :=
    fun c d hc ha hb => (mem_along _ _ _ _).mpr (fun k => h c d k hc ha hb)
  exact hv (funext fun i => core_le (frozen_speed hn hq ht hz hm () hf i))

variable {J : Ideal (Symb n q)}

theorem normalizer (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    (hm : Contains J) (hl : J ≤ RingHom.ker (eval₂Hom p ξ))
    (hf : F ∈ Coisotropic.low n q) (hs : preserves F J) :
    (fun i => eval₂Hom p ξ (pderiv i F)) = 0 := by
  apply stationary hn hq ht hz hf
  intro c d hc
  apply (mem_along _ _ _ _).mpr
  intro k
  apply hl
  induction k with
  | zero => exact hm _ _ hc
  | succ k ih => rw [Function.iterate_succ_apply']; exact hs _ ih

end Gromov.CurvedNonlinear.Characteristic.Flow
end
