module

public import WeakMitter.Radial
public import WeakMitter.Triple

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

open LieAlgebra

variable {G : Type*} [LieRing G] [LieAlgebra ℝ G] {e L : G}

theorem in_every_derived (h : ⁅⁅L, e⁆, e⁆ = (2 : ℝ) • e) (I : LieIdeal ℝ G) (he : e ∈ I)
    (k : ℕ) : e ∈ derivedSeriesOfIdeal ℝ G k I := by
  induction k with
  | zero => exact he
  | succ k ih =>
    let J := derivedSeriesOfIdeal ℝ G k I
    have hu : ⁅L, e⁆ ∈ J := J.lie_mem ih
    have ht : ⁅⁅L, e⁆, e⁆ ∈ ⁅J, J⁆ := LieSubmodule.lie_mem_lie hu ih
    rw [h] at ht
    rw [derivedSeriesOfIdeal_succ]
    exact ((⁅J, J⁆ : LieIdeal ℝ G).toSubmodule.smul_mem_iff
      (by norm_num : (2 : ℝ) ≠ 0)).mp ht

theorem triple_from_dilation [Module.Finite ℝ G]
    (he : e ≠ 0) (h : ⁅⁅L, e⁆, e⁆ = (2 : ℝ) • e) :
    ∃ f : G, IsSl2Triple ⁅L, e⁆ e f := by
  have hey : ⁅e, -L⁆ = ⁅L, e⁆ := by rw [lie_neg, lie_skew]
  exact complete_triple he hey h

theorem Axes.radial_not_affine {n : ℕ} (U : Axes n) (s : Finset (Fin n)) (v : Point n)
    (hs : s.Nonempty) : ¬IsAffine (U.radial s v) := by
  rintro ⟨a, b, he⟩
  let c := ∑ i, U.view a i * (-v i)
  let d := ∑ i, U.view a i
  have hline (t : ℝ) : (1 / 2 : ℝ) * (s.card * t^2) = c + d * t + b := by
    have h := he (U.push fun i => t - v i)
    unfold radial at h
    rw [← U.view_dot a, U.view_push] at h
    simp only [sub_add_cancel, Finset.sum_const, nsmul_eq_mul] at h
    rw [h]
    congr 1
    unfold c d
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  linarith [hline 0, hline 1, hline (-1)]

namespace Model

variable {n m : ℕ} (S : Model n m)

def generator : S.algebra := ⟨S.L, S.L_mem⟩

def InIdeal (I : LieIdeal ℝ S.algebra) (g : Field n) : Prop :=
  ∃ (hg : Smooth g) (P : S.algebra), P ∈ I ∧ P.val = mulOp g hg

theorem contains_of_ideal {I : LieIdeal ℝ S.algebra} {g : Field n}
    (h : S.InIdeal I g) : S.Contains g := by
  obtain ⟨hg, P, _, he⟩ := h
  exact ⟨hg, he ▸ P.property⟩

theorem ideal_closed (I : LieIdeal ℝ S.algebra) : Closed (S.InIdeal I) where
  add := by
    rintro a b ⟨ha, A, hA, eA⟩ ⟨hb, B, hB, eB⟩
    refine ⟨ha.add hb, A + B, I.add_mem hA hB, ?_⟩
    rw [mulOp_add ha hb, ← eA, ← eB]
    rfl
  smul := by
    rintro t a ⟨ha, A, hA, eA⟩
    refine ⟨ha.const_smul t, t • A, I.toSubmodule.smul_mem t hA, ?_⟩
    rw [mulOp_smul t ha, ← eA]
    rfl
  pair := by
    rintro a b ⟨ha, A, hA, eA⟩ ⟨hb, B, hB, eB⟩
    refine ⟨pairing_smooth ha hb, ⁅⁅S.generator, A⁆, B⁆, I.lie_mem hB, ?_⟩
    change ⁅⁅S.L, A.val⁆, B.val⁆ = _
    rw [eA, eB, double_bracket]

theorem radial_dilation {U : Axes n} {s : Finset (Fin n)} {v : Point n}
    {P : S.algebra} (he : P.val = mulOp (U.radial s v) (U.radial_smooth s v)) :
    ⁅⁅S.generator, P⁆, P⁆ = (2 : ℝ) • P := by
  apply Subtype.ext
  change ⁅⁅S.L, P.val⁆, P.val⁆ = (2 : ℝ) • P.val
  rw [he, double_bracket, ← mulOp_smul]
  congr 1
  exact U.radial_pair s v

theorem triple_in_derived (hS : S.finite) {I : LieIdeal ℝ S.algebra}
    {g : Field n} (hg : S.InIdeal I g) (hna : ¬ IsAffine g) :
    ∃ (U : Axes n) (s : Finset (Fin n)) (v : Point n) (e f : S.algebra),
      s.Nonempty ∧ e.val = mulOp (U.radial s v) (U.radial_smooth s v) ∧
      IsSl2Triple ⁅S.generator, e⁆ e f ∧
      ∀ k, e ∈ derivedSeriesOfIdeal ℝ S.algebra k I ∧
        ⁅S.generator, e⁆ ∈ derivedSeriesOfIdeal ℝ S.algebra k I ∧
        f ∈ derivedSeriesOfIdeal ℝ S.algebra k I := by
  obtain ⟨U, s, v, hs, _, e, he, heq⟩ :=
    S.radial_of_nonaffine hS (S.ideal_closed I) (S.contains_of_ideal hg) hg hna
  have hne : e ≠ 0 := by
    intro h
    exact mulOp_ne_zero (U.radial_ne_zero s v hs) (heq.symm.trans (congrArg Subtype.val h))
  have hd := S.radial_dilation heq
  obtain ⟨f, ht⟩ := triple_from_dilation hne hd
  refine ⟨U, s, v, e, f, hs, heq, ht, fun k => ?_⟩
  let J := derivedSeriesOfIdeal ℝ S.algebra k I
  have he' : e ∈ J := in_every_derived hd I he k
  have hh : ⁅S.generator, e⁆ ∈ J := J.lie_mem he'
  have hf : ⁅f, ⁅S.generator, e⁆⁆ ∈ J := J.lie_mem hh
  have hf' : ⁅f, ⁅S.generator, e⁆⁆ = (2 : ℝ) • f := by
    rw [← lie_skew, ht.lie_lie_smul_f ℝ, neg_neg]
  rw [hf'] at hf
  exact ⟨he', hh, (J.toSubmodule.smul_mem_iff (by norm_num : (2 : ℝ) ≠ 0)).mp hf⟩

theorem affine_of_solvable_ideal (hS : S.finite) {I : LieIdeal ℝ S.algebra}
    (hI : IsSolvable I) {g : Field n} (hg : S.InIdeal I g) : IsAffine g := by
  by_contra hna
  obtain ⟨_, _, _, e, _, _, _, ht, hall⟩ := S.triple_in_derived hS hg hna
  obtain ⟨k, hk⟩ := IsSolvable.solvable ℝ I
  have hm := (hall k).1
  rw [(I.derivedSeries_eq_bot_iff k).mp hk] at hm
  exact ht.e_ne_zero ((LieSubmodule.mem_bot e).mp hm)

theorem affine_of_radical (hS : S.finite) {g : Field n}
    (hg : S.InIdeal (radical ℝ S.algebra) g) : IsAffine g :=
  S.affine_of_solvable_ideal hS inferInstance hg

theorem in_top {g : Field n} (hg : S.Contains g) : S.InIdeal ⊤ g := by
  obtain ⟨hg, hm⟩ := hg
  exact ⟨hg, ⟨_, hm⟩, trivial, rfl⟩

theorem affine_of_solvable (hS : S.finite) (hsol : IsSolvable S.algebra)
    {g : Field n} (hg : S.Contains g) : IsAffine g := by
  apply S.affine_of_radical hS
  rw [radical_eq_top_of_isSolvable]
  exact S.in_top hg

end Model

theorem mitter_iff_no_radial_triple : MitterConjecture ↔
    ∀ {n m : ℕ} (S : Model n m), S.finite →
      ∀ (U : Axes n) (s : Finset (Fin n)) (v : Point n) (e f : S.algebra),
        s.Nonempty → e.val = mulOp (U.radial s v) (U.radial_smooth s v) →
        IsSl2Triple ⁅S.generator, e⁆ e f → False := by
  constructor
  · intro H n m S hS U s v e f hs he _
    have hm : mulOp (U.radial s v) (U.radial_smooth s v) ∈ S.algebra := he ▸ e.property
    exact U.radial_not_affine s v hs (H n m S.f S.hf S.h S.hh hS _ _ hm)
  · intro H n m f hf h hh hfin g hg hm
    let S : Model n m := ⟨f, hf, h, hh⟩
    by_contra hna
    obtain ⟨U, s, v, e, y, hs, he, ht, _⟩ :=
      S.triple_in_derived hfin (S.in_top ⟨hg, hm⟩) hna
    exact H S hfin U s v e y hs he ht

end WeakMitter
