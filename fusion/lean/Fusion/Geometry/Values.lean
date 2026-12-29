module

public import Fusion.Geometry.Information

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real

namespace Pulse

variable {P : Pulse} {S : Section} {m A Z u t e σ H h z : ℝ}

theorem loss_le_one (hf : P.fits S) (hs : S.state m A Z) (hu : |u| ≤ S.I) :
    P.loss S m A Z u ≤ 1 := by
  have hc := fits_residual hf hs hu
  unfold cap at hc
  exact Transport.thick_le_one _ (P.positive m) P.span P.thickness (by linarith [P.width])

theorem profile_upper (P : Pulse) (hn : 0 ≤ e) (hd : |S.demand m A Z - u| ≤ e) :
    P.loss S m A Z u ≤ |P.signed |m| e| := by
  rw [P.signed_abs]
  exact Transport.abs_thick_mono (P.positive m) P.span (hd.trans (abs_of_nonneg hn).ge)

theorem profile_lower (P : Pulse) (hn : 0 ≤ e) (hd : e ≤ |S.demand m A Z - u|) :
    |P.signed |m| e| ≤ P.loss S m A Z u := by
  rw [P.signed_abs]
  exact Transport.abs_thick_mono (P.positive m) P.span ((abs_of_nonneg hn).le.trans hd)

theorem least_profile {U : Set ℝ} {r : ℝ → ℝ} (hone : (1 : ℝ) ∈ U)
    (hu : ∀ z ∈ U, ∀ t ∈ Icc 0 S.M, |P.signed t (r t)| ≤ z)
    (hl : ∀ z, (∀ t ∈ Icc 0 S.M, |P.signed t (r t)| ≤ z) → z ∈ U) :
    IsLeast U (P.worst S r) := by
  have hb : BddAbove ((fun t => |P.signed t (r t)|) '' Icc 0 S.M) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hu _ hone t ht
  refine ⟨hl _ (fun t ht => le_csSup hb ⟨t, ht, rfl⟩), ?_⟩
  intro z hz
  refine csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, S.nonneg⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hu _ hz t ht

theorem extreme_state (ht : t ∈ Icc 0 S.M) : S.state t S.F S.T :=
  ⟨(abs_of_nonneg ht.1).le.trans ht.2, (abs_of_nonneg S.normal).le, (abs_of_nonneg S.tangent).le⟩

theorem extreme_pos (S : Section) (ht : 0 ≤ t) : 0 ≤ S.extreme t :=
  add_nonneg S.normal (mul_nonneg (add_nonneg S.lever.le S.tangent) ht)

theorem full_lower (hz : z ∈ P.full S) (t : ℝ) (ht : t ∈ Icc 0 S.M) :
    |P.signed t (max 0 (S.extreme t - S.I))| ≤ z := by
  obtain ⟨f, hf, h⟩ := hz
  apply le_trans _ (h t S.F S.T (extreme_state ht))
  have hd : max 0 (S.extreme t - S.I) ≤ |S.demand t S.F S.T - f t S.F S.T| :=
    max_le (abs_nonneg _) ((sub_le_sub_left (abs_le.mp (hf _ _ _)).2 _).trans (le_abs_self _))
  simpa only [abs_of_nonneg ht.1] using P.profile_lower (le_max_left _ _) hd

theorem full_upper (hz : ∀ t ∈ Icc 0 S.M, |P.signed t (max 0 (S.extreme t - S.I))| ≤ z) :
    z ∈ P.full S := by
  refine ⟨fun m A Z => S.command (S.demand m A Z), fun _ _ _ => S.command_le _, ?_⟩
  intro m A Z hs
  refine le_trans (P.profile_upper (le_max_left _ _) ?_) (hz |m| ⟨abs_nonneg m, hs.1⟩)
  have hd := abs_le.mp (Section.demand_le (m := m) hs.2.1 hs.2.2)
  have h₀ := le_max_left (0 : ℝ) (S.extreme |m| - S.I)
  have h₁ := le_max_right (0 : ℝ) (S.extreme |m| - S.I)
  simp only [Section.command, Set.coe_projIcc, abs_le]
  constructor
  · rw [le_sub_comm]
    exact max_le (by linarith) (min_le_of_right_le (by linarith))
  · rw [sub_le_comm]
    exact le_max_of_le_right (le_min (by linarith) (by linarith))

theorem full_least (hf : P.fits S) : IsLeast (P.full S) (P.informed S) :=
  least_profile ⟨fun _ _ _ => 0, fun _ _ _ => by simpa using S.reach,
    fun _ _ _ hs => loss_le_one hf hs (by simpa using S.reach)⟩
    (fun _ hz => full_lower hz) (fun _ hz => full_upper hz)

theorem fixed_lower (hz : z ∈ P.fixed S) (t : ℝ) (ht : t ∈ Icc 0 S.M) :
    |P.signed t (S.extreme t)| ≤ z := by
  obtain ⟨u, _, h⟩ := hz
  rcases le_total u 0 with hu | hu
  · have hd : S.extreme t ≤ |S.demand t S.F S.T - u| :=
      by
        apply le_trans _ (le_abs_self _)
        change S.extreme t ≤ S.extreme t - u
        linarith
    have h' := (P.profile_lower (extreme_pos S ht.1) hd).trans (h _ _ _ (extreme_state ht))
    rwa [abs_of_nonneg ht.1] at h'
  · have hs : S.state (-t) (-S.F) S.T := by
      simpa only [Section.state, abs_neg] using extreme_state ht
    have hd : S.extreme t ≤ |S.demand (-t) (-S.F) S.T - u| := by
      apply le_trans _ (neg_le_abs _)
      unfold Section.demand Section.extreme
      linarith
    have h' := (P.profile_lower (extreme_pos S ht.1) hd).trans (h _ _ _ hs)
    rwa [abs_neg, abs_of_nonneg ht.1] at h'

theorem fixed_least (hf : P.fits S) : IsLeast (P.fixed S) (P.blind S) := by
  have hu : |(0 : ℝ)| ≤ S.I := by simpa using S.reach
  refine least_profile ⟨0, hu, fun _ _ _ hs => loss_le_one hf hs hu⟩
    (fun _ hz => fixed_lower hz) ?_
  intro z hz
  refine ⟨0, hu, fun m A Z hs => le_trans (P.profile_upper (extreme_pos S (abs_nonneg m)) ?_)
    (hz _ ⟨abs_nonneg m, hs.1⟩)⟩
  rw [sub_zero]
  exact Section.demand_le hs.2.1 hs.2.2

end Pulse

namespace Pulse

variable {P : Pulse} {S : Section} {σ H h t z : ℝ}

theorem radius_pos (S : Section) (hσ : 0 ≤ σ) (h : ℝ) (ht : 0 ≤ t) :
    0 ≤ S.radius σ h t :=
  le_max_of_le_right (add_nonneg (add_nonneg hσ (mul_nonneg S.tangent ht)) (abs_nonneg _))

theorem observed_lower (hσ : 0 ≤ σ) (hw : S.wide σ H) (hh : h ∈ Icc 0 H)
    (hz : z ∈ P.observed S σ h) (t : ℝ) (ht : t ∈ Icc 0 S.M) :
    |P.signed t (S.radius σ h t)| ≤ z := by
  obtain ⟨x, f, hf, hb⟩ := hz
  obtain ⟨m, A, Z, e, hs, he, hm, hd⟩ := Section.unavoidable hσ hw hh x f hf ht
  have ha := P.profile_lower (S := S) (m := m) (A := A) (Z := Z)
    (u := f (Section.reading x h m A e)) (radius_pos S hσ h ht.1) hd
  rw [hm] at ha
  exact ha.trans (hb _ _ _ _ hs he)

theorem observed_least (hf : P.fits S) (hσ : 0 ≤ σ) (hw : S.wide σ H)
    (hh : h ∈ Icc 0 H) : IsLeast (P.observed S σ h) (P.one S σ h) := by
  refine least_profile ⟨0, S.command, S.command_le,
    fun _ _ _ _ hs _ => loss_le_one hf hs (S.command_le _)⟩
      (fun _ hz => observed_lower hσ hw hh hz) ?_
  intro z hz
  refine ⟨0, S.command, S.command_le, fun m A Z e hs he => ?_⟩
  exact (P.profile_upper (radius_pos S hσ h (abs_nonneg m))
    (Section.centered_error h hs he)).trans (hz _ ⟨abs_nonneg m, hs.1⟩)

theorem no_cost (P : Pulse) (hI : S.extreme S.M ≤ S.I) : P.informed S = 0 := by
  have he : ((fun t => |P.signed t (max 0 (S.extreme t - S.I))|) '' Icc 0 S.M) = {0} := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h := sub_nonpos.mpr ((S.extreme_mono ht.2).trans hI)
      simp [max_eq_left h, signed, Transport.thick_zero]
    · rintro rfl
      have h := sub_nonpos.mpr ((S.extreme_mono S.nonneg).trans hI)
      exact ⟨0, ⟨le_rfl, S.nonneg⟩, by simp [max_eq_left h, signed, Transport.thick_zero]⟩
  unfold informed worst
  rw [he, csSup_singleton]

end Pulse

theorem information_values : ValueTarget := by
  intro P S hf
  have hfull := Pulse.full_least hf
  have hfixed := Pulse.fixed_least hf
  refine ⟨hfull, hfixed, P.no_cost, ?_⟩
  intro σ H h hσ _ hw hh
  have ho := Pulse.observed_least hf hσ hw hh
  refine ⟨ho, hfull.2 ?_, ho.2 ?_⟩
  · obtain ⟨x, f, hf', hb⟩ := ho.1
    exact ⟨fun m A _ => f (Section.reading x h m A 0), fun _ _ _ => hf' _,
      fun m A Z hs => hb m A Z 0 hs (by simpa using hσ)⟩
  · obtain ⟨u, hu, hb⟩ := hfixed.1
    exact ⟨0, fun _ => u, fun _ => hu, fun m A Z _ hs _ => hb m A Z hs⟩

end Fusion.Geometry
