module

public import Fusion.Geometry.Probe
public import Fusion.Geometry.Conflict

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

theorem Bank.noiseless {n : ℕ} (X : Bank n) (a : Axis) (m A : ℝ) :
    X.reports a m A (fun i => A + X.trace a m i) := by
  refine ⟨0, by simpa using X.bias_nonneg, fun i => ?_⟩
  simpa using X.noise_nonneg i

namespace Section

variable {i j : ℕ} {S : Section} {X : Bank i} {Y : Bank j} {W : ℝ → ℝ}
  {π : ((Fin i → ℝ) × (Fin j → ℝ)) → ℝ}

theorem current_necessary (h : S.controls X Y W π) (t : ℝ) (ht : t ∈ Icc 0 S.M) :
    S.extreme t - S.I ≤ W t := by
  have hc := h.2 (fun i => S.F + X.trace .normal t i, fun j => S.T + Y.trace .tangent t j)
    t S.F S.T ⟨⟨(abs_of_nonneg ht.1).le.trans ht.2,
    (abs_of_nonneg S.normal).le,(abs_of_nonneg S.tangent).le⟩,
    X.noiseless .normal _ _,Y.noiseless .tangent _ _⟩
  rw [abs_of_nonneg ht.1] at hc
  exact le_trans (sub_le_sub_left ((le_abs_self _).trans (h.1 _)) _) ((le_abs_self _).trans hc)

theorem reading_necessary (h : S.controls X Y W π) {m k z : ℝ} (hd : S.paired X Y m k z) :
    z ≤ W |m| + W |k| := by
  obtain ⟨v,A,Z,A',Z',hs,hs',hle⟩ := hd
  linarith [(abs_le.mp (h.2 v m A Z hs)).2, (abs_le.mp (h.2 v k A' Z' hs')).1]

theorem steering_safe (hc : ∀ t ∈ Icc 0 S.M, S.extreme t - S.I ≤ W t)
    (hp : ∀ m k z, S.paired X Y m k z → z ≤ W |m| + W |k|) :
    S.controls X Y W (S.steering X Y W) := by
  refine ⟨fun v => S.command_le _, ?_⟩
  intro v m A Z h
  let V := insert (-S.I) {z | ∃ m A Z, S.compatible X Y v m A Z ∧ z = S.demand m A Z - W |m|}
  have hi : -S.I ∈ V := mem_insert _ _
  have hlu (m A Z : ℝ) (hs : S.compatible X Y v m A Z) :
      -S.I - W |m| ≤ S.demand m A Z ∧ S.demand m A Z - W |m| ≤ S.I := by
    have hw := hc _ ⟨abs_nonneg _,hs.1.1⟩
    have ha := abs_le.mp (demand_le (m := m) hs.1.2.1 hs.1.2.2)
    constructor <;> linarith
  have hu : ∀ z ∈ V, z ≤ S.I := by
    rintro z (rfl | ⟨k,A',Z',hs,rfl⟩)
    · exact neg_le_self S.reach
    · exact (hlu k A' Z' hs).2
  have hb : BddAbove V := ⟨S.I,hu⟩
  have hlo : S.demand m A Z - W |m| ≤ sSup V :=
    le_csSup hb (Or.inr ⟨m,A,Z,h,rfl⟩)
  have hhi : sSup V ≤ S.demand m A Z + W |m| := by
    apply csSup_le ⟨_,hi⟩
    rintro z (rfl | ⟨k,A',Z',hs,rfl⟩)
    · linarith [(hlu m A Z h).1]
    · have hkw := hp k m _ ⟨v,A',Z',A,Z,hs,h,le_rfl⟩
      linarith
  change |S.demand m A Z - S.command (sSup V)| ≤ W |m|
  rw [command, Set.projIcc_of_mem _ (show sSup V ∈ Icc (-S.I) S.I from
    ⟨le_csSup hb hi,csSup_le ⟨_,hi⟩ hu⟩)]
  exact abs_le.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩

theorem from_array (ht : S.arrayTest X Y W) :
    S.controls X Y W (S.steering X Y W) := by
  apply steering_safe ht.1
  intro m k z hd
  obtain ⟨hf,δ,hδ,hl⟩ := paired_bound hd
  obtain ⟨_,_,_,_,_,h,h',_⟩ := hd
  exact hl.trans (ht.2 m k h.1.1 h'.1.1 hf δ hδ)

end Section

theorem array_design : ArrayTarget := by
  intro i j S X Y W
  refine ⟨⟨?_,fun ht => ⟨_,Section.from_array ht⟩⟩,Section.from_array⟩
  rintro ⟨π,h⟩
  exact ⟨Section.current_necessary h, fun _ _ hm hk hf _ hδ =>
    Section.reading_necessary h (Section.realize_contrast hm hk hf hδ)⟩

end Fusion.Geometry
