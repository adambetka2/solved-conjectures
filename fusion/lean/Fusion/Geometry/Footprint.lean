module

public import Fusion.Geometry.TiltWindows

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Real Set Transport

variable {D : Hardware} {S : Section} {m N Z s t b : ℝ}

theorem finite_edges (D : Hardware) (S : Section) : (D.edges S).Finite := by
  let f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ :=
    fun p => D.C.requirement D.P.R p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have h (u : ℝ) : {v : ℝ | |v| = u}.Finite := by
    refine (Set.finite_singleton (-u) |>.insert u).subset ?_
    intro x hx
    have hu : 0 ≤ u := (abs_nonneg x).trans (show |x| = u from hx).le
    exact (abs_eq hu).mp hx
  refine (((h S.M).prod ((h (S.F + S.I)).prod ((h S.T).prod ((h 1).prod (h 1))))).image f).subset ?_
  rintro z ⟨m,N,Z,s,t,he,rfl⟩
  exact ⟨(m,N,Z,s,t), he, rfl⟩

theorem facing (S : Section) : S.extremal S.M (-(S.F + S.I)) S.T 1 1 :=
  ⟨abs_of_nonneg S.nonneg, by rw [abs_neg,abs_of_nonneg (add_nonneg S.normal S.reach)],
    abs_of_nonneg S.tangent, abs_one, abs_one⟩

theorem greatest (D : Hardware) (S : Section) : IsGreatest (D.edges S) (D.leastWindow S) :=
  Set.Nonempty.isGreatest_csSup ⟨_,_,_,_,_,_,facing S,rfl⟩ (D.finite_edges S)

theorem required_le (D : Hardware) (he : S.extremal m N Z s t) :
    D.C.requirement D.P.R m N Z s t ≤ D.leastWindow S :=
  (D.greatest S).2 ⟨_,_,_,_,_,he,rfl⟩

theorem admissible_root (hd : D.entry S) (he : S.extremal m N Z s t) :
    let K := D.C.plane m N Z s
    let a := s * m * t
    0 < D.C.radical D.P.R K a ∧ 0 < D.C.start K a + √(D.C.radical D.P.R K a) ∧
      D.C.rootHeight D.P.R K a ∈ Ioo D.C.η D.C.Q := by
  obtain ⟨hm,hn,hz,hs,ht⟩ := he
  have h := at_start hd hm.le hn.le hz.le hs
  rw [← Plate.signed_magnitude hs ht] at h
  obtain ⟨hr,ha,hv,_⟩ := Plate.root_data D.outward h
  exact ⟨hr,ha,hv⟩

theorem necessary_width (hd : D.entry S) :
    D.C.η + S.T + S.M * (D.C.D + (S.F + S.I)) < D.leastWindow S := by
  have he := facing S
  apply lt_of_lt_of_le _ (D.required_le he)
  have hh := (admissible_root hd he).2.2.1
  unfold Plate.requirement
  linarith

theorem width_pos (hd : D.entry S) : 0 < D.leastWindow S :=
  lt_of_le_of_lt (add_nonneg (add_nonneg D.C.shrinking S.tangent)
    (mul_nonneg S.nonneg (add_nonneg D.C.distance.le (add_nonneg S.normal S.reach))))
    (necessary_width hd)

theorem width_condition (hc : D.clear S) : D.leastWindow S ≤ D.C.B := by
  obtain ⟨m,N,Z,s,t,⟨hm,hn,hz,hs,ht⟩,he⟩ := (D.greatest S).1
  rw [he]
  exact Plate.width_of_pass D.outward (clear_plane hc hm.le hn.le hz.le) hs ht

theorem corner_room (he : D.entry S) (hb : D.leastWindow S ≤ D.C.B) (hm : |m| ≤ S.M)
    (hn : |N| = S.F + S.I) (hz : |Z| = S.T) : D.C.room D.P.R m N Z := by
  have hh := (necessary_width he).trans_le hb
  have hu := mul_nonneg S.nonneg
    (add_nonneg D.C.distance.le (add_nonneg S.normal S.reach))
  have hk (a : ℝ) (ha : |a| ≤ S.M) (s : ℝ) := at_start (s := s) he ha hn.le hz.le
  apply (Plate.room_iff D.outward).mp
  refine Plate.tilt_window S.nonneg hm (hn.trans_lt (housing he))
    (hz.trans_lt (by linarith [D.C.shrinking])) (fun a h s => hk a h (s := s)) ?_
  intro a ha
  exact Plate.pass_of_width D.outward (fun s => hk a ha.le (s := s))
    fun _ _ hs ht => (D.required_le ⟨ha,hn,hz,hs,ht⟩).trans hb

theorem width_sufficient (he : D.entry S) (hb : D.leastWindow S ≤ D.C.B) : D.clear S := by
  intro p
  let U := S.F + S.I
  have hU : 0 ≤ U := add_nonneg S.normal S.reach
  have hn : |p.A - p.u| ≤ U := (abs_sub _ _).trans (add_le_add p.state.2.1 p.current)
  have hn' := abs_le.mp hn
  obtain ⟨a,b,ha,hb',hab,h⟩ := (Convex.mem_Icc (neg_le_self hU)).mp hn'
  have hu (Z : ℝ) (hz : |Z| = S.T) : D.C.room D.P.R p.m (p.A - p.u) Z := by
    have hl := corner_room he hb p.state.1 (N := -U) (by rw [abs_neg,abs_of_nonneg hU]) hz
    have hr := corner_room he hb p.state.1 (abs_of_nonneg hU) hz
    have hi := Plate.mix_room D.outward hl hr ha hb' hab
    rwa [h, show a * Z + b * Z = Z by rw [← add_mul,hab,one_mul]] at hi
  obtain ⟨l,r,hl,hr,hlr,hy⟩ :=
    (Convex.mem_Icc (neg_le_self S.tangent)).mp (abs_le.mp p.state.2.2)
  have hv := Plate.mix_room D.outward (hu (-S.T) (by rw [abs_neg,abs_of_nonneg S.tangent]))
    (hu S.T (abs_of_nonneg S.tangent)) hl hr hlr
  rw [hy, ← add_mul, hlr, one_mul] at hv
  exact Plate.catches D.outward hv

theorem clear_iff (D : Hardware) (S : Section) :
    D.clear S ↔ D.entry S ∧ D.leastWindow S ≤ D.C.B :=
  ⟨fun h => ⟨entry_of_clear h, width_condition h⟩, fun h => width_sufficient h.1 h.2⟩

theorem smallest (he : D.entry S) :
    IsLeast {b | ∃ hb : 0 < b, (D.window b hb).clear S} (D.leastWindow S) := by
  refine ⟨⟨width_pos he, width_sufficient (D := D.window _ (width_pos he)) he le_rfl⟩, ?_⟩
  rintro b ⟨hb,h⟩
  exact width_condition h

end Fusion.Geometry.Hardware
