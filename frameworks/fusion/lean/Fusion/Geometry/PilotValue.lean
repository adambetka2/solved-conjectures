module

public import Fusion.Geometry.PilotConflict
public import Fusion.Geometry.PilotPolicy
public import Fusion.Geometry.ScanCatalogue

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Pilot

open Set Real Transport Island

open MeasureTheory CellTest Strip

variable {W : ScanRange} {T : Rig} {D : Limits} {s : State} {p : Trial T} {F : Flux T.c}
    {β η j C L h x y z u b : ℝ} {φ ψ : ℝ → ℝ}

variable {n : ℕ} {ε A B : ℝ}

theorem centered {q r s : Readout n} (hr : q.discrepancy r ≤ ε/2)
    (hs : q.discrepancy s ≤ ε/2) : r.discrepancy s ≤ ε := by
  have hh : r.discrepancy s ≤ q.discrepancy r+q.discrepancy s := by
    unfold Readout.discrepancy
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have he (x y z : ℝ) : |y-z| ≤ |x-y|+|x-z| :=
      (abs_sub_le y x z).trans_eq (by rw [abs_sub_comm y x])
    linarith only [he (q.plus i) (r.plus i) (s.plus i),he (q.minus i) (r.minus i) (s.minus i),
      he (q.high i) (r.high i) (s.high i),he (q.low i) (r.low i) (s.low i)]
  linarith only [hr,hs,hh]

theorem reference_family (hv : D.valid) (ha : 0 < A) (hb : A ≤ B)
    {r : Catalogue W n} (hr : r.common A (D.Ω+D.I) (ε/2)) :
    ∃ q : ℝ → Catalogue W n, D.cameras B ε q := by
  have he (Z : Query W n) : ∃ q, Z.reference B q := by
    obtain ⟨F,P,hf,hp⟩ := Rig.physical_record Z.covered.1 Z.sign (ha.le.trans hb) 0
    exact ⟨Z.record F P,Z.record_unit hf hp,F,P,hf,hp,rfl⟩
  choose q hq using he
  refine ⟨fun _ => q,?_⟩
  intro j hj Z
  refine ⟨hq Z,?_⟩
  obtain ⟨F,P,hf,hp,heq⟩ := (hq Z).2
  have ht := ((hr Z).2 B 0 hb (by rw [abs_zero]; exact add_nonneg hv.1 hv.2.1)).2 F P hf hp
  intro β hβ ω hw
  have hg := (hr Z).2 β (ω+j) (hb.trans hβ) ((abs_add_le _ _).trans (add_le_add hw hj))
  refine ⟨hg.1,?_⟩
  intro G Q hg' hq'
  change (q Z).discrepancy (Z.record G Q) ≤ ε
  rw [heq]
  exact centered ht (hg.2 G Q hg' hq')

theorem control_value : PilotControlTarget := by
  intro W hw
  obtain ⟨L,hL,hg⟩ := grade_family hw
  refine ⟨L,hL,?_⟩
  intro D hv hl n ε h he hh
  obtain ⟨B,C,hB,hC,hb⟩ := station_range hw hv (hg D.L hl) (hL.le.trans hl) hh
  obtain ⟨A,hA,r,hr,_⟩ := plate_scan W n (D.Ω+D.I) (ε/2)
    hw (add_nonneg hv.1 hv.2.1) (by positivity)
  obtain ⟨q,hq⟩ := reference_family hv hA (le_max_left A B) hr
  refine ⟨max A B,3*C,hB.trans (le_max_right _ _),by positivity,q,hq,?_⟩
  intro T ht β hβ η hη
  have a := hb T ht β ((le_max_right A B).trans hβ)
  exact ⟨a.uniform hη,a.policies,a.conflicts hη⟩

end Fusion.Geometry.Pilot
