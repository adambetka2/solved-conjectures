module

public import Fusion.Geometry.PixelCuts
public import Fusion.Geometry.PixelMass

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Query

open Set Real Transport Island

open Classical

variable {W : ScanRange} {n : ℕ} (Z : Query W n) {F G : Flux Z.T.c} {P Q : Camera Z.T.c}

theorem record_distance {ε : ℝ} (h : F.perFace G ε)
    (hp : Z.T.exactCamera F P) (hq : Z.T.exactCamera G Q) :
    Readout.discrepancy (Z.record F P) (Z.record G Q) ≤ 4*((n:ℝ)+1)*ε := by
  calc
    _ ≤ ∑ _ : Fin (n+1), (ε+ε+ε+ε) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨A,hA,hA',ha⟩ := Rig.plate_cut Z.covered.1 abs_one Z.banks.plus i
      obtain ⟨B,hB,hB',hb⟩ := Rig.plate_cut Z.covered.1 (by norm_num : |(-1:ℝ)| = 1) Z.banks.minus i
      have hm : Monotone (Subtype.val : Segment Z.T.c.R → ℝ) := fun _ _ hle => hle
      obtain ⟨C,hC,hC',hc⟩ := Z.banks.high.label_cut hm Z.T.c.span Z.T.c.depth.ne' i
      obtain ⟨D,hD,hD',hd⟩ := Z.banks.low.label_cut hm Z.T.c.span (neg_ne_zero.mpr Z.T.c.depth.ne') i
      dsimp only [record]
      rw [ha _ _ hp.2.2.1,ha _ _ hq.2.2.1,hb _ _ hp.2.2.2,hb _ _ hq.2.2.2,hc,hc,hd,hd]
      simp only [oriented,ite_true,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1),one_mul,neg_one_mul]
      exact add_le_add (add_le_add (add_le_add (h A hA hA').1 (h B hB hB').2.1)
        (h C hC hC').2.2.1) (h D hD hD').2.2.2
    _ = _ := by simp; ring

end Fusion.Geometry.Query
