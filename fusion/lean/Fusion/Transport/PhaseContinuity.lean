module

public import Fusion.Transport.PhaseBalance
public import Fusion.Transport.IslandRegularity

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Dispersion

open Island CellTest Geometry Filter Topology Set

variable {P Q : Profile}

theorem smoothAt.family (h : smoothAt 2 P) :
    ContDiff ℝ 2 (Function.uncurry fun z : Site => P z.1) :=
  ContDiff.comp h (contDiff_fst.fst.prodMk contDiff_snd)

theorem smoothAt.cont (h : smoothAt 2 P) :
    Continuous (fun z : Site => P z.1 z.2) := ContDiff.continuous h

theorem smoothAt.run (h : smoothAt 2 P) :
    Continuous (fun z : Site => Wave.run (P z.1) z.2) :=
  (h.family.fderiv_apply (n := 1) contDiff_snd (contDiff_snd.fst.prodMk contDiff_snd.snd.neg) le_rfl).continuous

theorem smoothAt.channel (h : smoothAt 2 P) :
    Continuous (fun z : Site => Wave.channel (P z.1) z.2) :=
  (h.family.fderiv_apply (n := 1) contDiff_snd (contDiff_snd.snd.prodMk contDiff_snd.fst) le_rfl).continuous

theorem smoothAt.gradient (h : smoothAt 2 P) :
    Continuous (fun z : Site => Wave.gradient z.1.1.1 (P z.1) z.2) := by
  have hp : ContDiff ℝ 1 (fun z : Site => Wave.swing z.1.1.1 z.2) := by
    unfold Wave.swing heightSq
    fun_prop
  refine (h.family.fderiv_apply contDiff_snd hp le_rfl).continuous.congr ?_
  intro z
  exact (Wave.swing_rate (h.slice _) _ _).symm

theorem smoothAt.slope (h : smoothAt 2 P) (i : ℝ) :
    Continuous (fun z : Site => Dispersion.slope (P z.1) z.2 i) := by
  have hf : ContDiff ℝ 2 (Function.uncurry fun z : Site => Island.diagonal z.2.1 z.2.2 i (P z.1)) :=
    h.family.comp (contDiff_fst.prodMk ((contDiff_fst.snd.fst.add contDiff_snd).prodMk
      (contDiff_fst.snd.snd.add (contDiff_const.mul contDiff_snd))))
  exact (derivatives_at_zero hf).1

theorem smoothAt.perp (h : smoothAt 2 P) :
    Continuous (fun z : Site => perpendicular z.1.1.1 (P z.1) z.2.1 z.2.2) :=
  perpendicular_continuous h.family contDiff_snd.fst contDiff_snd.snd continuous_fst.fst.fst

theorem smoothAt.acceleration (h : smoothAt 2 P) :
    Continuous (fun z : Site => Dispersion.acceleration (P z.1) z.2) := by
  have ht : ContDiff ℝ 2 (Function.uncurry fun z : Site => orbit z.2.1 z.2.2 (P z.1)) :=
    h.family.comp (contDiff_fst.prodMk ((contDiff_fst.snd.fst.mul contDiff_snd.exp).prodMk
      (contDiff_fst.snd.snd.mul contDiff_snd.neg.exp)))
  exact (derivatives_at_zero ht).2

theorem smoothAt.cross (h : smoothAt 2 P) (g : smoothAt 2 Q) :
    Continuous (fun z : Site => Dispersion.cross z.1 (P z.1) (Q z.1) z.2) :=
  (((h.slope (-1)).mul (g.slope (-1))).add
    ((height_smooth.lower.cont.mul (h.slope 1)).mul (g.slope 1))).div_const _

theorem coupling_cont : Continuous (fun z : Site => coupling z.1 z.2) :=
  height_smooth.lower.cont.mul strength_smooth.lower.cont

theorem speed_cont : Continuous (fun z : Site => speed z.1 z.2) :=
  height_smooth.lower.cont.sqrt.mul strength_smooth.lower.cont

abbrev Station := (ℝ × ℝ × ℝ) × Site

theorem smoothAt.joint (h : smoothAt 2 P) (g : smoothAt 2 Q) :
    Continuous (fun z : Station => Dispersion.joint z.2.1 z.1.1 (P z.2.1) (Q z.2.1) z.2.2) :=
  (((coupling_cont.mul h.run).mul g.run).comp continuous_snd).add
    ((continuous_fst.fst.pow 2).mul ((h.cross g).comp continuous_snd))

theorem smoothAt.slow (h : smoothAt 2 P) :
    Continuous (fun z : Station => Dispersion.slow z.2.1 z.1.1 z.1.2.1 (P z.2.1) z.2.2) :=
  ((((coupling_cont.mul h.acceleration).add (change_smooth.lower.cont.mul h.run)).comp
    continuous_snd).add ((continuous_fst.fst.pow 2).mul (h.perp.comp continuous_snd))).add
      (((speed_cont.comp continuous_snd).mul continuous_fst.snd.fst).mul (h.channel.comp continuous_snd))

theorem constant_duration (B : FlightBox) : smoothAt 2 (fun _ => duration B) :=
  (duration_smooth B).comp contDiff_snd

end Dispersion

end Fusion.Transport
