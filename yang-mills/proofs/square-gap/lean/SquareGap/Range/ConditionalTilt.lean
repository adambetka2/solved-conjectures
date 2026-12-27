module

public import SquareGap.Range.AngularTest

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

namespace Results.YMSquareBound.Range
namespace Direction

variable {S T : Fun (Fin 2)} {n c r : ℝ}

def TiltError (S T : Fun (Fin 2)) (c : ℝ) : Fun (Fin 2) :=
  ⟨fun w => Real.exp (T w - S w - c) - 1,
    ((T.continuous.sub S.continuous).sub continuous_const).rexp.sub continuous_const⟩

def Small (S T : Fun (Fin 2)) (c n : ℝ) : Prop :=
  ∀ (i : Fin 2) (w : Fin 2 → SU2),
    singleLinkCond S i (fun v => (Real.exp (T v - S v - c) - 1)^2) w ≤ n^2

lemma Small.weight (h : Small S T c n) {i : Fin 2} (F : Fun (Fin 2))
    (hf : ∀ U u, F (Function.update U i u) = F U) :
    let E := TiltError S T c
    (heatBath S).form (F * E) (F * E) ≤ n^2 * (heatBath S).form F F := by
  intro E
  let G := avg S i (E * E)
  have he (U) : G U ≤ n^2 := by
    have d := h i U
    simp only [pow_two] at d ⊢
    exact d
  let H := F * F
  have hh (U u) : H (Function.update U i u) = H U := by
    change F _ * F _ = F U * F U
    rw [hf]
  have pull : gibbsExpect S (G * H : Fun (Fin 2)) = gibbsExpect S (E * E * H : Fun (Fin 2)) :=
    gibbsExpect_singleLinkCond_mul (measurable S) (bounded S) (measurable (E*E)) (bounded (E*E))
      (measurable H) (bounded H) i hh
  have main := Results.YMPlaquetteGap.expect_nonneg S (H := (n^2 • H - G * H : Fun (Fin 2))) fun U => by
    change 0 ≤ n^2 * (F U * F U) - G U * (F U * F U)
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (he U) (mul_self_nonneg _))
  rw [← form_one, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    form_one, form_one, pull,sub_nonneg] at main
  have iden : E * E * H = F * E * (F * E) := by unfold H; ring
  rw [iden] at main
  exact main

lemma Small.compare (h : Small S T c n) {i : Fin 2} (F G : Fun (Fin 2))
    (hf : ∀ U u, F (Function.update U i u) = F U) :
    let Z := gibbsExpect S fun w => Real.exp (T w - S w - c)
    (Z * (heatBath T).form F G - (heatBath S).form F G)^2 ≤
      n^2 * ((heatBath S).form F F * (heatBath S).form G G) := by
  intro Z
  let E := TiltError S T c
  have zp : Z ≠ 0 := by
    have e := expect_ratio (S := S) (T := T) (c := c) (1 : Fun (Fin 2))
    have o : gibbsExpect T (1 : Fun (Fin 2)) = 1 :=
      (form_one T 1).symm.trans (heatBath T).form_one
    intro z
    dsimp only [Z] at z
    rw [o,z,div_zero] at e
    exact one_ne_zero e
  have d : Z * (heatBath T).form F G - (heatBath S).form F G = (heatBath S).form (F*E) G := by
    have e := expect_ratio (S := S) (T := T) (c := c) (F*G)
    apply sub_eq_iff_eq_add.mpr
    rw [← LinearMap.add_apply, ← map_add]
    change Z * gibbsExpect T (F*G : Fun (Fin 2)) = gibbsExpect S ((F*E + F)*G : Fun (Fin 2))
    rw [e,mul_div_cancel₀ _ zp]
    congr 1
    ext w
    change F w * G w * Real.exp (T w - S w - c) = (F w * (Real.exp (T w - S w - c)-1) + F w)*G w
    ring
  rw [d]
  refine ((heatBath S).sq_le _ _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.weight F hf) ((heatBath S).nonneg G)

lemma Small.lower (h : Small S T c n) (hn : 0 ≤ n) {i : Fin 2} (F : Fun (Fin 2))
    (hf : ∀ U u, F (Function.update U i u) = F U) :
    let Z := gibbsExpect S fun w => Real.exp (T w - S w - c)
    (1-n) * (heatBath S).form F F ≤ Z * (heatBath T).form F F := by
  intro Z
  have cmp := h.compare F F hf
  dsimp only at cmp
  rw [← pow_two,← mul_pow] at cmp
  have p := mul_nonneg hn ((heatBath S).nonneg F)
  have f := (abs_le.mp (abs_le_of_sq_le_sq cmp p)).1
  linarith only [f]

lemma Small.bias (h : Small S T c n) {i : Fin 2} (F : Fun (Fin 2))
    (hf : ∀ U u, F (Function.update U i u) = F U) (hz : (heatBath T).form F 1 = 0) :
    gibbsExpect S F ^ 2 ≤ n^2 * (heatBath S).form F F := by
  have cmp := h.compare F 1 hf
  dsimp only at cmp
  have e : (heatBath S).form 1 1 = 1 := (heatBath S).form_one
  have f : (heatBath S).form F 1 = gibbsExpect S F := form_one S F
  rwa [hz,mul_zero,zero_sub,neg_sq,e,mul_one,f] at cmp

theorem Small.link (h : Small S T c n) (g : Linked S r)
    (hr : 0 ≤ r) (hn : 0 ≤ n) (hn' : n < 1) : Linked T ((r+n+n^2)/(1-n)) := by
  intro f q
  let Z := gibbsExpect S fun w => Real.exp (T w - S w - c)
  have zpos : 0 < Z := by
    have e := h.lower hn (i := 0) 1 (fun _ _ => rfl)
    change (1-n) * (heatBath S).form (heatBath S).one (heatBath S).one ≤
      Z * (heatBath T).form (heatBath T).one (heatBath T).one at e
    rw [(heatBath S).form_one,(heatBath T).form_one,mul_one,mul_one] at e
    exact (sub_pos.mpr hn').trans_le e
  let f' := f - gibbsExpect T (fun w => f (w 0)) • (1 : Obs)
  let q' := q - gibbsExpect T (fun w => q (w 1)) • (1 : Obs)
  let X := coord 0 f'
  let Y := coord 1 q'
  have hx := coord_indep 0 1 (by decide) f'
  have hy := coord_indep 1 0 (by decide) q'
  obtain ⟨ox,oy,xx,yy,xy⟩ := centered T f q
  have xx' : (heatBath S).form X X = gibbsExpect S fun w => f' (w 0)^2 :=
    congrArg (gibbsExpect S) (funext fun w => (pow_two (f' (w 0))).symm)
  have yy' : (heatBath S).form Y Y = gibbsExpect S fun w => q' (w 1)^2 :=
    congrArg (gibbsExpect S) (funext fun w => (pow_two (q' (w 1))).symm)
  have link : ((heatBath S).form X Y - gibbsExpect S X * gibbsExpect S Y)^2 ≤ r^2 *
      (((heatBath S).form X X - gibbsExpect S X ^ 2) * ((heatBath S).form Y Y - gibbsExpect S Y ^ 2)) := by
    rw [xx', yy']
    exact g f' q'
  have main := scalar_tilt hr hn hn' ((heatBath S).nonneg X) ((heatBath S).nonneg Y) link
    (h.bias X hx ox) (h.bias Y hy oy) (h.compare X Y hx)
    (show Z * (heatBath T).form X Y = (heatBath S).form X Y +
      (Z * (heatBath T).form X Y - (heatBath S).form X Y) by ring)
    (h.lower hn X hx) (h.lower hn Y hy)
  rw [← xy,← xx,← yy]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos zpos)
  change (Z * (heatBath T).form X Y)^2 ≤ _ * (Z * (heatBath T).form X X * (Z * (heatBath T).form Y Y)) at main
  rw [mul_pow,mul_mul_mul_comm Z _ Z,← pow_two Z,mul_left_comm _ (Z^2)] at main
  exact main

end Direction

end Results.YMSquareBound.Range
