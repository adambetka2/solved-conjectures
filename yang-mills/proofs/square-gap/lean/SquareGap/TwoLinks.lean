module

public import PlaquetteGap
public import SquareGap.FieldTransport

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)
open YMMassGap.NonabelianRigidity
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

namespace Results.YMSquareBound

section Variance

variable {E : Type*} [Fintype E] [DecidableEq E] {S : Action E}
  {A : E → (E → SU2) → Fin 4 → ℝ} {a : E → E → ℝ}

def Far (A : E → (E → SU2) → Fin 4 → ℝ) (k : E → ℝ) : Prop :=
  ∀ (e : E) (U V : E → SU2), ∀ t ∈ Set.Icc (0 : ℝ) 1, k e ≤ √(qnormSq fun j => A e V j + t * (A e U - A e V) j)

lemma cond_move (h : LinearInLinks S.val A a) {k : E → ℝ} (hk : ∀ e, 0 ≤ k e) (far : Far A k) (F : LipFun S) {e d : E}
    (hd : d ≠ e) (U : E → SU2) (u w : SU2) :
    |(LipFun.cond h e F).toFun (Function.update U d u) - (LipFun.cond h e F).toFun (Function.update U d w)| ≤
      (LipFun.lip d F + a e d * cap (k e) * LipFun.lip e F) * su2ChordDist u w := by
  rw [LipFun.cond_apply, LipFun.cond_apply, cond_eq h, cond_eq h]
  set X := Function.update U d u
  set Y := Function.update U d w
  have cont : ∀ Z : E → SU2, Continuous fun x : SU2 => F.toFun (Function.update Z e x) := fun Z =>
    F.continuous.comp (continuous_update_right e Z)
  have swap : ∀ (v x : SU2), Function.update (Function.update U d v) e x =
      Function.update (Function.update U e x) d v := fun v x => Function.update_comm hd v x U
  have first : |su2Expect (A e X) (fun x => F.toFun (Function.update X e x)) -
      su2Expect (A e X) (fun x => F.toFun (Function.update Y e x))| ≤ LipFun.lip d F * su2ChordDist u w := by
    refine abs_su2Expect_sub_le_of_uniform _ (cont X) (cont Y) fun x => ?_
    simp only [X, Y, swap]
    exact LipFun.sub_le_lip d F _ u w
  have second : |su2Expect (A e X) (fun x => F.toFun (Function.update Y e x)) -
      su2Expect (A e Y) (fun x => F.toFun (Function.update Y e x))| ≤
        cap (k e) * LipFun.lip e F * √(qnormSq (A e X - A e Y)) :=
    transport (hk e) (far e X Y) (LipFun.lip_nonneg e F) fun x y => LipFun.sub_le_lip e F Y x y
  have move : √(qnormSq (A e X - A e Y)) ≤ a e d * su2ChordDist u w := by
    have := h.move e d X Y fun x hx => by simp [X, Y, Function.update_of_ne hx]
    simpa [X, Y] using this
  have third := second.trans (mul_le_mul_of_nonneg_left move
    (mul_nonneg (cap_pos (k e)).le (LipFun.lip_nonneg e F)))
  calc _ = |(su2Expect (A e X) (fun x => F.toFun (Function.update X e x)) -
        su2Expect (A e X) (fun x => F.toFun (Function.update Y e x))) +
        (su2Expect (A e X) (fun x => F.toFun (Function.update Y e x)) -
        su2Expect (A e Y) (fun x => F.toFun (Function.update Y e x)))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add first third)
    _ = _ := by ring

def root (k : ℝ) : ℝ := √(cap k)

lemma root_pos (k : ℝ) : 0 < root k := Real.sqrt_pos.mpr (cap_pos k)

lemma root_sq (k : ℝ) : root k * root k = cap k := Real.mul_self_sqrt (cap_pos k).le

def scale (k : E → ℝ) (e : E) : ℝ := root (k e) * ∑ d, (root (k d))⁻¹

lemma one_le_scale (k : E → ℝ) (e : E) : 1 ≤ scale k e := by
  have h := single_le_sum (f := fun d => (root (k d))⁻¹) (fun d _ => (inv_pos.mpr (root_pos (k d))).le) (mem_univ e)
  calc (1 : ℝ) = root (k e) * (root (k e))⁻¹ := (mul_inv_cancel₀ (root_pos _).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h (root_pos _).le

def fieldSystem (h : LinearInLinks S.val A a) {k : E → ℝ} (hk : ∀ e, 0 ≤ k e) (far : Far A k) :
    GlauberW1System E (LipFun S) :=
  { system h with
    C := fun e d => a e d * (root (k e) * root (k d))
    C_nonneg := fun e d => mul_nonneg (h.nonneg e d) (mul_pos (root_pos _) (root_pos _)).le
    C_diag := fun e => by rw [h.diag, zero_mul]
    C_symm := fun e d => by rw [h.symm, mul_comm (root (k e))]
    lip := fun e F => scale k e * LipFun.lip e F
    lip_nonneg := fun e F => mul_nonneg (zero_le_one.trans (one_le_scale k e)) (LipFun.lip_nonneg e F)
    lip_add := fun e F G => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left ((system h).lip_add e F G) (zero_le_one.trans (one_le_scale k e))
    lip_smul := fun e {c} hc F => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((system h).lip_smul e hc F) (zero_le_one.trans (one_le_scale k e))
    lip_sub_vac := fun e F c => congrArg (scale k e * ·) ((system h).lip_sub_vac e F c)
    gNorm_le_lip := fun e F => ((system h).gNorm_le_lip e F).trans
      (le_mul_of_one_le_left (LipFun.lip_nonneg e F) (one_le_scale k e))
    cond_lip_self := fun e F => by
      have : LipFun.lip e (LipFun.cond h e F) = 0 := (system h).cond_lip_self e F
      change scale k e * LipFun.lip e (LipFun.cond h e F) = 0
      rw [this, mul_zero]
    cond_lip_other := fun e d F hde => by
      have main := LipFun.lip_le d (LipFun.cond h e F)
        (add_nonneg (LipFun.lip_nonneg d F) (mul_nonneg (mul_nonneg (h.nonneg e d) (cap_pos (k e)).le)
          (LipFun.lip_nonneg e F))) fun U u w => cond_move h hk far F hde U u w
      refine (mul_le_mul_of_nonneg_left main (zero_le_one.trans (one_le_scale k d))).trans (le_of_eq ?_)
      unfold scale
      rw [← root_sq (k e)]; ring
    finLip := by
      obtain ⟨M, hM, bound⟩ := (system h).finLip
      refine ⟨M, hM, fun F hF => (bound F hF).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) hM)⟩
      exact le_mul_of_one_le_left (LipFun.lip_nonneg e F) (one_le_scale k e) }

theorem variance_le_cap [Nonempty E] (h : LinearInLinks S.val A a) {k : E → ℝ} {r : ℝ} (hk : ∀ e, 0 ≤ k e)
    (far : Far A k) (h0 : 0 ≤ r) (h1 : r < 1) (row : ∀ e, ∑ d, a e d * (root (k e) * root (k d)) ≤ r)
    {F : (E → SU2) → ℝ} {v : E → ℝ} (hF : IsLip F v) :
    (1 - r) * gibbsExpect S.val (fun U => (F U - gibbsExpect S.val F) ^ 2) ≤
      ∑ e, gibbsExpect S.val fun U => (F U - singleLinkCond S.val e F U) ^ 2 := by
  set x : LipFun S := ⟨F, v, hF⟩
  have main := (fieldSystem h hk far).glauber_w1_block_factorization (v := fun _ => 1) (γ := r)
    (fun _ => one_pos) h0 h1 (fun e => by
      change ∑ d, a e d * (root (k e) * root (k d)) * 1 ≤ r * 1
      simpa only [mul_one] using row e) x
  have left : (fieldSystem h hk far).var x = gibbsExpect S.val fun U => (F U - gibbsExpect S.val F) ^ 2 := by
    change ‖x - inner ℝ x (LipFun.vac : LipFun S) • (LipFun.vac : LipFun S)‖ ^ 2 = _
    rw [LipFun.norm_sq_eq]
    congr 1; funext U
    have : inner ℝ x (LipFun.vac : LipFun S) = gibbsExpect S.val F := by
      rw [LipFun.inner_eq]; congr 1; funext V; exact mul_one _
    rw [LipFun.sub_apply, LipFun.smul_apply, this]
    change (F U - gibbsExpect S.val F * 1) ^ 2 = _
    rw [mul_one]
  rw [left] at main
  refine main.trans (le_of_eq (sum_congr rfl fun e _ => ?_))
  change ‖x - LipFun.cond h e x‖ ^ 2 = _
  rw [LipFun.norm_sq_eq]
  congr 1; funext U; rw [LipFun.sub_apply]; rfl

end Variance

section Correlation

abbrev Obs := C(SU2, ℝ)

def coord (m : Fin 2) (f : Obs) : Fun (Fin 2) := ⟨fun w => f (w m), f.continuous.comp (continuous_apply m)⟩

def Linked (S : Fun (Fin 2)) (r : ℝ) : Prop := ∀ f g : Obs,
  (gibbsExpect S (fun w => f (w 0) * g (w 1)) - gibbsExpect S (fun w => f (w 0)) * gibbsExpect S fun w => g (w 1)) ^ 2 ≤
    r ^ 2 * ((gibbsExpect S (fun w => f (w 0) ^ 2) - gibbsExpect S (fun w => f (w 0)) ^ 2) *
      (gibbsExpect S (fun w => g (w 1) ^ 2) - gibbsExpect S (fun w => g (w 1)) ^ 2))

lemma scalar_corr {r x y p a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (pa : p ^ 2 ≤ a * y)
    (pb : p ^ 2 ≤ x * b) (cs : p ^ 2 ≤ x * y)
    (gap : ∀ s t : ℝ, (1 - r) * (s ^ 2 * x + 2 * (s * t) * p + t ^ 2 * y) ≤ s ^ 2 * (x - a) + t ^ 2 * (y - b)) :
    p ^ 2 ≤ r ^ 2 * (x * y) := by
  set q := √(x * y)
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have q2 : q ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx hy)
  have sx : √x ^ 2 = x := Real.sq_sqrt hx
  have sy : √y ^ 2 = y := Real.sq_sqrt hy
  have sq : √y * √x = q := by rw [mul_comm, ← Real.sqrt_mul hx]
  have pq : |p| ≤ q := Real.abs_le_sqrt cs
  have key : (1 - r) * (2 * (x * y) + 2 * q * |p|) ≤ 2 * (x * y) - 2 * p ^ 2 := by
    rcases le_total 0 p with h | h
    · have := gap (√y) (√x)
      rw [sx, sy, sq] at this
      rw [abs_of_nonneg h]
      nlinarith
    · have := gap (√y) (-√x)
      rw [neg_sq, sx, sy, mul_neg, sq] at this
      rw [abs_of_nonpos h]
      nlinarith
  rw [← q2, ← sq_abs p] at key
  have a0 : 0 ≤ |p| := abs_nonneg p
  have low : |p| ≤ r * q := by
    rcases q0.eq_or_lt with h | h
    · rw [← h] at pq ⊢; linarith
    · have : (q + |p|) * ((1 - r) * q - (q - |p|)) ≤ 0 := by nlinarith
      by_contra hneg
      push Not at hneg
      exact absurd this (not_le.mpr (mul_pos (by linarith) (by linarith)))
  calc p ^ 2 = |p| ^ 2 := (sq_abs p).symm
    _ ≤ (r * q) ^ 2 := pow_le_pow_left₀ a0 low 2
    _ = r ^ 2 * (x * y) := by rw [mul_pow, q2]

lemma coord_indep (m e : Fin 2) (h : m ≠ e) (f : Obs) (U : Fin 2 → SU2) (u : SU2) :
    coord m f (Function.update U e u) = coord m f U := by
  change f (Function.update U e u m) = f (U m)
  rw [Function.update_of_ne h]

lemma form_one (S F : Fun (Fin 2)) : (heatBath S).form F (heatBath S).one = gibbsExpect S F :=
  congrArg (gibbsExpect S) (funext fun _ => mul_one _)

lemma centered (S : Fun (Fin 2)) (f g : Obs) :
    let X : Fun (Fin 2) := coord 0 f - gibbsExpect S (fun w => f (w 0)) • (1 : Fun (Fin 2))
    let Y : Fun (Fin 2) := coord 1 g - gibbsExpect S (fun w => g (w 1)) • (1 : Fun (Fin 2))
    (heatBath S).form X 1 = 0 ∧ (heatBath S).form Y 1 = 0 ∧
      (heatBath S).form X X = gibbsExpect S (fun w => f (w 0) ^ 2) - gibbsExpect S (fun w => f (w 0)) ^ 2 ∧
      (heatBath S).form Y Y = gibbsExpect S (fun w => g (w 1) ^ 2) - gibbsExpect S (fun w => g (w 1)) ^ 2 ∧
      (heatBath S).form X Y = gibbsExpect S (fun w => f (w 0) * g (w 1)) -
        gibbsExpect S (fun w => f (w 0)) * gibbsExpect S fun w => g (w 1) := by
  intro X Y
  set B := heatBath S
  set mf := gibbsExpect S fun w => f (w 0)
  set mg := gibbsExpect S fun w => g (w 1)
  have unit : B.form 1 1 = 1 := B.form_one
  have ef : B.form (coord 0 f) 1 = mf := form_one S (coord 0 f)
  have eg : B.form (coord 1 g) 1 = mg := form_one S (coord 1 g)
  have ef' : B.form 1 (coord 0 f) = mf := by rw [B.symm, ef]
  have eg' : B.form 1 (coord 1 g) = mg := by rw [B.symm, eg]
  have sf : B.form (coord 0 f) (coord 0 f) = gibbsExpect S fun w => f (w 0) ^ 2 :=
    congrArg (gibbsExpect S) (funext fun w => (pow_two _).symm)
  have sg : B.form (coord 1 g) (coord 1 g) = gibbsExpect S fun w => g (w 1) ^ 2 :=
    congrArg (gibbsExpect S) (funext fun w => (pow_two _).symm)
  have pr : B.form (coord 0 f) (coord 1 g) = gibbsExpect S fun w => f (w 0) * g (w 1) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [X, Y, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ef, eg, ef', eg',
      unit, sf, sg, pr] <;> ring

lemma linked_lip {S : Fun (Fin 2)} {r : ℝ}
    (gap : ∀ F : Fun (Fin 2), (∃ v, IsLip (F : (Fin 2 → SU2) → ℝ) v) →
      (1 - r) * ((heatBath S).form F F - (heatBath S).form F (heatBath S).one ^ 2) ≤ ∑ e, (heatBath S).energy e F)
    {f g : Obs} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : ∀ u w : SU2, |f u - f w| ≤ c * su2ChordDist u w)
    (hg : ∀ u w : SU2, |g u - g w| ≤ d * su2ChordDist u w) :
    (gibbsExpect S (fun w => f (w 0) * g (w 1)) - gibbsExpect S (fun w => f (w 0)) *
      gibbsExpect S fun w => g (w 1)) ^ 2 ≤
    r ^ 2 * ((gibbsExpect S (fun w => f (w 0) ^ 2) - gibbsExpect S (fun w => f (w 0)) ^ 2) *
      (gibbsExpect S (fun w => g (w 1) ^ 2) - gibbsExpect S (fun w => g (w 1)) ^ 2)) := by
  set B := heatBath S
  obtain ⟨X1, Y1, xx, yy, xy⟩ := centered S f g
  set mf := gibbsExpect S fun w => f (w 0)
  set mg := gibbsExpect S fun w => g (w 1)
  set X : Fun (Fin 2) := coord 0 f - mf • (1 : Fun (Fin 2))
  set Y : Fun (Fin 2) := coord 1 g - mg • (1 : Fun (Fin 2))
  have X_free : B.avg 1 X = X := avg_of_indep S fun U u => by
    change coord 0 f (Function.update U 1 u) - mf * 1 = coord 0 f U - mf * 1
    rw [coord_indep 0 1 (by decide)]
  have Y_free : B.avg 0 Y = Y := avg_of_indep S fun U u => by
    change coord 1 g (Function.update U 0 u) - mg * 1 = coord 1 g U - mg * 1
    rw [coord_indep 1 0 (by decide)]
  have p1 : B.form X Y = B.form (B.avg 0 X) Y := by rw [B.avg_symm, Y_free]
  have p2 : B.form X Y = B.form X (B.avg 1 Y) := by rw [← B.avg_symm, X_free]
  have split : ∀ (e : Fin 2) (Z : Fun (Fin 2)), B.energy e Z = B.form Z Z - B.form (B.avg e Z) (B.avg e Z) :=
    fun e Z => by
      have h1 : B.form (B.avg e Z) (B.avg e Z) = B.form (B.avg e Z) Z := by rw [← B.avg_symm, B.avg_idem]
      have h2 : B.energy e Z = B.form (B.rest e Z) Z := (B.form_rest e Z Z).symm
      rw [h2, h1, B.rest_apply, map_sub, LinearMap.sub_apply]
  rw [← xy, ← xx, ← yy]
  refine scalar_corr (a := B.form (B.avg 0 X) (B.avg 0 X)) (b := B.form (B.avg 1 Y) (B.avg 1 Y)) (B.nonneg X)
    (B.nonneg Y) (by rw [p1]; exact B.sq_le _ _) (by rw [p2]; exact B.sq_le _ _) (B.sq_le _ _) fun s t => ?_
  have lip : ∃ v, IsLip ((s • X + t • Y : Fun (Fin 2)) : (Fin 2 → SU2) → ℝ) v := by
    refine ⟨![|s| * c, |t| * d], fun e => by fin_cases e <;> simp <;> positivity, fun U V e h => ?_⟩
    change |s * (f (U 0) - mf * 1) + t * (g (U 1) - mg * 1) - (s * (f (V 0) - mf * 1) + t * (g (V 1) - mg * 1))| ≤ _
    have e1 : s * (f (U 0) - mf * 1) + t * (g (U 1) - mg * 1) - (s * (f (V 0) - mf * 1) + t * (g (V 1) - mg * 1)) =
        s * (f (U 0) - f (V 0)) + t * (g (U 1) - g (V 1)) := by ring
    rw [e1]
    fin_cases e
    · have : U 1 = V 1 := h 1 (by decide)
      rw [this, sub_self, mul_zero, add_zero, abs_mul]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hf (U 0) (V 0)) (abs_nonneg s)
    · have : U 0 = V 0 := h 0 (by decide)
      rw [this, sub_self, mul_zero, zero_add, abs_mul]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hg (U 1) (V 1)) (abs_nonneg t)
  have main := gap _ lip
  have mean : B.form (s • X + t • Y) B.one = 0 := by
    change B.form (s • X + t • Y) 1 = 0
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [show B.form X 1 = 0 from X1, show B.form Y 1 = 0 from Y1]; ring
  have quad : B.form (s • X + t • Y) (s • X + t • Y) =
      s ^ 2 * B.form X X + 2 * (s * t) * B.form X Y + t ^ 2 * B.form Y Y := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, B.symm Y X]; ring
  have r0 : B.rest 0 (s • X + t • Y) = s • B.rest 0 X := by
    rw [map_add, map_smul, map_smul, B.rest_apply 0 Y, Y_free, sub_self, smul_zero, add_zero]
  have r1 : B.rest 1 (s • X + t • Y) = t • B.rest 1 Y := by
    rw [map_add, map_smul, map_smul, B.rest_apply 1 X, X_free, sub_self, smul_zero, zero_add]
  have e0 : B.energy 0 (s • X + t • Y) = s ^ 2 * B.energy 0 X := by
    unfold HeatBath.energy; rw [r0]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have e1 : B.energy 1 (s • X + t • Y) = t ^ 2 * B.energy 1 Y := by
    unfold HeatBath.energy; rw [r1]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  rw [mean, quad, Fin.sum_univ_two, e0, e1, split, split] at main
  linarith

def Tame (f : Obs) : Prop := ∃ c : ℝ, 0 ≤ c ∧ ∀ u w : SU2, |f u - f w| ≤ c * su2ChordDist u w

lemma tame_dense : DenseRange (Subtype.val : {f : Obs // Tame f} → Obs) := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  let F : Fun (Fin 4) := ⟨fun U => f (U 0), f.continuous.comp (continuous_apply 0)⟩
  have hF : F ∈ (lipschitz.topologicalClosure : Set (Fun (Fin 4))) := lipschitz_dense F
  rw [Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hF
  obtain ⟨G, ⟨v, hG⟩, hd⟩ := hF ε hε
  let g : Obs := ⟨fun u => G (Function.update 1 0 u), G.continuous.comp (continuous_update_right 0 1)⟩
  refine ⟨g, ⟨⟨g, v 0, hG.1 0, fun u w => ?_⟩, rfl⟩, lt_of_le_of_lt ?_ hd⟩
  · have := hG.2 (Function.update 1 0 u) (Function.update 1 0 w) 0 fun x hx => by simp [Function.update_of_ne hx]
    change |G (Function.update 1 0 u) - G (Function.update 1 0 w)| ≤ _
    simpa using this
  · refine (ContinuousMap.dist_le dist_nonneg).mpr fun u => ?_
    have := ContinuousMap.dist_apply_le_dist (f := F) (g := G) (Function.update 1 0 u)
    simpa [F, g] using this

lemma continuous_coord_map (m : Fin 2) : Continuous (coord m) :=
  ContinuousMap.continuous_precomp ⟨fun w : Fin 2 → SU2 => w m, continuous_apply m⟩

theorem linked_of_gap {S : Fun (Fin 2)} {r : ℝ}
    (gap : ∀ F : Fun (Fin 2), (∃ v, IsLip (F : (Fin 2 → SU2) → ℝ) v) →
      (1 - r) * ((heatBath S).form F F - (heatBath S).form F (heatBath S).one ^ 2) ≤ ∑ e, (heatBath S).energy e F) :
    Linked S r := by
  have E := continuous_expect S
  have c0 : Continuous fun q : Obs × Obs => coord 0 q.1 := (continuous_coord_map 0).comp continuous_fst
  have c1 : Continuous fun q : Obs × Obs => coord 1 q.2 := (continuous_coord_map 1).comp continuous_snd
  refine isClosed_property2 (p := fun f g : Obs => (gibbsExpect S (fun w => f (w 0) * g (w 1)) -
    gibbsExpect S (fun w => f (w 0)) * gibbsExpect S fun w => g (w 1)) ^ 2 ≤
      r ^ 2 * ((gibbsExpect S (fun w => f (w 0) ^ 2) - gibbsExpect S (fun w => f (w 0)) ^ 2) *
        (gibbsExpect S (fun w => g (w 1) ^ 2) - gibbsExpect S (fun w => g (w 1)) ^ 2))) tame_dense ?_ ?_
  · have k1 : Continuous fun q : Obs × Obs => gibbsExpect S fun w => q.1 (w 0) * q.2 (w 1) := E.comp (c0.mul c1)
    have k2 : Continuous fun q : Obs × Obs => gibbsExpect S fun w => q.1 (w 0) := E.comp c0
    have k3 : Continuous fun q : Obs × Obs => gibbsExpect S fun w => q.2 (w 1) := E.comp c1
    have k4 : Continuous fun q : Obs × Obs => gibbsExpect S fun w => q.1 (w 0) ^ 2 := E.comp (c0.pow 2)
    have k5 : Continuous fun q : Obs × Obs => gibbsExpect S fun w => q.2 (w 1) ^ 2 := E.comp (c1.pow 2)
    exact isClosed_le ((k1.sub (k2.mul k3)).pow 2)
      (continuous_const.mul ((k4.sub (k2.pow 2)).mul (k5.sub (k3.pow 2))))
  · rintro ⟨f, c, hc, hf⟩ ⟨g, d, hd, hg⟩
    exact linked_lip gap hc hd hf hg

lemma expect_ratio {S T : Fun (Fin 2)} {c : ℝ} (F : Fun (Fin 2)) :
    gibbsExpect T F = gibbsExpect S (fun w => F w * Real.exp (T w - S w - c)) /
      gibbsExpect S fun w => Real.exp (T w - S w - c) := by
  have e : T = S + (T - S) := by abel
  have h := expect_tilt S (T - S) F
  rw [← e] at h
  rw [h]
  have k : ∀ w : Fin 2 → SU2, Real.exp (T w - S w - c) = Real.exp (-c) * Real.exp ((T - S) w) := fun w => by
    rw [← Real.exp_add]; congr 1; change _ = -c + (T w - S w); ring
  have k1 : (fun w => F w * Real.exp (T w - S w - c)) = fun w => Real.exp (-c) * (F w * Real.exp ((T - S) w)) :=
    funext fun w => by rw [k]; ring
  have k2 : (fun w => Real.exp (T w - S w - c)) = fun w => Real.exp (-c) * Real.exp ((T - S) w) := funext k
  rw [k1, k2, gibbsExpect_const_mul, gibbsExpect_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']

lemma scalar_tilt {r n u v P A B W D X Y : ℝ} (hr : 0 ≤ r) (n0 : 0 ≤ n) (n1 : n < 1) (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (link : (P - A * B) ^ 2 ≤ r ^ 2 * ((u - A ^ 2) * (v - B ^ 2))) (hA : A ^ 2 ≤ n ^ 2 * u)
    (hB : B ^ 2 ≤ n ^ 2 * v) (hW : W ^ 2 ≤ n ^ 2 * (u * v)) (hD : D = P + W) (hX : (1 - n) * u ≤ X)
    (hY : (1 - n) * v ≤ Y) : D ^ 2 ≤ ((r + n + n ^ 2) / (1 - n)) ^ 2 * (X * Y) := by
  set q := √(u * v)
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have q2 : q ^ 2 = u * v := Real.sq_sqrt (mul_nonneg u0 v0)
  have n2 : n ^ 2 ≤ 1 := by nlinarith
  have hu : 0 ≤ u - A ^ 2 := by nlinarith
  have hv : 0 ≤ v - B ^ 2 := by nlinarith
  have b1 : |P - A * B| ≤ r * q := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hr q0)
    rw [mul_pow, q2]
    refine link.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg r))
    exact mul_le_mul (by linarith [sq_nonneg A]) (by linarith [sq_nonneg B]) hv u0
  have b2 : |A * B| ≤ n ^ 2 * q := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, q2]
    calc A ^ 2 * B ^ 2 ≤ (n ^ 2 * u) * (n ^ 2 * v) := mul_le_mul hA hB (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have b3 : |W| ≤ n * q := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg n0 q0)
    rwa [mul_pow, q2]
  have b4 : |D| ≤ (r + n + n ^ 2) * q := by
    have e : D = (P - A * B) + A * B + W := by rw [hD]; ring
    rw [e]
    calc _ ≤ |P - A * B| + |A * B| + |W| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ _ := by linarith
  have d0 : 0 < 1 - n := by linarith
  have b5 : D ^ 2 ≤ (r + n + n ^ 2) ^ 2 * (u * v) := by
    rw [← sq_abs D, ← q2, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) b4 2
  have b6 : (1 - n) ^ 2 * (u * v) ≤ X * Y := by
    calc (1 - n) ^ 2 * (u * v) = ((1 - n) * u) * ((1 - n) * v) := by ring
      _ ≤ X * Y := mul_le_mul hX hY (by positivity) ((mul_nonneg d0.le u0).trans hX)
  calc D ^ 2 ≤ (r + n + n ^ 2) ^ 2 * (u * v) := b5
    _ = ((r + n + n ^ 2) / (1 - n)) ^ 2 * ((1 - n) ^ 2 * (u * v)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left b6 (sq_nonneg _)

theorem Linked.tilt {S T : Fun (Fin 2)} {r n : ℝ} (h : Linked S r) (hr : 0 ≤ r) (n0 : 0 ≤ n) (n1 : n < 1) (c : ℝ)
    (near : ∀ w, |Real.exp (T w - S w - c) - 1| ≤ n) : Linked T ((r + n + n ^ 2) / (1 - n)) := by
  intro f g
  set R : Fun (Fin 2) := ⟨fun w => Real.exp (T w - S w - c), ((T.continuous.sub S.continuous).sub continuous_const).rexp⟩
  set Z := gibbsExpect S R
  have ratio : ∀ F : Fun (Fin 2), gibbsExpect T F = gibbsExpect S (F * R : Fun (Fin 2)) / Z := fun F => expect_ratio F
  have low : ∀ w, 1 - n ≤ R w := fun w => by have := (abs_le.mp (near w)).1; change _ ≤ Real.exp _; linarith
  have dev : ∀ w, (R w - 1) ^ 2 ≤ n ^ 2 := fun w => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (near w) 2
  set B := heatBath S
  have one : ∀ F : Fun (Fin 2), gibbsExpect S F = B.form F B.one := fun F => (form_one S F).symm
  have mono : ∀ {F G : Fun (Fin 2)}, (∀ w, F w ≤ G w) → gibbsExpect S F ≤ gibbsExpect S G := fun {F G} hFG => by
    have h1 := expect_nonneg S (H := (G - F : Fun (Fin 2))) fun w => sub_nonneg.mpr (hFG w)
    rw [one, map_sub, LinearMap.sub_apply, ← one, ← one] at h1
    linarith
  have Zpos : 0 < Z := by
    have h1 : gibbsExpect S ((1 - n) • B.one : Fun (Fin 2)) ≤ Z := mono fun w => by
      change (1 - n) * 1 ≤ _; rw [mul_one]; exact low w
    rw [one, map_smul, LinearMap.smul_apply, B.form_one, smul_eq_mul, mul_one] at h1
    linarith
  obtain ⟨X1, Y1, xx, yy, xy⟩ := centered T f g
  set mf := gibbsExpect T fun w => f (w 0)
  set mg := gibbsExpect T fun w => g (w 1)
  set X : Fun (Fin 2) := coord 0 f - mf • (1 : Fun (Fin 2))
  set Y : Fun (Fin 2) := coord 1 g - mg • (1 : Fun (Fin 2))
  let f' : Obs := f - mf • (1 : Obs)
  let g' : Obs := g - mg • (1 : Obs)
  have toS : ∀ F G : Fun (Fin 2), (heatBath T).form F G = gibbsExpect S (F * G * R : Fun (Fin 2)) / Z := fun F G =>
    ratio (F * G)
  have pull : ∀ F G : Fun (Fin 2), gibbsExpect S (F * G : Fun (Fin 2)) = B.form F G := fun _ _ => rfl
  have bound : ∀ F : Fun (Fin 2), B.form (F * (R - 1)) (F * (R - 1)) ≤ n ^ 2 * B.form F F := fun F => by
    have h1 : gibbsExpect S ((F * (R - 1)) * (F * (R - 1)) : Fun (Fin 2)) ≤ gibbsExpect S (n ^ 2 • (F * F) : Fun (Fin 2)) :=
      mono fun w => by
        change F w * (R w - 1) * (F w * (R w - 1)) ≤ n ^ 2 * (F w * F w)
        nlinarith [mul_le_mul_of_nonneg_right (dev w) (mul_self_nonneg (F w))]
    rw [pull, one, map_smul, LinearMap.smul_apply, ← one, pull, smul_eq_mul] at h1
    exact h1
  have lower : ∀ F : Fun (Fin 2), (1 - n) * B.form F F ≤ gibbsExpect S (F * F * R : Fun (Fin 2)) := fun F => by
    have h1 : gibbsExpect S ((1 - n) • (F * F) : Fun (Fin 2)) ≤ gibbsExpect S (F * F * R : Fun (Fin 2)) := mono fun w => by
      change (1 - n) * (F w * F w) ≤ F w * F w * R w
      nlinarith [mul_le_mul_of_nonneg_right (low w) (mul_self_nonneg (F w))]
    rwa [one ((1 - n) • (F * F)), map_smul, LinearMap.smul_apply, ← one, pull, smul_eq_mul] at h1
  have shift : ∀ F G : Fun (Fin 2), gibbsExpect S (F * G * R : Fun (Fin 2)) = B.form F G + B.form F (G * (R - 1)) :=
    fun F G => by
      rw [← map_add, ← pull]; congr 1; ext w
      change F w * G w * R w = F w * (G w + G w * (R w - 1)); ring
  have small : ∀ F : Fun (Fin 2), (heatBath T).form F 1 = 0 → (gibbsExpect S F) ^ 2 ≤ n ^ 2 * B.form F F := fun F hF => by
    rw [toS, div_eq_zero_iff] at hF
    have h1 := hF.resolve_right Zpos.ne'
    rw [shift] at h1
    have h2 : gibbsExpect S F = -B.form 1 (F * (R - 1)) := by
      have h3 : B.form F (1 * (R - 1)) = B.form 1 (F * (R - 1)) := by
        rw [← pull, ← pull]; congr 1; ext w
        change F w * (1 * (R w - 1)) = 1 * (F w * (R w - 1)); ring
      rw [← h3, one]; change B.form F 1 = _; linarith
    rw [h2, neg_sq]
    have h4 := B.sq_le 1 (F * (R - 1))
    have h5 : B.form 1 1 = 1 := B.form_one
    rw [h5, one_mul] at h4
    exact h4.trans (bound F)
  have link := h f' g'
  have l1 : (gibbsExpect S fun w => f' (w 0) * g' (w 1)) = B.form X Y := rfl
  have l2 : (gibbsExpect S fun w => f' (w 0) ^ 2) = B.form X X := congrArg (gibbsExpect S) (funext fun w => pow_two _)
  have l3 : (gibbsExpect S fun w => g' (w 1) ^ 2) = B.form Y Y := congrArg (gibbsExpect S) (funext fun w => pow_two _)
  have l4 : (gibbsExpect S fun w => f' (w 0)) = gibbsExpect S X := rfl
  have l5 : (gibbsExpect S fun w => g' (w 1)) = gibbsExpect S Y := rfl
  rw [l1, l2, l3, l4, l5] at link
  have cross : (B.form X (Y * (R - 1))) ^ 2 ≤ n ^ 2 * (B.form X X * B.form Y Y) := by
    refine (B.sq_le _ _).trans ((mul_le_mul_of_nonneg_left (bound Y) (B.nonneg X)).trans (le_of_eq (by ring)))
  have main := scalar_tilt hr n0 n1 (B.nonneg X) (B.nonneg Y) link (small X X1) (small Y Y1) cross (shift X Y)
    (lower X) (lower Y)
  change (gibbsExpect T (fun w => f (w 0) * g (w 1)) - mf * mg) ^ 2 ≤ _ * ((gibbsExpect T (fun w => f (w 0) ^ 2) - mf ^ 2) *
    (gibbsExpect T (fun w => g (w 1) ^ 2) - mg ^ 2))
  rw [← xy, ← xx, ← yy, toS, toS, toS, div_pow, div_mul_div_comm, ← pow_two Z, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right main (sq_nonneg Z)

end Correlation

section Fibres

variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]

lemma links_fibre {S : Fun E} {A : E → (E → SU2) → Fin 4 → ℝ} {a : E → E → ℝ}
    (h : LinearInLinks (S : (E → SU2) → ℝ) A a) (ι : I ↪ E) (V : E → SU2) :
    LinearInLinks (fibre S ι V : (I → SU2) → ℝ) (fun m w => A (ι m) (Function.extend ι w V))
      (fun m d => a (ι m) (ι d)) where
  split m w := by
    obtain ⟨r, hr⟩ := h.split (ι m) (Function.extend ι w V)
    refine ⟨r, fun u => ?_⟩
    rw [← hr u, extend_update]; rfl
  move m d w x hwx := by
    have h1 := h.move (ι m) (ι d) (Function.extend ι w V) (Function.extend ι x V) fun e he => by
      by_cases hr : ∃ n, ι n = e
      · obtain ⟨n, rfl⟩ := hr
        rw [ι.injective.extend_apply, ι.injective.extend_apply]
        exact hwx n fun hh => he (by rw [hh])
      · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr]
    rwa [ι.injective.extend_apply, ι.injective.extend_apply] at h1
  nonneg m d := h.nonneg _ _
  symm m d := h.symm _ _
  diag m := h.diag _

lemma square_links {b : ℝ} (hb : 0 ≤ b) (h : Fin 4 → Fin 4 → ℝ) :
    LinearInLinks (squareAction b h : (Fin 4 → SU2) → ℝ) (fun i U k => h i k + b * (staple i U).1 k)
      (fun i d => if i = d then 0 else b) := by
  refine ⟨fun i U => ⟨∑ j ∈ univ.erase i, qdot (U j).1 (h j), fun u => ?_⟩, fun i d U V huv => ?_,
    fun i d => by split_ifs <;> simp [hb], fun i d => by simp only [eq_comm], fun i => by simp⟩
  · change b * SU2.normTrace (square (Function.update U i u)) + ∑ j, qdot (Function.update U i u j).1 (h j) = _
    rw [square_staple, ← add_sum_erase _ _ (mem_univ i), Function.update_self,
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
    have : qdot u.1 (fun k => h i k + b * (staple i U).1 k) = qdot u.1 (h i) + b * qdot u.1 (staple i U).1 := by
      simp only [qdot]; ring
    rw [this]; ring
  · have e1 : ((fun k => h i k + b * (staple i U).1 k) - fun k => h i k + b * (staple i V).1 k) =
        b • ((staple i U).1 - (staple i V).1) := by
      funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e1, length_smul, abs_of_nonneg hb]
    refine (mul_le_mul_of_nonneg_left (staple_move (i := i) huv) hb).trans (le_of_eq ?_)
    split_ifs <;> ring

lemma qnorm_su2 (u : SU2) : qnorm u.1 = 1 := by
  unfold qnorm; rw [qnormSq_su2, Real.sqrt_one]

lemma far_square {b k : ℝ} (hb : 0 ≤ b) {v : Fin 4 → ℝ} (strong : k = 0 ∨ k + b ≤ √(qnormSq v)) (x y : SU2)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    k ≤ √(qnormSq fun j => (v j + b * y.1 j) + t * ((fun l => v l + b * x.1 l) - fun l => v l + b * y.1 l) j) := by
  rcases strong with rfl | h
  · exact Real.sqrt_nonneg _
  set z : Fin 4 → ℝ := fun j => (v j + b * y.1 j) + t * ((fun l => v l + b * x.1 l) - fun l => v l + b * y.1 l) j
  have e : v = z + (-(b * (1 - t)) • y.1 + -(b * t) • x.1) := by
    funext j; simp only [z, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h1 : qnorm v ≤ qnorm z + b := by
    calc qnorm v = qnorm (z + (-(b * (1 - t)) • y.1 + -(b * t) • x.1)) := by rw [← e]
      _ ≤ qnorm z + qnorm (-(b * (1 - t)) • y.1 + -(b * t) • x.1) := qnorm_add_le _ _
      _ ≤ qnorm z + (qnorm (-(b * (1 - t)) • y.1) + qnorm (-(b * t) • x.1)) := by gcongr; exact qnorm_add_le _ _
      _ = qnorm z + b := by
        rw [qnorm_smul, qnorm_smul, qnorm_su2, qnorm_su2, abs_neg, abs_neg,
          abs_of_nonneg (mul_nonneg hb (by linarith [ht.2])), abs_of_nonneg (mul_nonneg hb ht.1)]; ring
  change k ≤ qnorm z
  change k + b ≤ qnorm v at h
  linarith

def reach (b : ℝ) (k : Fin 2 → ℝ) : ℝ := b * (root (k 0) * root (k 1))

lemma reach_nonneg {b : ℝ} (hb : 0 ≤ b) (k : Fin 2 → ℝ) : 0 ≤ reach b k :=
  mul_nonneg hb (mul_pos (root_pos _) (root_pos _)).le

theorem pair_lip {b : ℝ} {k : Fin 2 → ℝ} (hb : 0 ≤ b) (hk : ∀ m, 0 ≤ k m) (hlt : reach b k < 1)
    {h : Fin 4 → Fin 4 → ℝ} (ι : Fin 2 ↪ Fin 4) (strong : ∀ m, k m = 0 ∨ k m + b ≤ √(qnormSq (h (ι m))))
    (V : Fin 4 → SU2) (F : Fun (Fin 2)) (lip : ∃ v, IsLip (F : (Fin 2 → SU2) → ℝ) v) :
    let B := heatBath (fibre (squareAction b h) ι V)
    (1 - reach b k) * (B.form F F - B.form F B.one ^ 2) ≤ ∑ e, B.energy e F := by
  intro B
  obtain ⟨v, hF⟩ := lip
  set S := fibre (squareAction b h) ι V
  have lin := links_fibre (square_links hb h) ι V
  have main := variance_le_cap (S := ⟨S, S.continuous⟩) lin hk (fun m U W t ht => far_square hb (strong m) _ _ ht)
    (reach_nonneg hb k) hlt (fun m => by
      have ne : ∀ d : Fin 2, (ι m = ι d) = (m = d) := fun d => propext ι.injective.eq_iff
      simp only [ne]
      fin_cases m
      · simp [Fin.sum_univ_two, reach]
      · simp [Fin.sum_univ_two, reach, mul_comm]) hF
  have left : gibbsExpect S (fun U => (F U - gibbsExpect S F) ^ 2) =
      (heatBath S).form F F - (heatBath S).form F (heatBath S).one ^ 2 := by
    rw [form_one]
    set m := gibbsExpect S F
    have e : (fun U => (F U - m) ^ 2) = fun U => ((F - m • (1 : Fun (Fin 2))) * (F - m • (1 : Fun (Fin 2))) : Fun (Fin 2)) U :=
      funext fun U => by change _ = (F U - m * 1) * (F U - m * 1); ring
    have unit : (heatBath S).form 1 1 = 1 := (heatBath S).form_one
    have mean : (heatBath S).form F 1 = m := form_one S F
    have mean' : (heatBath S).form 1 F = m := by rw [(heatBath S).symm, mean]
    rw [e]
    change (heatBath S).form (F - m • 1) (F - m • 1) = _
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, unit, mean, mean']; ring
  have right : ∀ e, gibbsExpect S (fun U => (F U - singleLinkCond S e F U) ^ 2) = (heatBath S).energy e F := fun e =>
    congrArg (gibbsExpect S) (funext fun U => pow_two _)
  change (1 - reach b k) * gibbsExpect S (fun U => (F U - gibbsExpect S F) ^ 2) ≤
    ∑ e, gibbsExpect S (fun U => (F U - singleLinkCond S e F U) ^ 2) at main
  rw [left] at main
  simp_rw [right] at main
  exact main

theorem linked_square {b : ℝ} {k : Fin 2 → ℝ} (hb : 0 ≤ b) (hk : ∀ m, 0 ≤ k m) (hlt : reach b k < 1)
    {h : Fin 4 → Fin 4 → ℝ} (ι : Fin 2 ↪ Fin 4) (strong : ∀ m, k m = 0 ∨ k m + b ≤ √(qnormSq (h (ι m))))
    (V : Fin 4 → SU2) : Linked (fibre (squareAction b h) ι V) (reach b k) := linked_of_gap (pair_lip hb hk hlt ι strong V)

end Fibres

end Results.YMSquareBound
