module

public import MassGap.VolumeGap.TransferOperator
public import Gromov.Quantum.ThermalSharp

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal
open scoped RealInnerProductSpace

namespace YMMassGap.VolumeGap

variable {p s t k n : ℕ} {β R : ℝ}

theorem wilson_rayleigh_bound [NeZero p] (hβ : 0 ≤ β) (v : LatticeL2 p p p) :
    ⟪v, wilsonTransferCLM p p p β v⟫ ≤ wilsonTopEig p p p β * ‖v‖ ^ 2 := by
  let T := wilsonTransferCLM p p p β
  let w := wilsonVac p p p β
  let c := ⟪v,w⟫
  let u := v - c • w
  have hw : ⟪w,w⟫ = 1 := by rw [real_inner_self_eq_norm_sq,wilsonVac_norm]; norm_num
  have hu : ⟪u,w⟫ = 0 := by
    rw [show u = _ from rfl,inner_sub_left,real_inner_smul_left,hw,mul_one,sub_self]
  have q := wilsonTransferCLM_quad_le_of_exc_le p p p hβ (r := 1)
    (fun i => (wilsonExcRatio_mem_Icc p p p hβ i).2) hu
  have e : T w = wilsonTopEig p p p β • w := wilsonTransferCLM_vac _ _ _ _
  have f : ⟪w,T u⟫ = 0 := by
    rw [← wilsonTransferCLM_symm,e,real_inner_smul_left,real_inner_comm,hu,mul_zero]
  have g : ⟪w,u⟫ = 0 := by rw [real_inner_comm,hu]
  rw [mul_one,← real_inner_self_eq_norm_sq] at q
  change ⟪u,T u⟫ ≤ _ at q
  change ⟪v,T v⟫ ≤ _
  rw [← real_inner_self_eq_norm_sq,show v = u + c • w from (sub_add_cancel _ _).symm,
    map_add,map_smul,e]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hu,g,hw,f]
  linarith only [q]

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Tori Z)

lemma trace_power (hp : 3 ≤ p) (hs : 3 ≤ s) (hk : 0 < k) :
    H.thermal p p p (k*s) ≤ (exp (H.thermal p p p s) - 1) ^ k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have e := H.trace p p p s hp hp hp hs
  have hm := hs.trans (Nat.le_mul_of_pos_left s (Nat.succ_pos j))
  have b := H.trace p p p ((j+1)*s) hp hp hp hm
  let y := exp (H.thermal p p p s) - 1
  have q : ∀ i, 0 ≤ H.r p p p i ^ s := fun i =>
    pow_nonneg (H.ratios p p p hp hp hp i).1 _
  refine (le_sub_iff_add_le.mpr (add_one_le_exp _)).trans ?_
  rw [pow_succ]
  refine hasSum_le ?_ b (e.mul_left (y ^ j))
  intro i
  rw [Nat.succ_mul,pow_add,mul_comm j s,pow_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (q i) (H.term hp hs i) j) (q i)

lemma grow_seed (ht : 3 ≤ t) (hp : t < p) (hu : p ≤ 3 * t) :
    ((p : ℝ) - t) ^ 3 * seed H.thermal t ≤ (2 * (t : ℝ)) ^ 3 * H.thermal p p p t := by
  have u : 3 ≤ 3*t := by omega
  have v : 3 ≤ p := by omega
  have e := (H.convexBox.first _ _ u u).grow ht hp hu
  have f := (H.convexBox.second _ _ v u).grow ht hp hu
  have g := (H.convexBox.third _ _ v v).grow ht hp hu
  have w : ((3*t : ℕ) : ℝ) - t = 2 * t := by push_cast; ring
  rw [w] at e f g
  have h : 0 ≤ (p : ℝ) - t := sub_nonneg.mpr (by exact_mod_cast hp.le)
  unfold seed
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg ((p : ℝ) - t)),
    mul_le_mul_of_nonneg_left f (show 0 ≤ ((p : ℝ)-t)*(2*t) by positivity),
    mul_le_mul_of_nonneg_left g (sq_nonneg (2*(t : ℝ)))]


include H in
lemma defect_of_power (hs : 3 ≤ s) (hk : 0 < k) (hp : k*s < p) (hu : p ≤ 3*(k*s))
    {y : ℝ} (hy : exp (H.thermal p p p s) - 1 ≤ y)
    (small : 2000 * (2 * ((k*s : ℕ) : ℝ)) ^ 3 * y ^ k ≤
      ((p : ℝ) - ((k*s : ℕ) : ℝ)) ^ 3) :
    ThermalBridge.defect Z (k*s) ≤ 1/1000 := by
  have ht := hs.trans (Nat.le_mul_of_pos_left s hk)
  have hv : 3 ≤ p := by omega
  have n : 0 ≤ exp (H.thermal p p p s) - 1 :=
    sub_nonneg.mpr (one_le_exp_iff.mpr ((H.box.first p p hv hv).pos p s hv hs))
  have a := (trace_power H hv hs hk).trans (pow_le_pow_left₀ n hy k)
  have b := (grow_seed H ht hp hu).trans (mul_le_mul_of_nonneg_left a (by positivity))
  have q : 0 < (p : ℝ) - ((k*s : ℕ) : ℝ) := sub_pos.mpr (by exact_mod_cast hp)
  have h : seed H.thermal (k*s) ≤ 1/2000 := by
    apply le_of_mul_le_mul_left _ (pow_pos q 3)
    linarith only [b,small]
  have z := (H.box.partition ht (Z (3*(k*s)) (3*(k*s)) (3*(k*s)))
    (H.c (3*(k*s)) (3*(k*s)) (3*(k*s))) (fun _ _ => by simp [Tori.thermal])).2
  unfold ThermalBridge.defect
  linarith only [z,h]

lemma trial_excess [NeZero p] [NeZero s] (hβ : 0 ≤ β) (hR : 0 < R)
    (v : LatticeL2 p p p) (hv : v ≠ 0)
    (trial : R * ‖v‖ ^ 2 ≤ ⟪v, wilsonTransferCLM p p p β v⟫) :
    exp ((wilsonTori 1 (by decide) β hβ).thermal p p p s) - 1 ≤
      wilsonPartitionRect p p p s β / R ^ s - 1 := by
  have low := le_of_mul_le_mul_right (trial.trans (wilson_rayleigh_bound hβ v))
    (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have c : (wilsonTori 1 (by decide) β hβ).c p p p = log (wilsonTopEig p p p β) := by
    dsimp only [wilsonTori]
    have hp : NeZero (1*p) := by simpa using (inferInstance : NeZero p)
    rw [dite_eq_left ⟨hp,hp,hp⟩]
    simp
  rw [Tori.thermal,c,wilsonLogRect_apply (by decide) β]
  simp only [one_mul]
  rw [exp_sub,exp_log (wilsonPartitionRect_pos _ _ _ _ _),exp_natCast_mul,
    exp_log (wilsonTopEig_pos _ _ _ _)]
  exact sub_le_sub (div_le_div_of_nonneg_left (wilsonPartitionRect_pos _ _ _ _ _).le
    (pow_pos hR _) (pow_le_pow_left₀ hR.le low s)) le_rfl

theorem wilson_transferGap_of_trial [NeZero p] [NeZero s] {a_time : ℝ}
    (hs : 3 ≤ s) (hk : 0 < k) (hp : k*s < p) (hu : p ≤ 3*(k*s)) (hn : 3*(k*s) ≤ n)
    (hβ : 0 ≤ β) (ha : 0 < a_time) (hR : 0 < R) (v : LatticeL2 p p p) (hv : v ≠ 0)
    (trial : R * ‖v‖ ^ 2 ≤ ⟪v, wilsonTransferCLM p p p β v⟫)
    (small : 2000 * (2 * ((k*s : ℕ) : ℝ)) ^ 3 *
      (wilsonPartitionRect p p p s β / R ^ s - 1) ^ k ≤ ((p : ℝ) - ((k*s : ℕ) : ℝ)) ^ 3) :
    have : NeZero n := ⟨by have := hs.trans (Nat.le_mul_of_pos_left s hk); omega⟩
    TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
      (wilsonTopEig n n n β) a_time (log (125 / 98) / (((k*s : ℕ) : ℝ) * a_time)) :=
  wilson_transferGap_of_defect (hs.trans (Nat.le_mul_of_pos_left s hk)) hn hβ ha
    (defect_of_power (wilsonTori 1 (by decide) β hβ) hs hk hp hu
      (trial_excess hβ hR v hv trial) small)


theorem projected_trial [NeZero p] (v u : LatticeL2 p p p)
    (hu : ⟪v-u,u⟫ = 0) (hn : ‖u‖ ^ 2 < ‖v‖ ^ 2)
    (hz : wilsonTransferCLM p p p β u = 0)
    (h : R * (‖v‖ ^ 2 - ‖u‖ ^ 2) ≤ ⟪v, wilsonTransferCLM p p p β v⟫) :
    v - u ≠ 0 ∧ R * ‖v-u‖ ^ 2 ≤ ⟪v-u, wilsonTransferCLM p p p β (v-u)⟫ := by
  have e := norm_add_sq_real (v-u) u
  rw [sub_add_cancel,hu] at e
  have norm : ‖v-u‖ ^ 2 = ‖v‖ ^ 2 - ‖u‖ ^ 2 := by linarith
  constructor
  · intro l
    rw [l,norm_zero] at norm
    linarith
  · rw [norm,map_sub,hz,sub_zero,inner_sub_left,← wilsonTransferCLM_symm _ _ _ β u v,
      hz,inner_zero_left,sub_zero]
    exact h


end YMMassGap.VolumeGap
