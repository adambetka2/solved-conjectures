module

public import SquareGap.Range.ActivityTest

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

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Activity
variable {E P : Type*} [Fintype E] [DecidableEq E] [DecidableEq P]

variable {g : Gas E P} {W A X Q : Finset P} {p : P} {s : ℝ} {v : P → ℝ}

lemma connected_eq (g : Gas E P) (p : P) (X : Finset P) :
    connected g p X = haar (g.f p * g.all X) -
      ∑ Y ∈ X.powerset.erase X, connected g p Y * g.Z (X \ Y) := by
  rw [connected]
  rw [← sum_attach (X.powerset.erase X) (fun Y => connected g p Y * g.Z (X \ Y))]

lemma expansion (g : Gas E P) (p : P) (A : Finset P) :
    haar (g.f p * g.all A) = ∑ Y ∈ A.powerset, connected g p Y * g.Z (A \ Y) := by
  rw [← add_sum_erase _ _ (mem_powerset.mpr (subset_refl A)), sdiff_self]
  have z : g.Z ∅ = 1 := by simp [Gas.Z, Gas.all, haar_one]
  rw [show (⊥ : Finset P) = ∅ from rfl, z, mul_one, connected_eq g p A]
  ring

def ratio (g : Gas E P) (A X : Finset P) := if X ⊆ A then g.Z (A \ X) / g.Z A else 0

lemma ratio_pos (g : Gas E P) (A X : Finset P) : 0 ≤ ratio g A X := by
  unfold ratio
  split
  · exact g.ratio_nonneg _ _
  · exact le_rfl

lemma ratio_empty (g : Gas E P) (A : Finset P) : ratio g A ∅ = 1 := by
  simp [ratio, (g.Z_pos A).ne']

lemma restrict (h : A ⊆ W) (hp : p ∉ A) : A ⊆ W.erase p :=
  fun _ ha => mem_erase.mpr ⟨fun e => hp (e ▸ ha), h ha⟩

lemma mean_expansion (g : Gas E P) (h : A ⊆ W) (hp : p ∉ A) :
    g.mean (g.f p) A = ∑ X ∈ (W.erase p).powerset, connected g p X * ratio g A X := by
  rw [Gas.mean, expansion, sum_div]
  rw [← sum_subset (powerset_mono.mpr (restrict h hp)) (f := fun X => connected g p X * ratio g A X)]
  · refine sum_congr rfl fun X hx => ?_
    rw [ratio, ite_eq_left (mem_powerset.mp hx), mul_div_assoc]
  · intro X _ hn
    simp [ratio, mt mem_powerset.mpr hn]

lemma ratio_insert {q : P} (hn : q ∉ X) (ha : q ∈ A) :
    ratio g A (insert q X) = ratio g (A.erase q) X * (1 + g.mean (g.f q) (A.erase q))⁻¹ := by
  have eq : A \ insert q X = A.erase q \ X := by
    ext x; rw [Finset.mem_sdiff, mem_insert, Finset.mem_sdiff, mem_erase]; tauto
  have e : insert q X ⊆ A ↔ X ⊆ A.erase q := by
    constructor
    · exact fun h x hx => mem_erase.mpr ⟨fun a => hn (a ▸ hx), h (mem_insert_of_mem hx)⟩
    · exact fun h => insert_subset ha (h.trans (erase_subset _ _))
  have a : g.Z A = g.Z (A.erase q) * (1 + g.mean (g.f q) (A.erase q)) := by
    rw [← g.Z_insert (notMem_erase q A), insert_erase ha]
  unfold ratio
  simp only [eq, e, a]
  split <;> simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

lemma ratio_le (hs : 1 ≤ s) (h : A ⊆ W)
    (ih : ∀ B ⊆ W, B.card < A.card → ∀ p ∈ W, p ∉ B →
      s⁻¹ ≤ 1 + g.mean (g.f p) B) (X : Finset P) : ratio g A X ≤ s ^ X.card := by
  have sp : 0 < s := by linarith
  induction X using Finset.induction_on generalizing A with
  | empty => rw [ratio_empty, card_empty, pow_zero]
  | insert p X hn hx =>
    by_cases ha : p ∈ A
    · have sub := (erase_subset p A).trans h
      have lt := card_erase_lt_of_mem ha
      have b := ih _ sub lt p (h ha) (notMem_erase _ _)
      rw [ratio_insert hn ha, card_insert_of_notMem hn, pow_succ]
      exact mul_le_mul (hx sub fun B hb l => ih B hb (l.trans lt))
        (inv_le_of_inv_le₀ sp b) (inv_nonneg.mpr ((inv_nonneg.mpr sp.le).trans b)) (by positivity)
    · rw [ratio, ite_eq_right (fun k => ha (k (mem_insert_self _ _)))]
      positivity

lemma Control.pos (c : Control g W Q s v) : 0 < s := by linarith [c.scale]

theorem Control.lower (c : Control g W Q s v) (A : Finset P) (h : A ⊆ W) (p : P)
    (hp : p ∈ W) (pn : p ∉ A) : s⁻¹ ≤ 1 + g.mean (g.f p) A := by
  generalize he : A.card = n
  induction n using Nat.strong_induction_on generalizing A p with
  | _ n ih =>
    have sp := c.pos
    have bd (X : Finset P) := ratio_le (g := g) c.scale h (fun B hb l q hq hn =>
      ih _ (by omega) B hb q hq hn rfl) X
    have active := c.negative p hp
    rw [mean_expansion g h pn]
    apply (inv_le_iff_one_le_mul₀' sp).mpr
    have main : -(∑ X ∈ (W.erase p).powerset, connected g p X * ratio g A X) * s ≤ s - 1 := by
      rw [← sum_neg_distrib, sum_mul]
      refine (sum_le_sum fun X _ => ?_).trans active
      rw [← neg_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left _ _) (bd X) (ratio_pos g A X) (le_max_right _ _)) sp.le
    linarith

lemma Control.bound (c : Control g W Q s v) (h : A ⊆ W) (X : Finset P) :
    ratio g A X ≤ s ^ X.card := ratio_le c.scale h (fun B hB _ => c.lower B hB) X

lemma Control.inv_le (c : Control g W Q s v) (h : A ⊆ W) (hp : p ∈ W) (pn : p ∉ A) :
    (1 + g.mean (g.f p) A)⁻¹ ≤ s := inv_le_of_inv_le₀ c.pos (c.lower _ h p hp pn)

lemma inverse_diff {x y u : ℝ} (sp : 0 < s) (hx : s⁻¹ ≤ 1 + x) (hy : s⁻¹ ≤ 1 + y)
    (hu : |x - y| * s ≤ u) : |(1 + x)⁻¹ - (1 + y)⁻¹| ≤ s * u := by
  have x0 := (inv_pos.mpr sp).trans_le hx
  have y0 := (inv_pos.mpr sp).trans_le hy
  have e : (1 + x)⁻¹ - (1 + y)⁻¹ = (y - x) * ((1 + x)⁻¹ * (1 + y)⁻¹) := by
    field_simp
    ring
  rw [e, abs_mul, abs_sub_comm, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr x0.le) (inv_nonneg.mpr y0.le))]
  have p := mul_le_mul (inv_le_of_inv_le₀ sp hx) (inv_le_of_inv_le₀ sp hy)
    (inv_nonneg.mpr y0.le) sp.le
  exact (mul_le_mul_of_nonneg_left p (abs_nonneg (x - y))).trans (by linarith [mul_le_mul_of_nonneg_left hu sp.le])

lemma product_diff {x y a b r u w : ℝ} (hx : 0 ≤ x) (h : x ≤ r) (hb : 0 ≤ b) (h' : b ≤ s)
    (hw : |x - y| ≤ r * w) (hu : |a - b| ≤ s * u) :
    |x * a - y * b| ≤ r * s * (u + w) := by
  rw [show x * a - y * b = x * (a - b) + (x - y) * b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hb]
  refine (add_le_add (mul_le_mul h hu (abs_nonneg _) (hx.trans h))
    (mul_le_mul hw h' hb ((abs_nonneg _).trans hw))).trans (le_of_eq ?_)
  ring

lemma peel (g : Gas E P) (A : Finset P) {q : P} (hn : q ∉ X) :
    ratio g A (insert q X) = ratio g (A.erase q) X * ratio g A {q} := by
  by_cases ha : q ∈ A
  · rw [ratio_insert hn ha, ← insert_empty_eq, ratio_insert (notMem_empty _) ha, ratio_empty, one_mul]
  · have a : ¬insert q X ⊆ A := fun h => ha (h (mem_insert_self _ _))
    simp [ratio, ha, a]

lemma erase_diff (A Q : Finset P) (q : P) : (A \ Q).erase q = (A.erase q) \ Q := by
  ext x
  rw [mem_erase, Finset.mem_sdiff, Finset.mem_sdiff, mem_erase]
  tauto

lemma Control.ratio_diff (c : Control g W Q s v) (h : A ⊆ W)
    (ih : ∀ B ⊆ W, B.card < A.card → ∀ p ∈ W, p ∉ B → p ∉ Q →
      |g.mean (g.f p) B - g.mean (g.f p) (B \ Q)| * s ≤ v p)
    (hx : X ⊆ W) :
    |ratio g A X - ratio g (A \ Q) X| ≤ s ^ X.card * (∑ q ∈ X, v q) := by
  have sp := c.pos
  induction X using Finset.induction_on generalizing A with
  | empty => simp [ratio_empty]
  | insert p X hn hy =>
    have hp := hx (mem_insert_self _ _)
    have sub : X ⊆ W := fun q hq => hx (mem_insert_of_mem hq)
    by_cases pa : p ∈ A
    · have h' := (erase_subset p A).trans h
      have lt := card_erase_lt_of_mem pa
      have prev := hy h' (fun B hb l => ih B hb (l.trans lt)) sub
      have one (B : Finset P) (hs : B ⊆ W) : ratio g B {p} ≤ s := by
        simpa using c.bound hs {p}
      have e : |ratio g A {p} - ratio g (A \ Q) {p}| ≤ s * v p := by
        by_cases pq : p ∈ Q
        · have e : ratio g (A \ Q) {p} = 0 := by simp [ratio, pq]
          rw [e, sub_zero, abs_of_nonneg (ratio_pos _ _ _)]
          exact (one A h).trans (le_mul_of_one_le_right sp.le (c.boundary p pq))
        · rw [← insert_empty_eq, ratio_insert (notMem_empty _) pa,
            ratio_insert (notMem_empty _) (mem_sdiff.mpr ⟨pa, pq⟩),
            ratio_empty, ratio_empty, one_mul, one_mul, erase_diff]
          exact inverse_diff sp (c.lower _ h' p hp (notMem_erase _ _))
            (c.lower _ (sdiff_subset.trans h') p hp (fun k => notMem_erase p A (mem_sdiff.mp k).1))
            (ih _ h' lt p hp (notMem_erase _ _) pq)
      rw [peel _ _ hn, peel _ (A \ Q) hn, erase_diff, card_insert_of_notMem hn, pow_succ, sum_insert hn]
      exact product_diff (ratio_pos _ _ _) (c.bound h' X) (ratio_pos _ _ _)
        (one _ (sdiff_subset.trans h)) prev e
    · have a : ¬insert p X ⊆ A := fun hh => pa (hh (mem_insert_self _ _))
      have a' : ¬insert p X ⊆ A \ Q := fun hh => a (hh.trans sdiff_subset)
      rw [ratio, ratio, ite_eq_right a, ite_eq_right a', sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (sum_nonneg fun q hq => c.nonnegative q (hx hq))

theorem Control.mean_diff (c : Control g W Q s v) (A : Finset P)
    (h : A ⊆ W) (p : P) (hp : p ∈ W) (pn : p ∉ A) (pq : p ∉ Q) :
    |g.mean (g.f p) A - g.mean (g.f p) (A \ Q)| * s ≤ v p := by
  generalize he : A.card = n
  induction n using Nat.strong_induction_on generalizing A p with
  | _ n ih =>
    rw [mean_expansion g h pn,
      mean_expansion g (sdiff_subset.trans h) (fun k => pn (mem_sdiff.mp k).1), ← sum_sub_distrib]
    refine le_trans ?_ (c.response p hp pq)
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) c.pos.le).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun X hX => ?_
    have a := c.ratio_diff h (fun B hb l q hq hn hq' => ih _ (by omega) B hb q hq hn hq' rfl)
      ((mem_powerset.mp hX).trans (erase_subset _ _))
    rw [← mul_sub, abs_mul, pow_succ]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (abs_nonneg _)) c.pos.le).trans
      (le_of_eq (by ring))

lemma log_diff {x y : ℝ} (sp : 0 < s) (hx : s⁻¹ ≤ 1 + x) (hy : s⁻¹ ≤ 1 + y) :
    |Real.log (1 + x) - Real.log (1 + y)| ≤ |x - y| * s := by
  have one {u w : ℝ} (hu : s⁻¹ ≤ 1 + u) (hw : s⁻¹ ≤ 1 + w) :
      Real.log (1 + u) - Real.log (1 + w) ≤ |u - w| * s := by
    have a := (inv_pos.mpr sp).trans_le hu
    have b := (inv_pos.mpr sp).trans_le hw
    rw [← Real.log_div a.ne' b.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos a b)).trans ?_
    rw [div_sub_one b.ne', add_sub_add_left_eq_sub, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.mpr b.le)).trans
      (mul_le_mul_of_nonneg_left (inv_le_of_inv_le₀ sp hw) (abs_nonneg _))
  have k := one hy hx
  rw [abs_sub_comm] at k
  exact abs_le.mpr ⟨by linarith, one hx hy⟩

lemma admissible_stable {L T : ℕ} [NeZero L] [NeZero T]
    {b d : ℝ} {M N : Finset (Plaq L T)} (hm : M ⊆ plaqs L T) (hd : Disjoint M N)
    (ha : Admissible b d M N) : Cut.Stable b M N d := by
  obtain ⟨s,v,c,hv⟩ := ha
  intro A h _ p hp hn
  have pn : p ∉ A \ N := fun k => hn (mem_sdiff.mp k).1
  rw [Cut.log_insert b hn, Cut.log_insert b pn]
  exact (log_diff c.pos (c.lower _ h p (hm hp) hn)
    (c.lower _ (sdiff_subset.trans h) p (hm hp) pn)).trans
      ((c.mean_diff A h p (hm hp) hn (disjoint_left.mp hd hp)).trans (hv p hp))

theorem activity_gap : ActivityGap := by
  intro t _ ht b d a_time hb ha P Q ha₁ ha₂ h
  have dp : Disjoint P Q := Cut.disjoint_seam _ _ ht
  have st := admissible_stable (filter_subset _ _) dp ha₁
  have lt := admissible_stable (Cut.lift_sub _) (Cut.lift_disjoint dp) ha₂
  exact short_box_gap hb ha ht ((le_abs_self _).trans ((Cut.seam_estimate ht st lt).trans h))

end Results.YMSquareBound.Range.Activity
