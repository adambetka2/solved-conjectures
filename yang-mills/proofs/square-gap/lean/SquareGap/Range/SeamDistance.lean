module

public import SquareGap.Range.SeamIdentity

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Cut
variable {L T t : ℕ}

def depth (i : Fin t) : ℕ :=
  min (t / 2) ((i.val + 1 - t / 2) + (t / 2 - (i.val + 1)))

lemma depth_seam {p : Plaq L t} (hp : p ∈ seam L t t) : depth p.1.2.2.2 = t / 2 := by
  have e := (mem_filter.mp hp).2.1
  unfold time at e
  unfold depth
  omega

lemma depth_other {p : Plaq L t} (hp : p ∈ seam L t (t / 2)) : depth p.1.2.2.2 = 0 := by
  have e := (mem_filter.mp hp).2.1
  unfold time at e
  unfold depth
  omega

lemma project_next [NeZero t] (i : Fin (2 * t)) :
    projectTime (finSuccMod i) = finSuccMod (projectTime i) := by
  have pv (j : Fin (2 * t)) : (projectTime j).val = if j.val < t then j.val else j.val - t := by
    unfold projectTime
    split <;> rfl
  apply Fin.ext
  rw [pv, next_val, next_val, pv]
  split_ifs <;> omega

lemma depth_next [NeZero t] (i : Fin t) :
    depth i ≤ depth (finSuccMod i) + 1 ∧ depth (finSuccMod i) ≤ depth i + 1 := by
  unfold depth
  rw [next_val]
  split <;> omega

variable [NeZero L] [NeZero T]

lemma step_time (x : Site4 L T) (d : Fin 4) :
    (stepSite4 x d).2.2.2 = x.2.2.2 ∨ (stepSite4 x d).2.2.2 = finSuccMod x.2.2.2 := by
  fin_cases d <;> first | exact Or.inl rfl | exact Or.inr rfl

lemma edge_time {p : Plaq L T} {e : Link4 L T} (hp : e ∈ edges p) :
    e.1.2.2.2 = p.1.2.2.2 ∨ e.1.2.2.2 = finSuccMod p.1.2.2.2 := by
  simp only [edges, plaqLinks4, mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact step_time _ _
  · exact step_time _ _
  · exact Or.inl rfl

def Steps (u : Fin T → ℕ) :=
  ∀ i, u i ≤ u (finSuccMod i) + 1 ∧ u (finSuccMod i) ≤ u i + 1

lemma adjacent {u : Fin T → ℕ} (h : Steps u) {p q : Plaq L T}
    (hd : ¬ Disjoint (edges p) (edges q)) : u q.1.2.2.2 ≤ u p.1.2.2.2 + 1 := by
  obtain ⟨e, hp, hq⟩ := not_disjoint_iff.mp hd
  rcases edge_time hp with a|a <;> rcases edge_time hq with c|c
  · rw [← a, ← c]; omega
  · rw [← a, c]; exact (h _).1
  · rw [← c, a]; exact (h _).2
  · have eq := congrArg finPredMod (a.symm.trans c)
    rw [finPredMod_finSuccMod, finPredMod_finSuccMod] at eq
    rw [eq]; omega

omit [NeZero L] [NeZero T] in
lemma log_cost {x y ε : ℝ} (he : ε < 1) (hx : |x| ≤ ε) (hy : |y| ≤ ε) :
    |Real.log (1 + x) - Real.log (1 + y)| ≤ |x - y| * (1 - ε)⁻¹ := by
  have t : 0 < 1 - ε := by linarith
  have one {u v : ℝ} (hu : |u| ≤ ε) (hv : |v| ≤ ε) :
      Real.log (1 + u) - Real.log (1 + v) ≤ |u - v| * (1 - ε)⁻¹ := by
    have hu' : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
    have hv' : 1 - ε ≤ 1 + v := by linarith [(abs_le.mp hv).1]
    have vp := t.trans_le hv'
    rw [← Real.log_div hu'.ne' vp.ne', ← div_eq_mul_inv]
    refine (Real.log_le_sub_one_of_pos (div_pos hu' vp)).trans ?_
    rw [div_sub_one vp.ne', add_sub_add_left_eq_sub]
    exact (div_le_div_of_nonneg_right (le_abs_self _) vp.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) t hv')
  have e := one hy hx
  rw [abs_sub_comm] at e
  exact abs_le.mpr ⟨by linarith, one hx hy⟩

lemma log_insert (b : ℝ) {p : Plaq L T} {A : Finset (Plaq L T)} (hp : p ∉ A) :
    change b p A = Real.log (1 + (plaquettes L T b).mean (excess b p) A) := by
  let g := plaquettes L T b
  have pos : 0 < 1 + g.mean (g.f p) A := by
    have v := g.Z_pos (insert p A)
    rw [g.Z_insert hp] at v
    exact pos_of_mul_pos_right v (g.Z_pos A).le
  change Real.log (g.Z (insert p A)) - Real.log (g.Z A) = Real.log (1 + g.mean (g.f p) A)
  rw [g.Z_insert hp, Real.log_mul (g.Z_pos A).ne' pos.ne', add_sub_cancel_left]

lemma stable_sparse {b ε a : ℝ} (s : sparse L T b ε a)
    {P Q : Finset (Plaq L T)} (hp : P ⊆ plaqs L T) {u : Fin T → ℕ} (h : Steps u) {k : ℕ}
    (p0 : ∀ p ∈ P, u p.1.2.2.2 = k) (q0 : ∀ q ∈ Q, u q.1.2.2.2 = 0) :
    Stable b P Q (2 * a⁻¹ ^ k * (1 - ε)⁻¹) := by
  intro A ha _ p hp' pn
  let w (p : Plaq L T) := u p.1.2.2.2
  have hn : p ∉ A \ Q := fun h => pn (mem_sdiff.mp h).1
  have hq : A \ Q ⊆ plaqs L T := sdiff_subset.trans ha
  have agree : Gas.Agree w A (A \ Q) := by
    intro q hq'
    rw [Finset.mem_sdiff]
    exact ⟨fun hm => ⟨hm, fun q' => (Nat.ne_of_gt hq') (q0 q q')⟩, And.left⟩
  have hdiff := Gas.mean_diff s (h := w) (fun _ _ _ _ d => adjacent h d)
    _ A ha (A \ Q) hq rfl agree p (hp hp') pn hn
  have ew : w p = k := p0 p hp'
  rw [ew] at hdiff
  rw [log_insert b pn, log_insert b hn]
  have sp := Gas.Sparse.lt s
  exact (log_cost sp (Gas.mean_le s _ A ha rfl p (hp hp') pn)
    (Gas.mean_le s _ _ hq rfl p (hp hp') hn)).trans
      (mul_le_mul_of_nonneg_right hdiff (inv_nonneg.mpr (by linarith)))

theorem sparse_fold {t : ℕ} [NeZero t] (ht : 3 ≤ t) {b ε a : ℝ}
    (s : sparse (2 * t) t b ε a) (r : sparse (2 * t) (2 * t) b ε a) :
    |shortFold t b| ≤ 24 * (2 * (t : ℝ)) ^ 3 * (1 - ε)⁻¹ * a⁻¹ ^ (t / 2) := by
  let P := seam (2 * t) t t
  let Q := seam (2 * t) t (t / 2)
  let d := 2 * a⁻¹ ^ (t / 2) * (1 - ε)⁻¹
  have p : Stable b P Q d := stable_sparse s (filter_subset _ _) (u := depth)
    depth_next (fun _ hp => depth_seam hp) (fun _ hq => depth_other hq)
  have st : Steps (fun i : Fin (2 * t) => depth (projectTime i)) := by
    intro i
    dsimp only
    rw [project_next]
    exact depth_next _
  have g : Stable b (lift P) (lift Q) d :=
    stable_sparse r (lift_sub _) st
      (fun _ hp => depth_seam (mem_lift.mp hp).2) (fun _ hq => depth_other (mem_lift.mp hq).2)
  refine (seam_estimate ht p g).trans (le_of_eq ?_)
  unfold d
  ring

theorem sparse_gap : SparseGap := by
  intro t _ ht b ε a a_time hb ha s r h
  exact short_box_gap hb ha ht ((le_abs_self _).trans ((sparse_fold ht s r).trans h))

end Results.YMSquareBound.Range.Cut
