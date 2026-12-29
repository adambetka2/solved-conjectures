module

public import Conway99.StarLabels

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary.Star

open Finset Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z a b u v w : V} {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [Fintype W]

variable (F : Star G x W)

noncomputable def fiber (l : W →ₗ[ZMod 3] ZMod 3) : Finset V := by
  classical
  exact univ.filter fun y => F.ev y = l

noncomputable def dir (y : V) := F.fiber (F.ev y) ∪ F.fiber (-F.ev y)

omit [Fintype W] [DecidableEq V] in
lemma mem_fiber {l : W →ₗ[ZMod 3] ZMod 3} : z ∈ F.fiber l ↔ F.ev z = l := by
  classical
  simp [fiber]

omit [Fintype W] in
lemma mem_dir : z ∈ F.dir y ↔ F.ev z = F.ev y ∨ F.ev z = -F.ev y := by
  simp [dir, F.mem_fiber]

omit [Fintype W] in
lemma self_dir (y : V) : y ∈ F.dir y := F.mem_dir.mpr (Or.inl rfl)

omit [Fintype W] in
lemma dir_eq : z ∈ F.dir y ↔ F.dir z = F.dir y := by
  constructor
  · intro m
    rcases F.mem_dir.mp m with e|e
    · simp [dir, e]
    · simp [dir, e, union_comm]
  · intro e
    rw [← e]
    exact F.self_dir z

omit [Fintype W] in
lemma disjoint (n : F.dir y ≠ F.dir z) : Disjoint (F.dir y) (F.dir z) :=
  disjoint_left.mpr fun _ m k => n ((F.dir_eq.mp m).symm.trans (F.dir_eq.mp k))

omit [Fintype W] in
lemma dir_sub (m : y ∈ F.active) : F.dir y ⊆ F.active := by
  intro z hz
  rw [F.mem_active] at m ⊢
  rcases F.mem_dir.mp hz with e|e <;> simp [e,m]

omit [Fintype W] in
lemma dir_zero (t : W) (h : F.ev y t = 0) : ∀ a ∈ F.dir y, F.ev a t = 0 := by
  intro a m
  rcases F.mem_dir.mp m with e|e <;> simp [e,h]

omit [Fintype W] [DecidableEq V] in
lemma line_zero (t : W) (yz : G.Adj y z) (ya : G.Adj y a) (za : G.Adj z a)
    (hy : F.ev y t = 0) (hz : F.ev z t = 0) : F.ev a t = 0 := by
  have b := DFunLike.congr_fun (F.line yz ya za) t
  simpa [hy,hz] using b

omit [Fintype W] [DecidableEq V] in
lemma twice (l : W →ₗ[ZMod 3] ZMod 3) : l + l = -l := by
  rw [← two_smul (ZMod 3) l, show (2 : ZMod 3) = -1 from by decide, neg_one_smul]

omit [Fintype W] [DecidableEq V] in
lemma neg_ne {l : W →ₗ[ZMod 3] ZMod 3} (m : l ≠ 0) : l ≠ -l := by
  intro e
  have q := twice l
  rw [← e] at q
  exact m (add_left_cancel (q.trans (add_zero _).symm))

omit [Fintype W] in
lemma opposite (m : z ∈ tips G y x) : F.ev z = -F.ev y := by
  obtain ⟨yz,a,ma,za⟩ := mem_tips.mp m
  obtain ⟨ya,xa⟩ := mem_common.mp ma
  have q := F.line yz.symm za ya
  rw [F.near xa, add_zero] at q
  exact eq_neg_of_add_eq_zero_left q

lemma tip_swap (m : z ∈ tips G y x) : y ∈ tips G z x := by
  obtain ⟨yz,a,ma,za⟩ := mem_tips.mp m
  obtain ⟨ya,xa⟩ := mem_common.mp ma
  exact mem_tips.mpr ⟨yz.symm,a,mem_common.mpr ⟨za,xa⟩,ya⟩

omit [Fintype W] in
lemma tips_fiber {l : W →ₗ[ZMod 3] ZMod 3} (m : y ∈ F.fiber l) :
    tips G y x ⊆ F.fiber (-l) := by
  intro z q
  rw [F.mem_fiber, F.opposite q, F.mem_fiber.mp m]

omit [Fintype W] in
lemma fiber_count {l : W →ₗ[ZMod 3] ZMod 3} (m : l ≠ 0) :
    (∑ y ∈ F.fiber l, ∑ z ∈ F.fiber (-l), if z ∈ tips G y x then 1 else 0 : ℕ) =
      (F.fiber l).card * 2 := by
  have b (y : V) (hy : y ∈ F.fiber l) : (F.fiber (-l)).filter (· ∈ tips G y x) =
      tips G y x := by
    ext z
    exact mem_filter.trans (and_iff_right_of_imp fun hz => F.tips_fiber hy hz)
  have q (y : V) (hy : y ∈ F.fiber l) : (tips G y x).card = 2 := by
    have e := F.mem_fiber.mp hy
    exact tips_card F.graph (reverse (F.outer (F.mem_active.mpr (e ▸ m))))
  simp only [← card_filter]
  rw [sum_congr rfl fun y hy => congrArg card (b y hy) |>.trans (q y hy), sum_const,
    smul_eq_mul]

omit [Fintype W] in
lemma balanced {l : W →ₗ[ZMod 3] ZMod 3} (m : l ≠ 0) :
    (F.fiber l).card = (F.fiber (-l)).card := by
  have a := F.fiber_count m
  have b := F.fiber_count (neg_ne_zero.mpr m)
  rw [neg_neg, sum_comm] at b
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  rw [← a, ← b]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  by_cases m : z ∈ tips G y x
  · rw [ite_eq_left m, ite_eq_left (tip_swap m)]
  · rw [ite_eq_right m, ite_eq_right (fun h => m (tip_swap h))]

omit [Fintype W] in
lemma size_dir (m : y ∈ F.active) :
    (F.dir y).card = 2 * (F.fiber (F.ev y)).card := by
  have h := F.mem_active.mp m
  have q : Disjoint (F.fiber (F.ev y)) (F.fiber (-F.ev y)) := by
    exact disjoint_left.mpr fun _ a b => neg_ne h ((F.mem_fiber.mp a).symm.trans
      (F.mem_fiber.mp b))
  rw [dir, card_union_of_disjoint q, ← F.balanced h, two_mul]

omit [Fintype W] in
lemma dir_min (m : y ∈ F.active) : 4 ≤ (F.dir y).card := by
  have b := card_le_card (F.tips_fiber (F.mem_fiber.mpr (rfl : F.ev y = F.ev y)))
  rw [tips_card F.graph (reverse (F.outer m)), ← F.balanced (F.mem_active.mp m)] at b
  rw [F.size_dir m]
  omega

lemma dir_max (large : 4 ≤ Module.finrank (ZMod 3) W) (m : y ∈ F.active) : (F.dir y).card ≤ 6 := by
  have b := F.one_left large y (F.dir_sub m) F.dir_zero
  have := F.active_max
  omega

end Conway99.Ternary.Star
