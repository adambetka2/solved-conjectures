module

public import Conway99.SupportGap

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Diagonal

structure Star {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (W : Type*) [AddCommGroup W] [Module (ZMod 3) W] where
  graph : G.IsSRGWith 99 14 1 2
  ev : V → W →ₗ[ZMod 3] ZMod 3
  center : ev x = 0
  near : ∀ ⦃y⦄, G.Adj x y → ev y = 0
  line : ∀ ⦃a b u⦄, G.Adj a b → G.Adj a u → G.Adj b u → ev a + ev b + ev u = 0
  separate : ∀ t, (∀ y, ev y t = 0) → t = 0

namespace Star

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z a b u v w : V} {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [Fintype W]

variable (F : Star G x W)

noncomputable def active : Finset V := by
  classical
  exact univ.filter fun y => F.ev y ≠ 0

omit [Fintype W] [DecidableEq V] in
lemma mem_active : y ∈ F.active ↔ F.ev y ≠ 0 := by
  classical
  simp [active]

omit [Fintype W] in
lemma outer (m : y ∈ F.active) : y ∈ across G x := by
  rw [F.mem_active] at m
  exact mem_across.mpr ⟨fun e => m (e ▸ F.center), fun a => m (F.near a)⟩

omit [Fintype W] in
lemma active_max : F.active.card ≤ 84 :=
  (card_le_card (show F.active ⊆ across G x from fun _ => F.outer)).trans_eq
    (count_across F.graph x)

omit [Fintype W] in
lemma weights {t : W} (m : t ≠ 0) :
    54 ≤ (univ.filter fun y => F.ev y t ≠ 0).card ∧
    (univ.filter fun y => F.ev y t ≠ 0).card ≤ 66 ∧
    6 ∣ (univ.filter fun y => F.ev y t ≠ 0).card := by
  let c (y : V) := F.ev y t
  have p : ∀ ⦃a b u⦄, G.Adj a b → G.Adj a u → G.Adj b u → c a + c b + c u = 0 := by
    intro a b u ab au bu
    exact DFunLike.congr_fun (F.line ab au bu) t
  have n : c ≠ 0 := fun h => m (F.separate t fun y => congrFun h y)
  have a : ∀ y, G.Adj x y → c y = 0 := fun y m => by simp [c, F.near m]
  have z : c x = 0 := by simp [c, F.center]
  exact ⟨supported_weight p F.graph z a n,upper_weight p F.graph z a,weight_six p F.graph z a⟩

lemma frequency (l : W →ₗ[ZMod 3] ZMod 3) :
    3 * (univ.filter fun t => l t ≠ 0).card ≤ 2 * Fintype.card W := by
  classical
  have a : Module.finrank (ZMod 3) W ≤ Module.finrank (ZMod 3) (LinearMap.ker l) + 1 := by
    have q := (LinearMap.range l).finrank_le
    rw [Module.finrank_self] at q
    have e := l.finrank_range_add_finrank_ker
    omega
  have b : Fintype.card W ≤ 3 * Fintype.card (LinearMap.ker l) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), Module.card_eq_pow_finrank (K := ZMod 3)
      (V := LinearMap.ker l), ZMod.card]
    simpa [pow_succ, Nat.mul_comm] using Nat.pow_le_pow_right (by decide : 0 < 3) a
  have d : Fintype.card (LinearMap.ker l) = (univ.filter fun t => l t = 0).card := by
    rw [Fintype.card_subtype (fun t => t ∈ LinearMap.ker l)]
    congr 1
    ext t
    simp
  rw [d] at b
  have q := univ.card_filter_add_card_filter_not (fun t => l t = 0)
  rw [card_univ] at q
  change (univ.filter fun t => l t = 0).card +
    (univ.filter fun t => l t ≠ 0).card = Fintype.card W at q
  omega

omit [Fintype W] [DecidableEq V] in
lemma plotkin (q : ℕ)
    (w : ∀ t : W, t ≠ 0 → 2 * q ≤ (univ.filter fun y => F.ev y t ≠ 0).card)
    (S : Finset V) (E : Submodule (ZMod 3) W) [Fintype E]
    (m : ∀ t ∈ E, ∀ y, F.ev y t ≠ 0 → y ∈ S) :
    3 * q * (Fintype.card E - 1) ≤ Fintype.card E * S.card := by
  classical
  let f (t : E) (y : V) : ℕ := if F.ev y t.val ≠ 0 then 1 else 0
  have low : 2 * q * (Fintype.card E - 1) ≤ ∑ t : E, ∑ y ∈ S, f t y := by
    have byword (t : E) : (if t = 0 then 0 else 2 * q) ≤ ∑ y ∈ S, f t y := by
      split
      · exact Nat.zero_le _
      · rename_i e
        have b := w t.val (fun d => e (Subtype.ext d))
        simp only [f, sum_boole, Nat.cast_id]
        exact b.trans (card_le_card fun y hy => mem_filter.mpr
          ⟨m t.val t.property y (mem_filter.mp hy).2, (mem_filter.mp hy).2⟩)
    have r := sum_le_sum (s := univ) fun t _ => byword t
    have a : ∑ t : E, (if t = 0 then (0 : ℕ) else 2 * q) =
        2 * q * (Fintype.card E - 1) := by
      rw [← sum_erase_add _ _ (mem_univ (0 : E)), sum_ite_of_false
        (fun _ m => (mem_erase.mp m).1)]
      simp [card_erase_of_mem, Nat.mul_comm]
    rwa [a] at r
  have hi (y : V) : 3 * ∑ t : E, f t y ≤ 2 * Fintype.card E := by
    have q := frequency ((F.ev y).comp E.subtype)
    simp only [f, sum_boole, Nat.cast_id]
    exact q
  have u := sum_le_sum (s := S) fun y _ => hi y
  rw [← mul_sum, sum_comm, sum_const, nsmul_eq_mul] at u
  linarith

lemma shortened {n k : ℕ} (large : n ≤ Module.finrank (ZMod 3) W) (a : Fin k → V) (S : Finset V)
    (m : ∀ t, (∀ i, F.ev (a i) t = 0) → ∀ y, F.ev y t ≠ 0 → y ∈ S) :
    81 * (3 ^ (n - k) - 1) ≤ 3 ^ (n - k) * S.card := by
  classical
  let l := LinearMap.pi fun i => F.ev (a i)
  let E := LinearMap.ker l
  have r : n - k ≤ Module.finrank (ZMod 3) E := by
    have q := (LinearMap.range l).finrank_le
    rw [Module.finrank_pi, Fintype.card_fin] at q
    have b := l.finrank_range_add_finrank_ker
    unfold E
    omega
  have b : 3 ^ (n - k) ≤ Fintype.card E := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
    exact Nat.pow_le_pow_right (by decide) r
  have e := F.plotkin 27 (fun _ m => (F.weights m).1) S E (fun t ht => m t (fun i => congrFun (LinearMap.mem_ker.mp ht) i))
  norm_num at e
  have g : 0 < 3 ^ (n - k) := by positivity
  by_cases q : 81 ≤ S.card
  · exact (Nat.mul_le_mul_left 81 (Nat.sub_le _ _)).trans
      ((Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ q))
  have p : 3 ^ (n - k) * 81 + Fintype.card E * S.card ≤
      Fintype.card E * 81 + 3 ^ (n - k) * S.card := by
    have v := Nat.mul_le_mul_right (Fintype.card E - 3 ^ (n - k)) (Nat.le_of_not_ge q)
    have w := Nat.sub_add_cancel b
    conv_lhs => rhs; lhs; rw [← w]
    conv_rhs => lhs; lhs; rw [← w]
    linarith
  have f : 81 * (3 ^ (n - k) - 1) + 81 = 81 * 3 ^ (n - k) := by omega
  have a' : 81 * (Fintype.card E - 1) + 81 = 81 * Fintype.card E := by omega
  linarith only [f, a', e, p]

lemma one_left (large : 4 ≤ Module.finrank (ZMod 3) W) (a : V) {S : Finset V} (s : S ⊆ F.active)
    (z : ∀ t, F.ev a t = 0 → ∀ y ∈ S, F.ev y t = 0) :
    78 + S.card ≤ F.active.card := by
  have e := F.shortened large (![a]) (F.active \ S) (by
    intro t h y m
    exact mem_sdiff.mpr ⟨F.mem_active.mpr fun w => m (DFunLike.congr_fun w t),
      fun n => m (z t (h 0) y n)⟩)
  rw [card_sdiff_of_subset s] at e
  have := card_le_card s
  norm_num at e
  omega

lemma two_left (large : 4 ≤ Module.finrank (ZMod 3) W) (a b : V) {S : Finset V} (s : S ⊆ F.active)
    (z : ∀ t, F.ev a t = 0 → F.ev b t = 0 → ∀ y ∈ S, F.ev y t = 0) :
    72 + S.card ≤ F.active.card := by
  have e := F.shortened large (![a,b]) (F.active \ S) (by
    intro t h y m
    exact mem_sdiff.mpr ⟨F.mem_active.mpr fun w => m (DFunLike.congr_fun w t),
      fun n => m (z t (h 0) (h 1) y n)⟩)
  rw [card_sdiff_of_subset s] at e
  have := card_le_card s
  norm_num at e
  omega

lemma active_min (large : 3 ≤ Module.finrank (ZMod 3) W) : 78 ≤ F.active.card := by
  have b := F.shortened large (Fin.elim0 : Fin 0 → V) F.active
    (fun t _ y m => F.mem_active.mpr fun w => m (DFunLike.congr_fun w t))
  norm_num at b
  omega

end Star

end Conway99.Ternary
