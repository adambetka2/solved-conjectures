module

public import Conway99.WingMoments

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary.Wing

open Finset Matrix Transport Correspondence Rigidity Diagonal

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "𝔽" => ZMod 3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z i j k : V} {f : V → 𝔽}

local notation "A" => G.adjMatrix 𝔽
local notation "B" => G.adjMatrix ℤ
local notation "X" => exterior G x y z
local notation "Y" => exterior G y x z

def fiber (S : Finset V) (f : V → 𝔽) (t : 𝔽) := S.filter fun i => f i = t

def signed (t : 𝔽) : ℤ := (if t = 1 then 1 else 0) - (if t = -1 then 1 else 0)

lemma signed_cast (t : 𝔽) : (signed t : 𝔽) = t := by
  have p := ZMod.val_lt t
  have e : (t.val : 𝔽) = t := ZMod.natCast_zmod_val t
  by_cases a : t = 0
  · rw [a]; decide
  by_cases b : t = 1
  · rw [b]; decide
  have q : t.val ≠ 0 := by intro h; rw [h, Nat.cast_zero] at e; exact a e.symm
  have r : t.val ≠ 1 := by intro h; rw [h, Nat.cast_one] at e; exact b e.symm
  rw [← e, show t.val = 2 by omega]
  decide

lemma signed_zero : signed 0 = 0 := by decide

lemma signed_neg (t : 𝔽) : signed (-t) = -signed t := by
  simp only [signed, neg_eq_iff_eq_neg, neg_neg]
  ring

omit [Fintype V] [DecidableEq V] in
lemma signed_sum (S : Finset V) (f : V → 𝔽) :
    ∑ i ∈ S, signed (f i) = ((fiber S f 1).card : ℤ) - (fiber S f (-1)).card := by
  simp [fiber, signed, sum_sub_distrib]

omit [Fintype V] [DecidableEq V] in
lemma signed_mass (S : Finset V) (f : V → 𝔽) :
    ∑ i ∈ S, (signed (f i)) ^ 2 = ((fiber S f 1).card : ℤ) + (fiber S f (-1)).card := by
  have t (u : 𝔽) : signed u ^ 2 = (if u = 1 then 1 else 0) + (if u = -1 then 1 else 0) := by
    by_cases v : u = 1
    · rw [v]; decide
    simp [signed, v]
  simp [fiber, t, sum_add_distrib]

omit [Fintype V] [DecidableEq V] in
lemma fiber_neg (S T : Finset V) (f : V → 𝔽)
    (b : ∀ g : 𝔽 → ℤ, ∑ i ∈ T, g (f i) = ∑ i ∈ S, g (-f i)) (t : 𝔽) :
    (fiber T f (-t)).card = (fiber S f t).card := by
  have v := b fun u => if u = -t then 1 else 0
  simpa [fiber] using v

lemma split_sum {R : Type*} [AddCommMonoid R] {w : V → R}
    (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z)
    (s : ∀ i, i ∉ X → i ∉ Y → w i = 0) :
    ∑ i, w i = ∑ i ∈ X, w i + ∑ i ∈ Y, w i := by
  have v : Disjoint X Y := disjoint_left.mpr fun _ m n =>
    (away h e a b m).1 (mem_side.mp n).2.2
  rw [← sum_union v]
  exact (sum_subset (subset_univ _) fun i _ t =>
    s i (fun m => t (mem_union_left _ m)) (fun m => t (mem_union_right _ m))).symm

lemma side_mark (u : f x = 0) (v : f y = 0) (lz : f z = 0)
    (s : ∀ i, ¬ G.Adj x i → ¬ G.Adj y i → f i = 0) (i : V)
    (m : i ∉ X) (n : i ∉ Y) : f i = 0 := by
  by_cases t : i = x
  · exact t.symm ▸ u
  by_cases j : i = y
  · exact j.symm ▸ v
  by_cases k : i = z
  · exact k.symm ▸ lz
  exact s i (fun w => m (mem_side.mpr ⟨k,j,w⟩)) (fun w => n (mem_side.mpr ⟨k,t,w⟩))

lemma signed_split (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z) (s : ∀ i, i ∉ X → i ∉ Y → f i = 0) :
    signed ∘ f = mark (fiber X f 1) - mark (fiber X f (-1)) -
      mark (fiber Y f (-1)) + mark (fiber Y f 1) := by
  ext i
  by_cases m : i ∈ X
  · have n : i ∉ Y := fun v => (away h e a b m).1 (mem_side.mp v).2.2
    simp [Function.comp, mark, fiber, signed, m, n]
  by_cases n : i ∈ Y
  · simp [Function.comp, mark, fiber, signed, m, n]
    ring
  simp [Function.comp, mark, fiber, signed_zero, m, n, s i m n]

lemma signed_row (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z)
    (s : ∀ i, ¬ G.Adj x i → ¬ G.Adj y i → f i = 0)
    (d : A *ᵥ f = 0) (u : f x = 0) (m : i ∈ X) :
    (B *ᵥ (signed ∘ f)) i = 0 := by
  obtain ⟨j, ⟨n, ij⟩, _⟩ := mate h e a b m
  obtain ⟨k, ⟨p, ik⟩, _⟩ := other_corner h e a b m
  have c := three_entries h e a b s m n ij p ik
  rw [d, Pi.zero_apply, u, zero_add] at c
  have t : ∀ i, ¬ G.Adj x i → ¬ G.Adj y i → (signed ∘ f) i = 0 :=
    fun i a b => by rw [Function.comp_apply, s i a b, signed_zero]
  rw [three_entries h e a b t m n ij p ik]
  simp [Function.comp, u, signed_zero, eq_neg_of_add_eq_zero_right c.symm, signed_neg]

lemma signed_center (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z)
    (v : f y = 0) (lz : f z = 0) :
    (B *ᵥ (signed ∘ f)) x = ((fiber X f 1).card : ℤ) - (fiber X f (-1)).card := by
  have m : y ∈ G.neighborFinset x := by simpa using e
  have n : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨b.ne.symm, by simpa using a⟩
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply, ← sum_erase_add _ _ m,
    ← sum_erase_add _ _ n, ← signed_sum]
  simp [Function.comp, lz, v, signed_zero, exterior]

lemma signed_energy (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z)
    (s : ∀ i, ¬ G.Adj x i → ¬ G.Adj y i → f i = 0)
    (d : A *ᵥ f = 0) :
    ∑ i, (B *ᵥ (signed ∘ f)) i ^ 2 =
      24 * (((fiber X f 1).card : ℤ) + (fiber X f (-1)).card) := by
  obtain ⟨u, v, lz, o⟩ := balance h e a b f s d
  have t := side_mark u v lz s
  have l : ∑ i, (signed ∘ f) i = 0 := by
    rw [split_sum h e a b (fun i m n => by simp [Function.comp, t i m n, signed_zero])]
    simp only [Function.comp_apply, o signed, signed_neg, sum_neg_distrib, add_neg_cancel]
  have k : ∑ i, (signed ∘ f) i ^ 2 =
      2 * (((fiber X f 1).card : ℤ) + (fiber X f (-1)).card) := by
    rw [split_sum h e a b (w := fun i => (signed ∘ f) i ^ 2)
      (fun i m n => by simp [Function.comp, t i m n, signed_zero])]
    simp only [Function.comp_apply, o (fun j => signed j ^ 2), signed_neg, neg_sq, two_mul,
      signed_mass]
  have q : ∑ i, (signed ∘ f) i * (B *ᵥ (signed ∘ f)) i = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases m : i ∈ X
    · rw [signed_row h e a b s d u m, mul_zero]
    by_cases n : i ∈ Y
    · rw [signed_row h e.symm b a (fun i a b => s i b a) d v n, mul_zero]
    rw [Function.comp_apply, t i m n, signed_zero, zero_mul]
  rw [neighbor_square h, k, l, q]
  ring

lemma side_sub (t : 𝔽) : fiber X f t ⊆ G.neighborFinset x := by
  intro i m
  exact (G.mem_neighborFinset _ _).mpr (mem_side.mp (mem_filter.mp m).1).2.2

lemma zero_of_short (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z)
    (s : ∀ i, ¬ G.Adj x i → ¬ G.Adj y i → f i = 0)
    (d : A *ᵥ f = 0) (g : (fiber X f 1).card + (fiber X f (-1)).card ≤ 8) :
    f = 0 := by
  obtain ⟨u, v, lz, o⟩ := balance h e a b f s d
  have t := side_mark u v lz s
  have cq := fiber_neg X Y f o 1
  have cr := fiber_neg X Y f o (-1)
  rw [neg_neg] at cr
  have dv (i : V) : 3 ∣ (B *ᵥ (signed ∘ f)) i := by
    have q := congrFun d i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    simpa only [_root_.SimpleGraph.adjMatrix_mulVec_apply, Int.cast_sum, Function.comp_apply,
      signed_cast, Pi.zero_apply] using q
  have l := signed_center e.symm b a u lz
  rw [cr, cq] at l
  have k := narrow_energy h e.ne (side_sub 1) (side_sub (-1)) (side_sub (-1)) (side_sub 1)
    cq cr (signed_split h e a b t) dv (signed_center e a b v lz) l (signed_energy h e a b s d) g
  have p : fiber X f 1 = ∅ := card_eq_zero.mp (by omega)
  have n : fiber X f (-1) = ∅ := card_eq_zero.mp (by omega)
  have q : fiber Y f (-1) = ∅ := card_eq_zero.mp (by omega)
  have r : fiber Y f 1 = ∅ := card_eq_zero.mp (by omega)
  funext i
  have j := congrFun (signed_split h e a b t) i
  simp [Function.comp, p, n, q, r, mark] at j
  change f i = 0
  rw [← signed_cast (f i), j, Int.cast_zero]

omit [Fintype V] [DecidableEq V] in
lemma repeated (S : Finset V) (u : S.card = 12) (f : V → 𝔽) : ∃ c, 4 ≤ (fiber S f c).card := by
  have t : ∑ c, (fiber S f c).card = 12 := by
    simp only [fiber, Finset.card_filter]
    rw [sum_comm]
    simp [u]
  by_contra! h
  have q : ∑ c, (fiber S f c).card ≤ ∑ _ : 𝔽, (3 : ℕ) :=
    sum_le_sum fun c _ => Nat.le_of_lt_succ (h c)
  rw [t, sum_const, card_univ, ZMod.card] at q
  norm_num at q

omit [Fintype V] in
lemma few (S : Finset V) (u : S.card = 12) (f : V → 𝔽) (m : 4 ≤ (fiber S f 0).card) :
    (fiber S f 1).card + (fiber S f (-1)).card ≤ 8 := by
  have q : Disjoint (fiber S f 1) (fiber S f (-1)) :=
    disjoint_left.mpr fun _ a b => (by decide : (1 : 𝔽) ≠ -1)
      ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have w : fiber S f 1 ∪ fiber S f (-1) ⊆ S \ fiber S f 0 := by
    intro i p
    have t : i ∈ S ∧ f i ≠ 0 := by
      rcases mem_union.mp p with a | a
      · exact ⟨(mem_filter.mp a).1, by rw [(mem_filter.mp a).2]; decide⟩
      · exact ⟨(mem_filter.mp a).1, by rw [(mem_filter.mp a).2]; decide⟩
    exact mem_sdiff.mpr ⟨t.1, fun l => t.2 (mem_filter.mp l).2⟩
  have j := card_le_card w
  rw [card_union_of_disjoint q, card_sdiff_of_subset (show fiber S f 0 ⊆ S from filter_subset _ _), u] at j
  omega

lemma generator_zero (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    A *ᵥ ((A + 1) *ᵥ (Pi.single x 1 - Pi.single y 1)) = 0 := by
  have t (i j : V) : (A * (A + 1)) i j = 2 := by
    have l := Rigidity.pair h i j
    simp_rw [Rigidity.symm (G := G) _ i] at l
    have q := congrArg (Int.castRingHom 𝔽) l
    simp only [map_sum, map_mul, map_add, map_sub, apply_ite (Int.castRingHom 𝔽),
      map_ofNat, map_zero, map_one, edge, show (12 : 𝔽) = 0 by decide, ite_self, zero_add] at q
    rw [mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
    simp only [_root_.SimpleGraph.adjMatrix_apply]
    rw [q, sub_add_cancel]
  funext i
  rw [mulVec_mulVec, mulVec_sub, mulVec_single, mulVec_single]
  simp [t]

lemma generator_outside (e : G.Adj x y) (lx : ¬ G.Adj x i) (ly : ¬ G.Adj y i) :
    ((A + 1) *ᵥ (Pi.single x 1 - Pi.single y 1)) i = 0 := by
  have ix : i ≠ x := fun v => ly (v.symm ▸ e.symm)
  have iy : i ≠ y := fun v => lx (v.symm ▸ e)
  simp [mulVec_sub, mulVec_single, _root_.SimpleGraph.adjMatrix_apply,
    ix, iy, show ¬ G.Adj i x from fun v => lx v.symm,
    show ¬ G.Adj i y from fun v => ly v.symm]

lemma generator_one (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z) (m : i ∈ X) :
    ((A + 1) *ᵥ (Pi.single x 1 - Pi.single y 1)) i = 1 := by
  obtain ⟨_, iy, xi⟩ := mem_side.mp m
  have ny := (away h e a b m).1
  simp [mulVec_sub, mulVec_single, _root_.SimpleGraph.adjMatrix_apply,
    xi.ne.symm, iy, xi.symm, show ¬ G.Adj i y from fun v => ny v.symm]

theorem kernel_iff (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (f : V → 𝔽) (s : ∀ i, ¬ G.Adj x i → ¬ G.Adj y i → f i = 0) :
    A *ᵥ f = 0 ↔ ∃ c : 𝔽, f = c • ((A + 1) *ᵥ (Pi.single x 1 - Pi.single y 1)) := by
  constructor
  · intro d
    obtain ⟨z, a, b⟩ := Diagonal.triangle h e
    let D := (A + 1) *ᵥ (Pi.single x 1 - Pi.single y 1)
    have l := twelve_side h e.symm b a
    obtain ⟨c, m⟩ := repeated (exterior G x y z) l f
    let g := f - c • D
    have r : A *ᵥ g = 0 := by
      rw [show g = f - c • D from rfl, mulVec_sub, mulVec_smul, d, generator_zero h, smul_zero,
        sub_zero]
    have p (i : V) (u : ¬ G.Adj x i) (v : ¬ G.Adj y i) : g i = 0 := by
      simp [g, D, s i u v, generator_outside e u v]
    have q : fiber (exterior G x y z) f c ⊆ fiber (exterior G x y z) g 0 := by
      intro i hi
      obtain ⟨w, o⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨w, by simp [g, D, generator_one h e a b w, o]⟩
    exact ⟨c, sub_eq_zero.mp (zero_of_short h e a b p r (few _ l g (m.trans (card_le_card q))))⟩
  rintro ⟨c, rfl⟩
  rw [mulVec_smul, generator_zero h, smul_zero]

theorem independent (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z) (i : V) (m : i ∈ X)
    (f : V → 𝔽) (s : ∀ j, ¬ G.Adj x j → ¬ G.Adj y j → f j = 0)
    (v : f i = 0) (d : A *ᵥ f = 0) : f = 0 := by
  obtain ⟨c, rfl⟩ := (kernel_iff h e f s).mp d
  rw [Pi.smul_apply, generator_one h e a b m, smul_eq_mul, mul_one] at v
  rw [v, zero_smul]

end Conway99.Ternary.Wing
