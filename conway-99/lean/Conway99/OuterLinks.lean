module

public import Conway99.OuterProjection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module

variable {F V : Type*} [Fintype F] [DecidableEq F] [DecidableEq V]
  {a : Finset F} {l : F → Finset V} {b : Finset V}

structure OuterLink (a : Finset F) (l : F → Finset V) (b : Finset V) : Prop where
  size : b.card = 8
  sub : ∀ f ∈ a, l f ⊆ b
  pair : ∀ f ∈ a, (l f).card = 2
  inj : Set.InjOn l ↑a
  cover : ∀ i ∈ b, ∃ f ∈ a, i ∈ l f

def linkCycles (a : Finset F) (l : F → Finset V) (b : Finset V) :
    Submodule ℚ (F → ℚ) where
  carrier := {u | (∀ f ∉ a, u f = 0) ∧ ∀ i ∈ b, ∑ f ∈ a with i ∈ l f, u f = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v h k
    exact ⟨fun f hf => by simp [h.1 f hf, k.1 f hf],
      fun i hi => by simp [sum_add_distrib, h.2 i hi, k.2 i hi]⟩
  smul_mem' := by
    intro r u h
    exact ⟨fun f hf => by simp [h.1 f hf],
      fun i hi => by simp [← mul_sum, h.2 i hi]⟩

omit [Fintype F] [DecidableEq F] in
lemma OuterLink.swap (h : OuterLink a l b) (u : linkCycles a l b) (v : V → ℚ) :
    ∑ f ∈ a, (∑ i ∈ l f, v i) * u.val f = 0 := by
  calc
    _ = ∑ f ∈ a, ∑ i ∈ b, if i ∈ l f then v i * u.val f else 0 := by
      refine sum_congr rfl fun f hf => ?_
      have e : b.filter (fun i => i ∈ l f) = l f := by
        ext i
        exact mem_filter.trans ⟨And.right, fun hi => ⟨h.sub f hf hi,hi⟩⟩
      rw [sum_mul, ← sum_filter, e]
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun i hi => ?_
      rw [← sum_filter, ← mul_sum, u.property.2 i hi, mul_zero]

omit [Fintype F] [DecidableEq F] in
lemma OuterLink.total (h : OuterLink a l b) (u : linkCycles a l b) :
    ∑ f ∈ a, u.val f = 0 := by
  have e := h.swap u (fun _ => 1)
  have s (f : F) (hf : f ∈ a) : ∑ _i ∈ l f, (1 : ℚ) = 2 := by simp [h.pair f hf]
  rw [sum_congr rfl (fun f hf => congrArg (· * u.val f) (s f hf)), ← mul_sum] at e
  linarith

omit [DecidableEq F] in
lemma linkCycles_energy (u : linkCycles a l b) :
    ∑ f ∈ a, u.val f ^ 2 = ∑ f, u.val f ^ 2 :=
  sum_subset (subset_univ a) fun f _ hf => by simp [u.property.1 f hf]

lemma linkCycles_trace :
    ∑ f ∈ a, faceMass (linkCycles a l b) f = (finrank ℚ (linkCycles a l b) : ℚ) := by
  rw [← faceMass_sum]
  exact sum_subset (subset_univ a) fun f _ hf =>
    (faceColumn (linkCycles a l b) f).property.1 f hf

def linkPotential (w : ↥b → ℚ) (i : V) := if hi : i ∈ b then w ⟨i,hi⟩ else 0

def linkMap (a : Finset F) (l : F → Finset V) (b : Finset V) :
    (linkCycles a l b × (↥b → ℚ)) →ₗ[ℚ] (↥a → ℚ) where
  toFun z f := z.1.val f + ∑ i ∈ l f, linkPotential z.2 i
  map_add' := by
    intro x y
    ext f
    have e (i : V) : linkPotential (x.2 + y.2) i = linkPotential x.2 i + linkPotential y.2 i := by
      unfold linkPotential
      split <;> simp
    simp [e, sum_add_distrib]
    ring
  map_smul' := by
    intro r x
    ext f
    simp [linkPotential, mul_add, mul_sum, mul_dite]

omit [DecidableEq F] in
theorem OuterLink.rank (h : OuterLink a l b) (full : ∀ v : V → ℚ,
    (∀ g ∈ a, ∑ i ∈ l g, v i = 0) → ∀ i ∈ b, v i = 0) :
    finrank ℚ (linkCycles a l b) + 8 ≤ a.card := by
  have inj : Function.Injective (linkMap a l b) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨u,w⟩ e
    have r (f : F) (hf : f ∈ a) : u.val f + ∑ i ∈ l f, linkPotential w i = 0 :=
      congrFun e ⟨f,hf⟩
    have z : ∑ f ∈ a, u.val f ^ 2 = 0 := by
      have t := h.swap u (linkPotential w)
      rw [← neg_zero, ← t, ← sum_neg_distrib]
      exact sum_congr rfl fun f hf => by rw [eq_neg_of_add_eq_zero_left (r f hf)]; ring
    have zu : u = 0 := by
      ext f
      by_cases hf : f ∈ a
      · exact sq_eq_zero_iff.mp
          ((sum_eq_zero_iff_of_nonneg fun g _ => sq_nonneg (u.val g)).mp z f hf)
      exact u.property.1 f hf
    subst u
    have zw : w = 0 := by
      ext i
      have t := full (linkPotential w) (fun g hg => by simpa using r g hg) i i.property
      simpa [linkPotential] using t
    rw [zw]
    rfl
  have d := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_prod, Module.finrank_pi, h.size] using d

omit [Fintype F] [DecidableEq F] in
lemma OuterLink.ends (h : OuterLink a l b) {g : F} (hg : g ∈ a) {i : V} (hi : i ∈ l g) :
    ∃ j ∈ b, j ≠ i ∧ l g = {i,j} := by
  obtain ⟨x,y,n,e⟩ := card_eq_two.mp (h.pair g hg)
  rw [e,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ⟨y,h.sub g hg (by simp [e]),n.symm,e⟩
  exact ⟨x,h.sub g hg (by simp [e]),n,e.trans (pair_comm _ _)⟩

omit [Fintype F] [DecidableEq F] in
lemma OuterLink.separate (h : OuterLink a l b) {f g : F} (hf : f ∈ a) (hg : g ∈ a)
    (n : g ≠ f) {i j : V} (e : l f = {i,j}) (hi : i ∈ l g) : j ∉ l g := by
  intro hj
  apply n
  exact h.inj hg hf (eq_of_subset_of_card_le
    (by rw [e]; exact insert_subset hi (singleton_subset_iff.mpr hj))
    (by rw [h.pair g hg, h.pair f hf])).symm

def linkSide (a : Finset F) (l : F → Finset V) (f : F) (i : V) :=
  (a.erase f).filter fun g => i ∈ l g

def linkArms (a : Finset F) (l : F → Finset V) (f : F) (i j : V) :=
  linkSide a l f i ∪ linkSide a l f j

omit [Fintype F] in
lemma OuterLink.arms (h : OuterLink a l b) {f : F} (hf : f ∈ a)
    {i j : V} (e : l f = {i,j}) (u : linkCycles a l b) :
    ∑ g ∈ linkArms a l f i j, u.val g = -2 * u.val f := by
  have t (k : V) (hk : k ∈ l f) : ∑ g ∈ linkSide a l f k, u.val g = -u.val f := by
    have d := u.property.2 k (h.sub f hf hk)
    have r : linkSide a l f k = (a.filter fun g => k ∈ l g).erase f := by
      ext g
      simp [linkSide, and_assoc]
    rw [r]
    exact eq_neg_of_add_eq_zero_left
      ((sum_erase_add _ u.val (mem_filter.mpr ⟨hf,hk⟩)).trans d)
  have z : Disjoint (linkSide a l f i) (linkSide a l f j) := by
    refine disjoint_left.mpr fun g m n => ?_
    obtain ⟨hg,hi⟩ := mem_filter.mp m
    exact h.separate hf (mem_erase.mp hg).2 (mem_erase.mp hg).1 e hi (mem_filter.mp n).2
  rw [linkArms, sum_union z, t i (by simp [e]), t j (by simp [e])]
  ring

omit [Fintype F] in
lemma OuterLink.side_bound (h : OuterLink a l b) {f : F} (hf : f ∈ a)
    {i j : V} (e : l f = {i,j}) {v : V → ℚ} (hv : ∀ g ∈ a, ∑ k ∈ l g, v k = 0) :
    (linkSide a l f i).card ≤ ((b \ l f).filter fun k => v k = -v i).card := by
  have r : Set.InjOn l ↑(linkSide a l f i) :=
    h.inj.mono fun _ m => (mem_erase.mp (mem_filter.mp m).1).2
  rw [← card_image_iff.mpr r]
  apply le_trans _ (card_image_le (f := fun k => ({i,k} : Finset V)))
  refine card_le_card ?_
  intro s hs
  obtain ⟨g,m,rfl⟩ := mem_image.mp hs
  obtain ⟨t,hi⟩ := mem_filter.mp m
  obtain ⟨n,hg⟩ := mem_erase.mp t
  obtain ⟨k,hk,ki,gk⟩ := h.ends hg hi
  have kj : k ≠ j := by
    rintro rfl
    exact h.separate hf hg n e hi (by simp [gk])
  have z : v i + v k = 0 := by simpa [gk,ki.symm] using hv g hg
  exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk, by simp [e,ki,kj]⟩,
    eq_neg_of_add_eq_zero_right z⟩,gk.symm⟩

omit [Fintype F] [DecidableEq F] [DecidableEq V] in
lemma link_tangent (u : F → ℚ) (s : Finset F) (t : ℚ) :
    2*t*(∑ g ∈ s, u g) - (s.card : ℚ)*t^2 ≤ ∑ g ∈ s, u g ^ 2 := by
  have h := sum_le_sum (s := s) (f := fun g => 2*t*u g - t^2)
    (g := fun g => u g ^ 2) fun g _ => by nlinarith only [sq_nonneg (u g - t)]
  rwa [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h

omit [DecidableEq V] in
lemma link_energy_bound (H : Submodule ℚ (F → ℚ)) {s x : Finset F} {f : F}
    (hf : f ∈ s) (sub : x ⊆ s.erase f)
    (hs : ∑ g ∈ s, (faceColumn H f).val g = 0)
    (hx : ∑ g ∈ x, (faceColumn H f).val g = -2 * faceMass H f) (t d : ℚ) :
    faceMass H f ^ 2 + 2*t*(-2 * faceMass H f) + 2*d*faceMass H f -
      ((s.card : ℚ)-1)*d^2 - (x.card : ℚ)*(t^2-d^2) ≤ faceMass H f := by
  let u := (faceColumn H f).val
  let y := s.erase f \ x
  have p : u f = faceMass H f := rfl
  have sy : ∑ g ∈ y, u g = faceMass H f := by
    have r := sum_sdiff (f := u) sub
    rw [← sum_erase_add _ _ hf] at hs
    change ∑ g ∈ x, u g = _ at hx
    change ∑ g ∈ s.erase f, u g + u f = 0 at hs
    unfold y
    linarith only [r,hs,p,hx]
  have cy : (y.card : ℚ) = s.card - (1 : ℚ) - x.card := by
    unfold y
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub), card_erase_of_mem hf,
      Nat.cast_sub (card_pos.mpr ⟨f,hf⟩), Nat.cast_one]
  have e : ∑ g ∈ s, u g ^ 2 ≤ faceMass H f :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => sq_nonneg _).trans_eq
      (faceMass_energy H f)
  rw [← sum_erase_add _ _ hf, ← sum_sdiff sub, p] at e
  have l := link_tangent u x t
  have r := link_tangent u y d
  change ∑ g ∈ x, u g = _ at hx
  rw [hx] at l
  rw [sy,cy] at r
  change (∑ g ∈ y, u g ^ 2) + _ + _ ≤ _ at e
  linarith only [e,l,r]

omit [Fintype F] in
lemma linkArms_subset {f : F} {i j : V} :
    linkArms a l f i j ⊆ a.erase f :=
  union_subset (filter_subset _ _) (filter_subset _ _)

lemma OuterLink.mass (h : OuterLink a l b) (small : a.card ≤ 16) {f : F} (hf : f ∈ a) :
    faceMass (linkCycles a l b) f ≤ 5/8 := by
  obtain ⟨i,j,_,e⟩ := card_eq_two.mp (h.pair f hf)
  let H := linkCycles a l b
  let p := faceMass H f
  have r := link_energy_bound H hf (linkArms_subset (l := l) (i := i) (j := j))
    (h.total (faceColumn H f)) (h.arms hf e (faceColumn H f)) (-p/5) (p/5)
  have c : (a.card : ℚ) ≤ 16 := by exact_mod_cast small
  change p ≤ 5/8
  unfold p at *
  nlinarith only [r, mul_le_mul_of_nonneg_right c (sq_nonneg (faceMass H f)),
    sq_nonneg (faceMass H f - 5/8)]

def silentEdges (a : Finset F) (l : F → Finset V) (v : V → ℚ) :=
  a.filter fun g => ∀ k ∈ l g, v k = 0

omit [Fintype F] [DecidableEq F] in
lemma OuterLink.silent (h : OuterLink a l b) {v : V → ℚ}
    (hv : ∀ g ∈ a, ∑ k ∈ l g, v k = 0) {g : F} (hg : g ∈ a) {i : V}
    (hi : i ∈ l g) (zi : v i = 0) : g ∈ silentEdges a l v := by
  obtain ⟨k,_,ki,e⟩ := h.ends hg hi
  have zk : v k = 0 := by simpa [e,ki.symm,zi] using hv g hg
  exact mem_filter.mpr ⟨hg,by simp [e,zi,zk]⟩

omit [Fintype F] [DecidableEq F] in
lemma OuterLink.silent_total (h : OuterLink a l b) {v : V → ℚ}
    (hv : ∀ g ∈ a, ∑ k ∈ l g, v k = 0) (u : linkCycles a l b) :
    ∑ g ∈ silentEdges a l v, u.val g = 0 := by
  let w (k : V) : ℚ := if v k = 0 then 1 else 0
  have e (g : F) (hg : g ∈ a) :
      (∑ k ∈ l g, w k) * u.val g = if (∀ k ∈ l g, v k = 0) then 2 * u.val g else 0 := by
    split
    next t =>
      have z : ∑ k ∈ l g, w k = ∑ _k ∈ l g, (1 : ℚ) :=
        sum_congr rfl fun k hk => ite_eq_left (t k hk)
      simp [z,h.pair g hg]
    next t =>
      have z : ∑ k ∈ l g, w k = 0 :=
        sum_eq_zero fun k hk => ite_eq_right fun a => t (mem_filter.mp (h.silent hv hg hk a)).2
      rw [z,zero_mul]
  have r := h.swap u w
  rw [sum_congr rfl e, ← sum_filter, ← mul_sum] at r
  exact (mul_eq_zero.mp r).resolve_left (by norm_num)

omit [Fintype F] [DecidableEq F] in
lemma OuterLink.silent_size (h : OuterLink a l b) {v : V → ℚ}
    (hv : ∀ g ∈ a, ∑ k ∈ l g, v k = 0) {k : V} (hk : k ∈ b) (vk : v k ≠ 0)
    {f : F} (hf : f ∈ a) (z : ∀ i ∈ l f, v i = 0) :
    (silentEdges a l v).card < a.card ∧ ((b \ l f).filter fun i => v i = 0).card ≤ 4 := by
  obtain ⟨g,hg,kg⟩ := h.cover k hk
  have nc : ∀ i ∈ l g, v i ≠ 0 := fun i hi e =>
    vk ((mem_filter.mp (h.silent hv hg hi e)).2 k kg)
  constructor
  · apply card_lt_card
    exact ⟨filter_subset _ _,fun sub => vk ((mem_filter.mp (sub hg)).2 k kg)⟩
  have sub : l g ⊆ b \ l f :=
    fun i hi => mem_sdiff.mpr ⟨h.sub g hg hi,fun m => nc i hi (z i m)⟩
  have u : ((b \ l f).filter fun i => v i = 0) ⊆ (b \ l f) \ l g := by
    intro i hi
    obtain ⟨hi,zi⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hi,fun m => nc i m zi⟩
  refine (card_le_card u).trans ?_
  rw [card_sdiff_of_subset sub, card_sdiff_of_subset (h.sub f hf), h.pair g hg, h.pair f hf, h.size]

theorem OuterLink.dependent_mass (h : OuterLink a l b) (small : a.card ≤ 16) {v : V → ℚ}
    (hv : ∀ g ∈ a, ∑ k ∈ l g, v k = 0) {k : V} (hk : k ∈ b) (vk : v k ≠ 0)
    {f : F} (hf : f ∈ a) : faceMass (linkCycles a l b) f ≤ 3/5 := by
  obtain ⟨i,j,n,e⟩ := card_eq_two.mp (h.pair f hf)
  let H := linkCycles a l b
  let p := faceMass H f
  let x := linkArms a l f i j
  have ax : x.card ≤ ((b \ l f).filter fun k => v k = -v i).card +
      ((b \ l f).filter fun k => v k = -v j).card :=
    (card_union_le _ _).trans (Nat.add_le_add (h.side_bound hf e hv)
      (h.side_bound hf (e.trans (pair_comm _ _)) hv))
  have ij : v i + v j = 0 := by simpa [e,n] using hv f hf
  by_cases zi : v i = 0
  · have zj : v j = 0 := by linarith
    have z : ∀ k ∈ l f, v k = 0 := by simp [e,zi,zj]
    obtain ⟨sa,bz⟩ := h.silent_size hv hk vk hf z
    have ca : (x.card : ℚ) ≤ 8 := by
      rw [zi,zj,neg_zero] at ax
      exact_mod_cast (show x.card ≤ 8 by omega)
    have cs : ((silentEdges a l v).card : ℚ) ≤ 15 := by
      exact_mod_cast (show (silentEdges a l v).card ≤ 15 by omega)
    have sub : x ⊆ (silentEdges a l v).erase f := by
      intro g hg
      obtain ⟨ng,mg⟩ := mem_erase.mp (linkArms_subset hg)
      refine mem_erase.mpr ⟨ng,?_⟩
      rcases mem_union.mp hg with a | a
      · exact h.silent hv mg (mem_filter.mp a).2 zi
      exact h.silent hv mg (mem_filter.mp a).2 zj
    have r := link_energy_bound H (mem_filter.mpr ⟨hf,z⟩) sub
      (h.silent_total hv (faceColumn H f)) (h.arms hf e (faceColumn H f)) (-p/4) (p/6)
    change p ≤ 3/5
    unfold silentEdges at cs
    unfold p at *
    nlinarith only [r, mul_le_mul_of_nonneg_right ca (sq_nonneg (faceMass H f)),
      mul_le_mul_of_nonneg_right cs (sq_nonneg (faceMass H f)),sq_nonneg (faceMass H f - 3/5)]
  have ds : Disjoint ((b \ l f).filter fun k => v k = -v i)
      ((b \ l f).filter fun k => v k = -v j) := by
    refine disjoint_left.mpr fun k a c => zi ?_
    linarith [(mem_filter.mp a).2, (mem_filter.mp c).2]
  rw [← card_union_of_disjoint ds] at ax
  have ca : (x.card : ℚ) ≤ 6 := by
    have t := ax.trans (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))
    rw [card_sdiff_of_subset (h.sub f hf), h.size, h.pair f hf] at t
    exact_mod_cast (show x.card ≤ 6 from t)
  have r := link_energy_bound H hf (linkArms_subset (l := l) (i := i) (j := j))
    (h.total (faceColumn H f)) (h.arms hf e (faceColumn H f)) (-p/3) 0
  change p ≤ 3/5
  unfold x at ca
  unfold p at *
  nlinarith only [r, mul_le_mul_of_nonneg_right ca (sq_nonneg (faceMass H f)),
    sq_nonneg (faceMass H f - 3/5)]

lemma link_charge_bound (a : Finset F) (s : F → ℕ) (H : Submodule ℚ (F → ℚ))
    (trace : ∑ f ∈ a, faceMass H f = (finrank ℚ H : ℚ))
    (sz : ∀ f ∈ a, s f = 3 ∨ s f = 4) (u α β : ℚ)
    (bound : ∀ f ∈ a, faceMass H f ≤ u)
    (sq : ∀ c : ℚ, 0 ≤ c → c ≤ u → cornerCharge 4 c ≤ α*c)
    (tri : ∀ c : ℚ, 0 ≤ c → c ≤ u → cornerCharge 3 c ≤ α*c + β) :
    ∑ f ∈ a, cornerCharge (s f) (faceMass H f) ≤
      α * (finrank ℚ H : ℚ) + ((a.filter (fun f => s f = 3)).card : ℚ)*β := by
  calc
    _ ≤ ∑ f ∈ a, (α * faceMass H f + if s f = 3 then β else 0) := by
      refine sum_le_sum fun f hf => ?_
      rcases sz f hf with t | t
      · simpa [t] using tri _ (faceMass_nonneg H f) (bound f hf)
      simpa [t] using sq _ (faceMass_nonneg H f) (bound f hf)
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, trace, ← sum_filter, sum_const, nsmul_eq_mul]

theorem OuterLink.charge (h : OuterLink a l b) (s : F → ℕ) (sz : ∀ f ∈ a, s f = 3 ∨ s f = 4)
    (small : a.card ≤ 16) (cnt : a.card + 2 * (a.filter fun f => s f = 3).card ≤ 18) :
    ∑ f ∈ a, cornerCharge (s f) (faceMass (linkCycles a l b) f) ≤ 5/3 := by
  let H := linkCycles a l b
  let t := (a.filter fun f => s f = 3).card
  by_cases d : ∀ v : V → ℚ, (∀ g ∈ a, ∑ i ∈ l g, v i = 0) → ∀ i ∈ b, v i = 0
  · have r : finrank ℚ H + 8 ≤ a.card := h.rank d
    refine le_trans (link_charge_bound a s H linkCycles_trace sz (5/8) (2/11) (1/14)
      (fun _ hf => h.mass small hf) ?_ ?_) ?_
    · intro c hc hu
      unfold cornerCharge
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    · intro c hc hu
      unfold cornerCharge
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    change 2 / 11 * (finrank ℚ H : ℚ) + (t : ℚ) * (1/14) ≤ 5/3
    have u : (finrank ℚ H : ℚ) ≤ 8 := by exact_mod_cast (show finrank ℚ H ≤ 8 by omega)
    have w : (finrank ℚ H : ℚ) + 2*t ≤ 10 := by
      exact_mod_cast (show finrank ℚ H + 2*t ≤ 10 by unfold t; omega)
    linarith
  push Not at d
  obtain ⟨v,hv,k,hk,vk⟩ := d
  have bound : ∀ f ∈ a, faceMass H f ≤ 3/5 := fun _ hf => h.dependent_mass small hv hk vk hf
  have r := sum_le_sum bound
  rw [linkCycles_trace, sum_const, nsmul_eq_mul] at r
  have w : 5 * finrank ℚ H ≤ a.card * 3 := by
    exact_mod_cast (show 5 * (finrank ℚ H : ℚ) ≤ (a.card : ℚ) * 3 by linarith)
  refine le_trans (link_charge_bound a s H linkCycles_trace sz (3/5) (5/28) (5/84)
    bound ?_ ?_) ?_
  · intro c hc hu
    unfold cornerCharge
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · intro c hc hu
    unfold cornerCharge
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  change 5 / 28 * (finrank ℚ H : ℚ) + (t : ℚ) * (5/84) ≤ 5/3
  have u : (finrank ℚ H : ℚ) ≤ 9 := by exact_mod_cast (show finrank ℚ H ≤ 9 by omega)
  have v : (finrank ℚ H : ℚ) + t ≤ 10 := by
    exact_mod_cast (show finrank ℚ H + t ≤ 10 by unfold t; omega)
  linarith

end Conway99.Correspondence
