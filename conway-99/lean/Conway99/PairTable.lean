module

public import Conway99.GraphConversion
public import Conway99.Involutions
public import Conway99.RationalProjector

@[expose] public section
set_option autoImplicit false

namespace Conway99.PairTable

open Finset Matrix

variable {V I : Type*} [Fintype V] [DecidableEq V]

structure Table (V I : Type*) [Fintype V] where
  color : V × V → V × V → I
  onto : ∀ i, ∃ p q, color p q = i
  mul : (I → ℚ) → (I → ℚ) → I → ℚ
  entry : ∀ a b p q, mul a b (color p q) = ∑ r, a (color p r) * b (color r q)
  tr : (I → ℚ) → I → ℚ
  transpose : ∀ a p q, tr a (color p q) = a (color q p)

variable (T : Table V I)

def Cylinders : Prop :=
  (∃ f : I → ℚ, ∀ p q, f (T.color p q) = if p.1 = q.1 then 1 else 0) ∧
  (∃ s : I → ℚ, ∀ p q, s (T.color p q) = if p.swap = q then 1 else 0)

def Preserves (e : Equiv.Perm I) : Prop :=
  ∀ a b i, T.mul (a ∘ e) (b ∘ e) i = T.mul a b (e i)

def Invariant (G : _root_.SimpleGraph I) : Prop :=
  ∀ e : Equiv.Perm I, Preserves T e → ∀ i j, G.Adj (e i) (e j) ↔ G.Adj i j

variable [Fintype I] [DecidableEq I]

def Diagonal (d e : I) (k : ℕ) : Prop :=
  (∀ p q, T.color p q = d ↔ p = q ∧ p.1 = p.2) ∧
  (∀ p q, T.color p q = e → q.1 = q.2) ∧
  (∀ p, (∑ q, if T.color p q = e then (1 : ℚ) else 0) =
    if p.1 = p.2 then (k : ℚ) else 0)

inductive Generated : ((I → ℚ) → I → ℚ) → Prop
  | id : Generated id
  | left (a : I → ℚ) : Generated (T.mul a)
  | right (b : I → ℚ) : Generated (fun z => T.mul z b)
  | transpose : Generated T.tr
  | add {A B} : Generated A → Generated B → Generated (fun z => A z + B z)
  | scale (c : ℚ) {A} : Generated A → Generated (fun z => c • A z)
  | comp {A B} : Generated A → Generated B → Generated (A ∘ B)

def InvarianceTarget : Prop :=
  ∀ G : _root_.SimpleGraph I, ∀ [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ¬ Invariant T G

def MultiplicationTarget : Prop :=
  ∀ G : _root_.SimpleGraph I, ∀ [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ¬ Generated T (G.adjMatrix ℚ).mulVec

def DirectBridge : Prop :=
  ((Nontrivial V → Cylinders T → InvarianceTarget T) ∧
   (Nonempty V → ∀ d e : I, ∀ k : ℕ, d ≠ e → k ≠ 1 → Diagonal T d e k →
      MultiplicationTarget T))

omit [Fintype I] [DecidableEq I] in
private theorem swap_color (s : I → ℚ)
    (hs : ∀ p q, s (T.color p q) = if p.swap = q then 1 else 0)
    (f : I → ℚ) (p q : V × V) :
    T.mul s (T.mul f s) (T.color p q) = f (T.color p.swap q.swap) := by
  rw [T.entry, Fintype.sum_eq_single p.swap]
  · rw [hs, ite_eq_left rfl, one_mul, T.entry, Fintype.sum_eq_single q.swap]
    · simp [hs]
    · intro r hr
      have h : r.swap ≠ q := fun he => hr (by simpa using congrArg Prod.swap he)
      simp [hs, h]
  · intro r hr
    simp [hs, Ne.symm hr]

omit [Fintype I] in
theorem reversal (hc : Cylinders T) :
    ∃ e : Equiv.Perm I, Preserves T e ∧ Function.Involutive e ∧
      ∀ p q, e (T.color p q) = T.color p.swap q.swap := by
  obtain ⟨s, hs⟩ := hc.2
  choose p q hp using T.onto
  let flip := fun i => T.color (p i).swap (q i).swap
  have act (u v : V × V) : flip (T.color u v) = T.color u.swap v.swap := by
    let f : I → ℚ := fun i => if i = T.color u.swap v.swap then 1 else 0
    have h := swap_color T s hs f (p (T.color u v)) (q (T.color u v))
    rw [hp, swap_color T s hs] at h
    change f (T.color u.swap v.swap) = f (flip (T.color u v)) at h
    by_contra hn
    simp [f, hn] at h
  have hinv : Function.Involutive flip := by
    intro i
    obtain ⟨u,v,rfl⟩ := T.onto i
    simp only [act, Prod.swap_swap]
  let e : Equiv.Perm I := ⟨flip,flip,hinv,hinv⟩
  refine ⟨e, ?_, hinv, act⟩
  intro a b i
  obtain ⟨u,v,rfl⟩ := T.onto i
  change T.mul (a ∘ flip) (b ∘ flip) (T.color u v) = T.mul a b (flip (T.color u v))
  rw [T.entry, act, T.entry]
  simp only [Function.comp_apply, act]
  exact Equiv.sum_comp (Equiv.prodComm V V)
    (fun r => a (T.color u.swap r) * b (T.color r v.swap))

theorem no_invariant [Nontrivial V] (hc : Cylinders T) : InvarianceTarget T := by
  intro G inst hG h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨e, he, hinv, act⟩ := reversal T hc
  obtain ⟨f, hf⟩ := hc.1
  let σ : SimpleGraph.Aut (SimpleGraph.ofMathlib G) :=
    { toEquiv := e, map_rel_iff' := fun {i j} => h e he i j }
  have hord : orderOf σ = 2 := by
    apply orderOf_eq_prime
    · refine SimpleGraph.Iso.ext fun i => ?_
      rw [pow_two, SimpleGraph.Aut.mul_apply, SimpleGraph.Aut.one_apply]
      exact hinv i
    · intro h1
      have hmove : e (T.color (x,x) (x,y)) = T.color (x,x) (x,y) := by
        change σ _ = _
        rw [h1]
        rfl
      rw [act] at hmove
      have hne := congrArg f hmove
      simp [hf, hxy] at hne
  have hcard := (involution_fixed_structure (isConway99_ofMathlib G hG) σ hord).1
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hcard
  have fix (y : V) : T.color (x,x) (y,y) = i := by
    have hm : T.color (x,x) (y,y) ∈ fixedFinset σ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, act (x,x) (y,y)⟩
    rwa [hi, Finset.mem_singleton] at hm
  have hne := congrArg f ((fix x).trans (fix y).symm)
  simp [hf, hxy] at hne

section Ideal

omit [Fintype I] [DecidableEq I]

def mat (z : I → ℚ) : Matrix (V × V) (V × V) ℚ :=
  Matrix.of fun p q => z (T.color p q)

omit [DecidableEq V] in
private theorem mat_mul (a b : I → ℚ) :
    mat T (T.mul a b) = mat T a * mat T b :=
  Matrix.ext fun p q => T.entry a b p q

omit [DecidableEq V] in
private theorem mat_tr (a : I → ℚ) : mat T (T.tr a) = (mat T a)ᵀ :=
  Matrix.ext fun p q => T.transpose a p q

def kernel : Submodule ℚ (I → ℚ) where
  carrier := {z | ∀ a b, TriangleForest.onesMatrix (V × V) * (mat T a * (mat T z * (mat T b * TriangleForest.onesMatrix (V × V)))) = 0}
  zero_mem' := by
    intro a b
    change TriangleForest.onesMatrix (V × V) * (mat T a * ((0 : Matrix (V × V) (V × V) ℚ) *
      (mat T b * TriangleForest.onesMatrix (V × V)))) = 0
    simp
  add_mem' := by
    intro x y hx hy a b
    have hh : mat T (x + y) = mat T x + mat T y := rfl
    simp only [hh, Matrix.add_mul, Matrix.mul_add, hx a b, hy a b, add_zero]
  smul_mem' := by
    intro c x hx a b
    have hh : mat T (c • x) = c • mat T x := rfl
    simp only [hh, Matrix.smul_mul, Matrix.mul_smul, hx a b, smul_zero]

theorem preserves_kernel {A : (I → ℚ) → I → ℚ} (h : Generated T A) :
    ∀ z ∈ kernel T, A z ∈ kernel T := by
  induction h with
  | id => exact fun _ hz => hz
  | left c =>
    intro z hz a b
    rw [mat_mul, Matrix.mul_assoc (mat T c)]
    have hh := hz (T.mul a c) b
    rwa [mat_mul, Matrix.mul_assoc (mat T a)] at hh
  | right c =>
    intro z hz a b
    have hh := hz a (T.mul c b)
    rw [mat_mul, Matrix.mul_assoc (mat T c)] at hh
    rwa [mat_mul, Matrix.mul_assoc (mat T z)]
  | transpose =>
    intro z hz a b
    have hh := hz (T.tr b) (T.tr a)
    apply Matrix.transpose_eq_zero.mp
    simp only [Matrix.transpose_mul, mat_tr, Matrix.transpose_transpose,
      TriangleForest.onesMatrix_transpose, Matrix.mul_assoc]
    simpa only [mat_tr, Matrix.mul_assoc] using hh
  | add _ _ hA hB => exact fun z hz => (kernel T).add_mem (hA z hz) (hB z hz)
  | scale c _ hA => exact fun z hz => (kernel T).smul_mem c (hA z hz)
  | comp _ _ hA hB => exact fun z hz => hA _ (hB z hz)

private theorem excludes_constant [Nonempty V] {c : ℚ} (hc : c ≠ 0) :
    (fun _ : I => c) ∉ kernel T := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty V›
  have hh := congrArg (fun M : Matrix (V × V) (V × V) ℚ => M (x,x) (x,x))
    (h (fun _ => 1) (fun _ => 1))
  simp [mat, TriangleForest.onesMatrix, Matrix.mul_apply, hc, Fintype.card_ne_zero] at hh

end Ideal

def difference (d e : I) (k : ℕ) : I → ℚ :=
  fun i => (if i = e then 1 else 0) - (k : ℚ) * (if i = d then 1 else 0)

omit [Fintype I] in
theorem difference_mem {d e : I} {k : ℕ} (h : Diagonal T d e k) :
    difference d e k ∈ kernel T := by
  obtain ⟨hd, he, hk⟩ := h
  have zero (p : V × V) : ∑ q, difference d e k (T.color p q) = 0 := by
    simp only [difference, Finset.sum_sub_distrib, hk, hd, ← Finset.mul_sum]
    by_cases hp : p.1 = p.2 <;> simp [hp]
  intro a b
  let J := TriangleForest.onesMatrix (V × V)
  have hz : mat T (difference d e k) * (mat T b * J) = 0 := by
    ext p r
    rw [Matrix.mul_apply, Matrix.zero_apply]
    let c := T.mul b (fun _ => 1) d
    calc
      _ = ∑ q, difference d e k (T.color p q) * c := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases hq : q.1 = q.2
        · have hv : (mat T b * J) q r = c := by
            dsimp only [c]
            rw [← (hd q q).mpr ⟨rfl,hq⟩, T.entry]
            rfl
          rw [hv]
          rfl
        · have hne : T.color p q ≠ e := fun hu => hq (he _ _ hu)
          have hnd : T.color p q ≠ d := fun hu => hq (by
            obtain ⟨rfl, hp⟩ := (hd _ _).mp hu
            exact hp)
          simp [mat, difference, hne, hnd]
      _ = 0 := by rw [← Finset.sum_mul, zero, zero_mul]
  change J * (mat T a * (mat T (difference d e k) * (mat T b * J))) = 0
  rw [hz, Matrix.mul_zero, Matrix.mul_zero]

theorem no_products [Nonempty V] {d e : I} {k : ℕ} (hk : k ≠ 1)
    (h : Diagonal T d e k) : MultiplicationTarget T := by
  intro G inst hG hA
  let z := difference d e k
  have hz : z ∈ kernel T := difference_mem T h
  have hzA := preserves_kernel T hA z hz
  have hzAA := preserves_kernel T hA _ hzA
  rw [Matrix.mulVec_mulVec, TriangleForest.adjMatrix_sq_rat hG,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hzAA
  have hx := (kernel T).sub_mem hzAA ((kernel T).sub_mem ((kernel T).smul_mem (12 : ℚ) hz) hzA)
  rw [add_sub_cancel_left] at hx
  have hv : (TriangleForest.onesMatrix I).mulVec z = fun _ => 1 - (k : ℚ) := by
    ext i
    simp [Matrix.mulVec, dotProduct, TriangleForest.onesMatrix, z, difference,
      Finset.sum_sub_distrib]
  rw [hv] at hx
  have hn : (k : ℚ) ≠ 1 := by exact_mod_cast hk
  exact excludes_constant T (c := 2 * (1 - (k : ℚ)))
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hn))) hx

theorem direct_bridge : DirectBridge T :=
  ⟨fun _ hc => no_invariant T hc, fun _ _ _ _ _ hk h => no_products T hk h⟩

section Masks

omit [DecidableEq V]

def mask (i : I) (z : I → ℚ) (j : I) : ℚ := if j = i then z i else 0

def sandwich (j : I) (z : I → ℚ) : I → ℚ :=
  T.mul (fun _ => 1) (T.mul (mask j z) (fun _ => 1))

def unitMap (i j : I) (z : I → ℚ) : I → ℚ :=
  (sandwich T j (fun _ => 1) j)⁻¹ • mask i (sandwich T j z)

def encode (A : Matrix I I ℚ) (z : I → ℚ) : I → ℚ :=
  ∑ i, ∑ j, A i j • unitMap T i j z

def MaskTarget : Prop :=
  ∀ A : Matrix I I ℚ, encode T A = A.mulVec

omit [Fintype I] in
private theorem sandwich_apply (j : I) (z : I → ℚ) (i : I) :
    sandwich T j z i =
      ∑ p, ∑ q, if T.color p q = j then z j else 0 := by
  obtain ⟨p,q,rfl⟩ := T.onto i
  simp only [sandwich, T.entry, mask, mul_one, one_mul]

omit [Fintype I] in
theorem unit_apply (i j : I) (z : I → ℚ) (l : I) :
    unitMap T i j z l = if l = i then z j else 0 := by
  have hn : 0 < sandwich T j (fun _ => 1) j := by
    rw [sandwich_apply]
    obtain ⟨p,q,h⟩ := T.onto j
    refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num)
      ⟨p, mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun _ _ => by split <;> norm_num)
      ⟨q, mem_univ _, by simp [h]⟩
  have he : sandwich T j z i = sandwich T j (fun _ => 1) j * z j := by
    simp only [sandwich_apply, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  by_cases hl : l = i
  · simp only [unitMap, Pi.smul_apply, smul_eq_mul, mask, hl, ite_true, he,
      inv_mul_cancel_left₀ hn.ne']
  · simp [unitMap, mask, hl]

theorem masks_universal : MaskTarget T := by
  intro A
  funext z l
  simp [encode, Finset.sum_apply, unit_apply, mul_ite, Matrix.mulVec, dotProduct]

end Masks

end Conway99.PairTable
