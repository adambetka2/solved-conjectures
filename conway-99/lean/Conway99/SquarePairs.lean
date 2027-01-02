module

public import Conway99.FaceTips
public import Conway99.SquareTips

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v c d e f k r s t : V}

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "T" => contact G
local notation "Z" => doubleMove G
local notation "ℓ" => loads V
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

def evenMove (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) :=
  (25/2 : ℚ) • LinearMap.id - (1/2 : ℚ) • shift G - sandwich G

def evenPair (x y : V) : Matrix V V ℚ := Matrix.single x y 1 + Matrix.single y x 1

def evenKernel (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y c e : V) : ℚ :=
  entryPair (evenPair x y) (evenMove G (evenPair c e))

def evenSign (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) :=
  signProjection G ∘ₗ evenMove G ∘ₗ signProjection G

lemma even_congr {F H : V → V → V → V → ℚ}
    (t : ∀ x u y v, circuit G x u y v → F x u y v = H x u y v) : aroundSum G F = aroundSum G H :=
  le_antisymm (around_mono fun x u y v w => (t x u y v w).le)
    (around_mono fun x u y v w => (t x u y v w).ge)

lemma even_comm (F : V → V → V → V → V → V → V → V → ℚ) :
    aroundSum G (fun x u y v => aroundSum G (F x u y v)) =
      aroundSum G (fun c d e f => aroundSum G (fun x u y v => F x u y v c d e f)) := by
  simp only [around_walks]
  exact sum_comm

lemma even_move_apply (Y : Matrix V V ℚ) : evenMove G Y =
    (12 : ℚ) • Y - (1/2 : ℚ) • (A * Y + Y * A) - A * Y * A := by
  change (25/2 : ℚ) • Y - (1/2 : ℚ) • (A * Y + Y * A + Y) - sandwich G Y = _
  rw [sandwich_apply]
  module

lemma even_move_pair (p : X.IsSymm) (q : Y.IsSymm) :
    entryPair X (evenMove G Y) = entryPair Y (evenMove G X) := by
  have a : entryPair X (shift G Y) = entryPair Y (shift G X) := by
    rw [entry_trace p,← shift_pairing,entry_trace q,trace_mul_comm]
  have b : entryPair X (sandwich G Y) = entryPair Y (sandwich G X) := by
    rw [entry_comm Y,dual_pair,sandwich_dual]
  change entryPair X ((25/2 : ℚ) • Y - (1/2 : ℚ) • shift G Y - sandwich G Y) =
    entryPair Y ((25/2 : ℚ) • X - (1/2 : ℚ) • shift G X - sandwich G X)
  simp only [entry_sub_right,entry_smul_right,a,b,entry_comm X Y]

omit [Fintype V] in
lemma even_pair_symm (x y : V) : (evenPair x y).IsSymm := by
  unfold Matrix.IsSymm evenPair
  rw [transpose_add,transpose_single,transpose_single,add_comm]

omit [Fintype V] in
lemma even_square_split (x u y v : V) : squareMark x u y v = evenPair x y + evenPair u v := by
  unfold squareMark evenPair
  abel

lemma even_kernel_symm (x y c e : V) : evenKernel G x y c e = evenKernel G c e x y :=
  even_move_pair (even_pair_symm x y) (even_pair_symm c e)

def evenDouble (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (F : V → V → V → V → V → V → V → V → ℚ) : ℚ :=
  aroundSum G (fun x u y v => aroundSum G (F x u y v))

lemma even_double_add (F H : V → V → V → V → V → V → V → V → ℚ) :
    evenDouble G (fun x u y v c d e f => F x u y v c d e f + H x u y v c d e f) =
      evenDouble G F + evenDouble G H := by
  unfold evenDouble
  rw [← around_add]
  exact even_congr fun x u y v _ => around_add _ _

lemma even_double_scale (k : ℚ) (F : V → V → V → V → V → V → V → V → ℚ) :
    evenDouble G (fun x u y v c d e f => k * F x u y v c d e f) = k * evenDouble G F := by
  unfold evenDouble
  rw [← around_scale]
  exact even_congr fun x u y v _ => around_scale _ _

lemma even_double_congr {F H : V → V → V → V → V → V → V → V → ℚ}
    (t : ∀ x u y v c d e f, circuit G x u y v → circuit G c d e f →
      F x u y v c d e f = H x u y v c d e f) : evenDouble G F = evenDouble G H :=
  even_congr fun x u y v w => even_congr fun c d e f l => t x u y v c d e f w l

lemma even_polar (K : V → V → V → V → ℚ) (s : ∀ x y c e, K x y c e = K c e x y) :
    evenDouble G (fun x u y v c d e f => (K x y c e + K x y d f + K u v c e + K u v d f) ^ 2) =
    evenDouble G (fun x u y v c d e f => (K x y c e - K x y d f - K u v c e + K u v d f) ^ 2) +
      16 * evenDouble G (fun x _ y _ c d e f => K x y c e * K x y d f) := by
  have r1 : evenDouble G (fun _ u _ v c d e f => K u v c e * K u v d f) =
      evenDouble G (fun x _ y _ c d e f => K x y c e * K x y d f) :=
    around_rot (G := G) fun x u y v => aroundSum G fun c d e f => K x y c e * K x y d f
  have r2 : evenDouble G (fun x u y v c _ e _ => K x y c e * K u v c e) =
      evenDouble G (fun x _ y _ c d e f => K x y c e * K x y d f) := by
    unfold evenDouble
    rw [even_comm]
    exact even_congr fun x u y v _ => even_congr fun c d e f _ => by rw [s c e x y,s d f x y]
  have r3 : evenDouble G (fun x u y v _ d _ f => K x y d f * K u v d f) =
      evenDouble G (fun x u y v c _ e _ => K x y c e * K u v c e) :=
    even_congr fun x u y v _ => around_rot (G := G) fun c d e f => K x y c e * K u v c e
  have t : evenDouble G (fun x u y v c d e f =>
      (K x y c e + K x y d f + K u v c e + K u v d f) ^ 2) = evenDouble G (fun x u y v c d e f =>
      (((K x y c e - K x y d f - K u v c e + K u v d f) ^ 2 + 4 * (K x y c e * K x y d f)) +
        4 * (K x y c e * K u v c e)) + (4 * (K x y d f * K u v d f) +
          4 * (K u v c e * K u v d f))) :=
    even_double_congr fun x u y v c d e f _ _ => by ring
  rw [t,even_double_add,even_double_add,even_double_add,even_double_add,
    even_double_scale 4 fun x _ y _ c d e f => K x y c e * K x y d f,
    even_double_scale 4 fun x u y v c _ e _ => K x y c e * K u v c e,
    even_double_scale 4 fun x u y v _ d _ f => K x y d f * K u v d f,
    even_double_scale 4 fun _ u _ v c d e f => K u v c e * K u v d f,r1,r3,r2]
  ring

lemma even_double_far (h : G.IsSRGWith 99 14 1 2) (g : V → V → V → V → ℚ)
    (m : ∀ x y c e, y ∉ Diagonal.across G x → g x y c e = 0)
    (n : ∀ x y c e, e ∉ Diagonal.across G c → g x y c e = 0) :
    evenDouble G (fun x _ y _ c _ e _ => g x y c e) = 4 * ∑ x, ∑ y, ∑ c, ∑ e, g x y c e := by
  have full (f : V → V → ℚ) (z : ∀ x y, y ∉ Diagonal.across G x → f x y = 0) :
      aroundSum G (fun x _ y _ => f x y) = 2 * ∑ x, ∑ y, f x y := by
    rw [around_diagonal h]
    congr 1
    exact sum_congr rfl fun x _ => sum_subset (subset_univ _) fun y _ e => z x y e
  have a : evenDouble G (fun x _ y _ c _ e _ => g x y c e) =
      aroundSum G (fun x _ y _ => 2 * ∑ c, ∑ e, g x y c e) :=
    even_congr fun x u y v _ => full (g x y) (n x y)
  rw [a,full (fun x y => 2 * ∑ c, ∑ e, g x y c e) fun x y z => by
    rw [sum_eq_zero fun c _ => sum_eq_zero fun e _ => m x y c e z,mul_zero]]
  simp only [← mul_sum]
  ring

lemma even_sign_dual (h : G.IsSRGWith 99 14 1 2) : dualMap (evenSign G) = evenSign G := by
  refine dual_unique fun X Y => ?_
  have s (X Y : Matrix V V ℚ) : entryPair (evenMove G X) Y = entryPair X (evenMove G Y) := by
    change entryPair ((25/2 : ℚ) • X - (1/2 : ℚ) • shift G X - sandwich G X) Y =
      entryPair X ((25/2 : ℚ) • Y - (1/2 : ℚ) • shift G Y - sandwich G Y)
    rw [entry_sub,entry_sub,entry_sub_right,entry_sub_right,entry_smul,entry_smul,
      entry_smul_right,entry_smul_right,dual_pair (shift G),shift_dual_map,dual_pair (sandwich G),
      sandwich_dual]
  change entryPair (P (evenMove G (P X))) Y = entryPair X (P (evenMove G (P Y)))
  rw [sign_dual h,s,sign_dual h]

lemma even_sign_norm (h : G.IsSRGWith 99 14 1 2) :
    evenDouble G (fun x u y v c d e f => (evenKernel G x y c e - evenKernel G x y d f -
      evenKernel G u v c e + evenKernel G u v d f) ^ 2) =
        1024 * tr (evenSign G ∘ₗ evenSign G) := by
  let g (x y c e : V) : ℚ := evenSign G (Matrix.single c e 1) x y ^ 2
  have flat (x y u v : V) : impulse x y u v = evenPair x y - evenPair u v := by
    unfold impulse evenPair
    abel
  have t : evenDouble G (fun x u y v c d e f => (evenKernel G x y c e - evenKernel G x y d f -
      evenKernel G u v c e + evenKernel G u v d f) ^ 2) =
      evenDouble G (fun x _ y _ c _ e _ => 256 * g x y c e) := by
    refine even_double_congr fun x u y v c d e f w l => ?_
    have a : entryPair (impulse x y u v) (evenMove G (impulse c e d f)) =
        16 * evenSign G (Matrix.single c e 1) x y := by
      rw [← impulse_projection h w,← impulse_projection h l,map_smul,entry_smul,entry_smul_right,
        sign_dual h,entry_single]
      change 4 * (4 * evenSign G (Matrix.single c e 1) x y) = _
      ring
    have b : entryPair (impulse x y u v) (evenMove G (impulse c e d f)) = evenKernel G x y c e -
        evenKernel G x y d f - evenKernel G u v c e + evenKernel G u v d f := by
      rw [flat,flat,map_sub,entry_sub,entry_sub_right,entry_sub_right]
      unfold evenKernel
      ring
    rw [← b,a]
    simp only [g]
    ring
  have z : tr (evenSign G ∘ₗ evenSign G) = ∑ x, ∑ y, ∑ c, ∑ e, g x y c e := by
    have n := norm_trace (evenSign G)
    rw [even_sign_dual h] at n
    rw [← n,entryNorm]
    have k (c e : V) : entryPair (evenSign G (Matrix.single c e 1))
        (evenSign G (Matrix.single c e 1)) = ∑ x, ∑ y, g x y c e := by
      simp only [entryPair,g,sq]
    simp only [k]
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      { toFun := fun q => (q.2.2.1,q.2.2.2,q.1,q.2.1)
        invFun := fun q => (q.2.2.1,q.2.2.2,q.1,q.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun _ => rfl
  rw [t,even_double_scale 256 fun x _ y _ c _ e _ => g x y c e,z,even_double_far h g]
  · ring
  · intro x y c e m
    have o : evenSign G (Matrix.single c e 1) x y = 0 := by
      change P _ x y = 0
      rw [sign_apply,ite_eq_right m]
    simp only [g,o]
    norm_num
  · intro x y c e m
    have o : evenSign G (Matrix.single c e 1) = 0 := by
      change P (evenMove G (P (Matrix.single c e 1))) = 0
      rw [single_outside h m,map_zero,map_zero]
    simp only [g,o,Matrix.zero_apply]
    norm_num

lemma even_sign_form (h : G.IsSRGWith 99 14 1 2) :
    evenSign G = (25/2 : ℚ) • P - (1/2 : ℚ) • T - Z := by
  refine LinearMap.ext fun X => ?_
  change P ((25/2 : ℚ) • P X - (1/2 : ℚ) • shift G (P X) - sandwich G (P X)) =
    (25/2 : ℚ) • P X - (1/2 : ℚ) • P (shift G (P X)) - P (A * P X * A)
  rw [map_sub,map_sub,map_smul,map_smul,(sign_proj h).map_id _ ((sign_proj h).map_mem X),
    sandwich_apply]

lemma even_sign_trace (h : G.IsSRGWith 99 14 1 2) : tr (evenSign G ∘ₗ evenSign G) ≤
    619542 + 15/4 * ((prismPairs G).card : ℚ) + 1/8 * (∑ w : Walk G, met w) +
      3/16 * aroundSum G (fun x _ y _ => ((cubeSets G x y).card : ℚ)) := by
  have pp : P ∘ₗ P = P := (sign_proj h).isIdempotentElem
  have pt : P ∘ₗ T = T := by
    change (P ∘ₗ P) ∘ₗ shift G ∘ₗ P = _
    rw [pp]; rfl
  have tp : T ∘ₗ P = T := by
    change P ∘ₗ shift G ∘ₗ (P ∘ₗ P) = _
    rw [pp]; rfl
  have zf : Z = P ∘ₗ sandwich G ∘ₗ P := LinearMap.ext fun X => by
    change P (A * P X * A) = P (sandwich G (P X))
    rw [sandwich_apply]
  have pz : P ∘ₗ Z = Z := by
    rw [zf]
    change (P ∘ₗ P) ∘ₗ sandwich G ∘ₗ P = _
    rw [pp]
  have zp : Z ∘ₗ P = Z := by
    rw [zf]
    change P ∘ₗ sandwich G ∘ₗ (P ∘ₗ P) = _
    rw [pp]
  have c := around_diagonal h fun x y => ((cubeSets G x y).card : ℚ)
  have k := cube_walks h
  have m := moment_walks h
  have j := joint_corner h
  have n := contact_count h
  have o := corner_met h
  simp only [← mul_sum] at k
  have e : tr (evenSign G ∘ₗ evenSign G) = (25/2)^2 * tr P - 25/2 * tr T - 25 * tr Z +
      1/4 * tr (T ∘ₗ T) + tr (Z ∘ₗ T) + tr (Z ∘ₗ Z) := by
    have q : tr (T ∘ₗ Z) = tr (Z ∘ₗ T) := LinearMap.trace_comp_comm' _ _
    rw [even_sign_form h]
    simp only [LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.smul_comp,LinearMap.comp_smul,
      pp,pt,tp,pz,zp,map_sub,map_smul,smul_eq_mul,q]
    ring
  rw [e,sign_trace h,contact_first h,double_trace h]
  linarith only [c,k,m,j,n,o]

def evenFar (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X Y : Matrix V V ℚ) : ℚ :=
  ∑ x, ∑ y ∈ Diagonal.across G x, X x y * Y x y

def evenGap (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℚ :=
  if y ∈ Diagonal.across G x then 1 else 0

lemma even_far_gap (X Y : Matrix V V ℚ) :
    evenFar G X Y = ∑ x, ∑ y, evenGap G x y * (X x y * Y x y) := by
  unfold evenFar evenGap
  refine sum_congr rfl fun x _ => ?_
  simp only [ite_mul,one_mul,zero_mul,← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl

lemma even_gap_symm (x y : V) : evenGap G x y = evenGap G y x := by
  unfold evenGap
  exact if_congr ⟨Diagonal.reverse,Diagonal.reverse⟩ rfl rfl

lemma even_far_comm (X Y : Matrix V V ℚ) : evenFar G X Y = evenFar G Y X :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

lemma even_far_sub (X Y W : Matrix V V ℚ) :
    evenFar G (X - Y) W = evenFar G X W - evenFar G Y W := by
  unfold evenFar
  simp only [Matrix.sub_apply,sub_mul,sum_sub_distrib]

lemma even_far_smul (s : ℚ) (X W : Matrix V V ℚ) :
    evenFar G (s • X) W = s * evenFar G X W := by
  unfold evenFar
  simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

lemma even_far_pair (m : e ∈ Diagonal.across G c) (W : Matrix V V ℚ) :
    evenFar G (evenPair c e) W = W c e + W e c := by
  have t (x y : V) : evenGap G x y * (evenPair c e x y * W x y) =
      (if x = c then if y = e then W c e else 0 else 0) +
        if x = e then if y = c then W e c else 0 else 0 := by
    have ce := (Diagonal.mem_across.mp m).1
    have g1 : evenGap G c e = 1 := ite_eq_left m
    have g2 : evenGap G e c = 1 := ite_eq_left (Diagonal.reverse m)
    unfold evenPair
    rw [Matrix.add_apply,Matrix.single_apply,Matrix.single_apply]
    by_cases p : x = c
    · subst x
      by_cases q : y = e
      · subst y; simp [g1,ce,ce.symm]
      · simp [q,ce,ce.symm,Ne.symm q]
    · by_cases q : x = e
      · subst x
        by_cases r : y = c
        · subst y; simp [g2,ce,ce.symm]
        · simp [r,ce,ce.symm,Ne.symm r]
      · simp [p,q,Ne.symm p,Ne.symm q]
  rw [even_far_gap]
  simp only [t,sum_add_distrib,← ite_sum_zero,sum_ite_eq',mem_univ,↓reduceIte]

lemma even_pair_steps (c e x y : V) : (A * evenPair c e + evenPair c e * A) x y =
    A x c * (if y = e then 1 else 0) + A x e * (if y = c then 1 else 0) +
      ((if x = c then 1 else 0) * A e y + (if x = e then 1 else 0) * A c y) := by
  have a (i j : V) : (A * Matrix.single i j (1 : ℚ)) x y = A x i * if y = j then 1 else 0 := by
    have t := sandwich_entry A (1 : Matrix V V ℚ) x y i j
    rw [Matrix.mul_one,Matrix.one_apply] at t
    rw [t,if_congr eq_comm rfl rfl]
  have b (i j : V) : (Matrix.single i j (1 : ℚ) * A) x y = (if x = i then 1 else 0) * A j y := by
    have t := sandwich_entry (1 : Matrix V V ℚ) A x y i j
    rw [Matrix.one_mul,Matrix.one_apply] at t
    exact t
  unfold evenPair
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,a,a,b,b]

lemma even_pair_cross (c e x y : V) :
    (A * evenPair c e * A) x y = A x c * A y e + A x e * A y c := by
  unfold evenPair
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,sandwich_entry,sandwich_entry,
    adj_flip_rat e y,adj_flip_rat c y]

lemma even_step_far (q : W.IsSymm) (c e : V) :
    evenFar G (A * evenPair c e + evenPair c e * A) W =
      2 * (∑ x, A x c * (evenGap G x e * W x e) + ∑ x, A x e * (evenGap G x c * W x c)) := by
  have t (x y : V) : evenGap G x y * ((A * evenPair c e + evenPair c e * A) x y * W x y) =
      (if y = e then A x c * (evenGap G x e * W x e) else 0) +
        (if y = c then A x e * (evenGap G x c * W x c) else 0) +
      ((if x = c then A y e * (evenGap G y c * W y c) else 0) +
        if x = e then A y c * (evenGap G y e * W y e) else 0) := by
    have k1 : (if y = e then A x c * (evenGap G x e * W x e) else 0) =
        evenGap G x y * (A x c * (if y = e then 1 else 0) * W x y) := by
      split
      · next r => subst y; ring
      · ring
    have k2 : (if y = c then A x e * (evenGap G x c * W x c) else 0) =
        evenGap G x y * (A x e * (if y = c then 1 else 0) * W x y) := by
      split
      · next r => subst y; ring
      · ring
    have k3 : (if x = c then A y e * (evenGap G y c * W y c) else 0) =
        evenGap G x y * ((if x = c then 1 else 0) * A e y * W x y) := by
      split
      · next r => subst x; rw [adj_flip_rat y e,even_gap_symm y c,q.apply c y]; ring
      · ring
    have k4 : (if x = e then A y c * (evenGap G y e * W y e) else 0) =
        evenGap G x y * ((if x = e then 1 else 0) * A c y * W x y) := by
      split
      · next r => subst x; rw [adj_flip_rat y c,even_gap_symm y e,q.apply e y]; ring
      · ring
    rw [even_pair_steps,k1,k2,k3,k4]
    ring
  rw [even_far_gap]
  simp only [t,sum_add_distrib,sum_ite_eq',← ite_sum_zero,mem_univ,↓reduceIte]
  ring

lemma even_cross_far (h : G.IsSRGWith 99 14 1 2) (l : circuit G c d e f)
    (cr : G.Adj c r) (dr : G.Adj d r) (ds : G.Adj d s) (es : G.Adj e s)
    (et : G.Adj e t) (ft : G.Adj f t) (fk : G.Adj f k) (ck : G.Adj c k) :
    evenFar G (A * evenPair c e * A) (A * evenPair d f * A) =
      evenGap G r t + evenGap G k s + evenGap G s k + evenGap G t r := by
  have both {a b i j p q : V} (ab : G.Adj a b) (ap : G.Adj a p) (bp : G.Adj b p)
      (ij : G.Adj i j) (iq : G.Adj i q) (jq : G.Adj j q) :
      (∑ x, ∑ y, evenGap G x y * (A x a * A x b * (A y i * A y j))) = evenGap G p q := by
    have u (x : V) : (∑ y, evenGap G x y * (A x a * A x b * (A y i * A y j))) =
        A x a * A x b * evenGap G x q := by
      rw [← apex_sum h ij iq jq fun y => evenGap G x y,mul_sum]
      exact sum_congr rfl fun y _ => by ring
    simp only [u]
    exact apex_sum h ab ap bp fun x => evenGap G x q
  have v (x y : V) : evenGap G x y * ((A * evenPair c e * A) x y * (A * evenPair d f * A) x y) =
      evenGap G x y * (A x c * A x d * (A y e * A y f)) +
      evenGap G x y * (A x f * A x c * (A y d * A y e)) +
      evenGap G x y * (A x d * A x e * (A y f * A y c)) +
      evenGap G x y * (A x e * A x f * (A y c * A y d)) := by
    rw [even_pair_cross,even_pair_cross]
    ring
  rw [even_far_gap]
  simp only [v,sum_add_distrib]
  rw [both l.2.2.1 cr dr l.2.2.2.2.1 et ft,both l.2.2.2.2.2 fk ck l.2.2.2.1 ds es,
    both l.2.2.2.1 ds es l.2.2.2.2.2 fk ck,both l.2.2.2.2.1 et ft l.2.2.1 cr dr]

lemma even_gap_value (x y : V) :
    evenGap G x y = 1 - A x y - if x = y then 1 else 0 := by
  unfold evenGap
  rw [_root_.SimpleGraph.adjMatrix_apply]
  by_cases p : x = y
  · subst y; simp
  · by_cases q : G.Adj x y <;> simp [p,q]

omit [Fintype V] in
lemma even_pair_swap (x y : V) : evenPair y x = evenPair x y := add_comm _ _

lemma even_pair_part (h : G.IsSRGWith 99 14 1 2) (l : circuit G c d e f) :
    evenFar G (evenPair c e) (evenPair d f) = 0 ∧
      evenFar G (evenPair c e) (A * evenPair d f + evenPair d f * A) = 0 ∧
        evenFar G (evenPair c e) (A * evenPair d f * A) = 4 := by
  have m := Diagonal.mem_across.mpr ⟨l.1,l.missing h⟩
  have cd := l.2.2.1
  have de := l.2.2.2.1
  have ef := l.2.2.2.2.1
  have fc := l.2.2.2.2.2
  refine ⟨?_,?_,?_⟩
  · rw [even_far_pair m]
    simp [evenPair,cd.ne.symm,de.ne,ef.ne.symm,fc.ne]
  · rw [even_far_pair m,even_pair_steps,even_pair_steps]
    simp [cd.ne,de.ne.symm,ef.ne,fc.ne.symm]
  · rw [even_far_pair m,even_pair_cross,even_pair_cross]
    simp [cd,de.symm,ef,fc.symm]
    norm_num

lemma even_gap_third (h : G.IsSRGWith 99 14 1 2) (ce : c ≠ e) (n : ¬ G.Adj c e)
    (cd : G.Adj c d) (de : G.Adj d e) (cr : G.Adj c r) (dr : G.Adj d r) : evenGap G r e = 1 := by
  have a : r ≠ e := fun k => n (k ▸ cr)
  have b : ¬ G.Adj r e := fun k => ce (Diagonal.unique h dr cd.symm cr.symm de k)
  exact ite_eq_left (Diagonal.mem_across.mpr ⟨a,b⟩)

lemma even_step_part (h : G.IsSRGWith 99 14 1 2) (l : circuit G c d e f) :
    evenFar G (A * evenPair c e + evenPair c e * A) (A * evenPair d f + evenPair d f * A) = 0 ∧
      evenFar G (A * evenPair c e + evenPair c e * A) (A * evenPair d f * A) = 8 := by
  obtain ⟨r,cr,dr⟩ := Diagonal.triangle h l.2.2.1
  obtain ⟨s,ds,es⟩ := Diagonal.triangle h l.2.2.2.1
  obtain ⟨t,et,ft⟩ := Diagonal.triangle h l.2.2.2.2.1
  obtain ⟨k,fk,ck⟩ := Diagonal.triangle h l.2.2.2.2.2
  have ⟨ce,df,cd,de,ef,fc⟩ := l
  have nce := l.missing h
  have q := even_pair_symm d f
  have sl : (A * evenPair d f + evenPair d f * A).IsSymm := by
    rw [Matrix.IsSymm,transpose_add,transpose_mul,transpose_mul,q.eq,
      TriangleForest.adjMatrix_transpose,add_comm]
  have ss : (A * evenPair d f * A).IsSymm := by
    rw [Matrix.IsSymm,transpose_mul,transpose_mul,q.eq,TriangleForest.adjMatrix_transpose,
      Matrix.mul_assoc]
  have z {i j : V} (g : G.Adj i j) : evenGap G i j = 0 := ite_eq_right (by simp [g])
  constructor
  · have o {i j : V} (di : G.Adj d i) (fi : G.Adj f i) (x : V) :
        A x j * (evenGap G x i * (A * evenPair d f + evenPair d f * A) x i) = 0 := by
      rw [even_pair_steps,ite_eq_right fi.ne.symm,ite_eq_right di.ne.symm]
      by_cases a : x = d
      · subst x; rw [z di]; ring
      by_cases b : x = f
      · subst x; rw [z fi]; ring
      rw [ite_eq_right a,ite_eq_right b]
      ring
    rw [even_step_far sl,sum_eq_zero fun x _ => o de ef.symm x,
      sum_eq_zero fun x _ => o cd.symm fc x]
    ring
  · have o {i j p p' : V} (ij : i ≠ j) (n : ¬ G.Adj i j) (di : G.Adj d i) (fi : G.Adj f i)
        (dj : G.Adj d j) (fj : G.Adj f j) (dp : G.Adj d p) (jp : G.Adj j p)
        (fq : G.Adj f p') (jq : G.Adj j p') :
        (∑ x, A x j * (evenGap G x i * (A * evenPair d f * A) x i)) = 2 := by
      have t (x : V) : A x j * (evenGap G x i * (A * evenPair d f * A) x i) =
          A x j * A x d * evenGap G x i + A x j * A x f * evenGap G x i := by
        rw [even_pair_cross,show A i f = 1 by simp [fi.symm],show A i d = 1 by simp [di.symm]]
        ring
      simp only [t,sum_add_distrib]
      rw [apex_sum h dj.symm jp dp fun x => evenGap G x i,
        apex_sum h fj.symm jq fq fun x => evenGap G x i,
        even_gap_third h ij.symm (fun k => n k.symm) dj.symm di jp dp,
        even_gap_third h ij.symm (fun k => n k.symm) fj.symm fi jq fq]
      norm_num
    rw [even_step_far ss,o ce.symm (fun g => nce g.symm) de ef.symm cd.symm fc dr cr fk ck,
      o ce nce cd.symm fc de ef.symm ds es ft et]
    norm_num

lemma even_swap_row (h : G.IsSRGWith 99 14 1 2) (l : circuit G c d e f) :
    evenFar G (evenMove G (evenPair c e)) (evenMove G (evenPair d f)) =
      -84 - 2 * (prismWalk G c d e f + prismWalk G c f e d) := by
  obtain ⟨r,cr,dr⟩ := Diagonal.triangle h l.2.2.1
  obtain ⟨s,ds,es⟩ := Diagonal.triangle h l.2.2.2.1
  obtain ⟨t,et,ft⟩ := Diagonal.triangle h l.2.2.2.2.1
  obtain ⟨k,fk,ck⟩ := Diagonal.triangle h l.2.2.2.2.2
  have cross := even_cross_far h l cr dr ds es et ft fk ck
  obtain ⟨a1,a2,a3⟩ := even_pair_part h l
  obtain ⟨b1,b2,b3⟩ := even_pair_part h l.rot
  obtain ⟨c1,c2⟩ := even_step_part h l
  obtain ⟨d1,d2⟩ := even_step_part h l.rot
  rw [even_pair_swap c e] at b1 b2 b3 d1 d2
  have rt : r ≠ t := fun g => by
    have o : r ∈ Diagonal.common G c e := Diagonal.mem_common.mpr ⟨cr,g ▸ et⟩
    rw [l.parents h,mem_insert,mem_singleton] at o
    rcases o with o|o
    · exact dr.ne o.symm
    · exact l.rot.missing h (o ▸ dr)
  have ks : k ≠ s := fun g => by
    have o : k ∈ Diagonal.common G c e := Diagonal.mem_common.mpr ⟨ck,g ▸ es⟩
    rw [l.parents h,mem_insert,mem_singleton] at o
    rcases o with o|o
    · exact l.rot.missing h (o ▸ fk).symm
    · exact fk.ne o.symm
  have p1 := prism_walk h l ds es ck fk
  have p2 := prism_walk h l.rev ft et cr dr
  have g1 := even_gap_value (G := G) r t
  have g2 := even_gap_value (G := G) k s
  rw [ite_eq_right rt] at g1
  rw [ite_eq_right ks] at g2
  rw [even_gap_symm s k,even_gap_symm t r,g1,g2] at cross
  have flat (X W : Matrix V V ℚ) : evenFar G (evenMove G X) W = 12 * evenFar G X W -
      1/2 * evenFar G (A * X + X * A) W - evenFar G (A * X * A) W := by
    rw [even_move_apply,even_far_sub,even_far_sub,even_far_smul,even_far_smul]
  rw [flat,even_far_comm (evenPair c e),even_far_comm (A * evenPair c e + evenPair c e * A),
    even_far_comm (A * evenPair c e * A),flat,flat,flat,
    even_far_comm (evenPair d f) (evenPair c e),
    even_far_comm (A * evenPair d f + evenPair d f * A) (evenPair c e),
    even_far_comm (A * evenPair d f * A) (evenPair c e),
    even_far_comm (A * evenPair d f + evenPair d f * A) (A * evenPair c e + evenPair c e * A),
    even_far_comm (A * evenPair d f * A) (A * evenPair c e + evenPair c e * A),
    even_far_comm (A * evenPair d f * A) (A * evenPair c e * A),
    a1,a2,a3,b2,b3,c1,c2,d2,cross,p1,p2]
  ring

lemma even_move_symm (q : X.IsSymm) : (evenMove G X).IsSymm := by
  rw [even_move_apply,Matrix.IsSymm,transpose_sub,transpose_sub,transpose_smul,transpose_smul,
    transpose_add,transpose_mul,transpose_mul,transpose_mul,transpose_mul,q.eq,
    TriangleForest.adjMatrix_transpose,add_comm (X * A),Matrix.mul_assoc]

lemma even_kernel_value (x y c e : V) :
    evenKernel G x y c e = 2 * evenMove G (evenPair c e) x y := by
  have s := (even_move_symm (G := G) (even_pair_symm c e)).apply x y
  unfold evenKernel
  nth_rewrite 1 [evenPair]
  rw [entry_add,entry_single,entry_single,s]
  ring

theorem even_swap (h : G.IsSRGWith 99 14 1 2) :
    evenDouble G (fun x _ y _ c d e f => evenKernel G x y c e * evenKernel G x y d f) =
      -11176704 - 384 * ((prismPairs G).card : ℚ) := by
  have a : evenDouble G (fun x _ y _ c d e f => evenKernel G x y c e * evenKernel G x y d f) =
      aroundSum G (fun c d e f =>
        -672 * 1 + -16 * (prismWalk G c d e f + prismWalk G c f e d)) := by
    unfold evenDouble
    rw [even_comm]
    refine even_congr fun c d e f l => ?_
    have t := around_diagonal h fun x y => evenKernel G x y c e * evenKernel G x y d f
    have s : (∑ x, ∑ y ∈ Diagonal.across G x, evenKernel G x y c e * evenKernel G x y d f) =
        4 * evenFar G (evenMove G (evenPair c e)) (evenMove G (evenPair d f)) := by
      unfold evenFar
      simp only [mul_sum,even_kernel_value]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [t,s,even_swap_row h l]
    ring
  rw [a,around_add,around_scale (-672) fun _ _ _ _ => 1,around_count h,
    around_scale (-16) fun c d e f => prismWalk G c d e f + prismWalk G c f e d,around_add,
    around_rev (prismWalk G),prism_around h]
  ring

theorem even_form_total (h : G.IsSRGWith 99 14 1 2) :
    evenDouble G (fun x u y v c d e f =>
      entryPair (squareMark x u y v) (evenMove G (squareMark c d e f)) ^ 2) ≤
        455583744 - 2304 * ((prismPairs G).card : ℚ) + 128 * (∑ w : Walk G, met w) +
          192 * aroundSum G (fun x _ y _ => ((cubeSets G x y).card : ℚ)) := by
  have a : evenDouble G (fun x u y v c d e f =>
      entryPair (squareMark x u y v) (evenMove G (squareMark c d e f)) ^ 2) =
      evenDouble G (fun x u y v c d e f => (evenKernel G x y c e + evenKernel G x y d f +
        evenKernel G u v c e + evenKernel G u v d f) ^ 2) :=
    even_double_congr fun x u y v c d e f _ _ => by
      rw [even_square_split,even_square_split,map_add,entry_add,entry_add_right,entry_add_right]
      unfold evenKernel
      ring
  rw [a,even_polar _ even_kernel_symm,even_sign_norm h,even_swap h]
  linarith only [even_sign_trace h]

lemma even_square_load (x u y v : V) : ℓ (squareMark x u y v) =
    Pi.single x 1 + Pi.single y 1 + Pi.single u 1 + Pi.single v 1 := by
  have t (i j : V) : ℓ (Matrix.single i j 1) = Pi.single i 1 := by
    change Matrix.single i j 1 *ᵥ (1 : V → ℚ) = _
    rw [Matrix.single_mulVec,Pi.one_apply,one_mul]
    rfl
  simp only [squareMark,map_add,t]

lemma even_load_dot (g : V → ℚ) (x u y v : V) :
    g ⬝ᵥ ℓ (squareMark x u y v) = g x + g y + g u + g v := by
  rw [even_square_load]
  simp only [dotProduct_add,dotProduct_single,mul_one]

lemma even_edge_sum (h : G.IsSRGWith 99 14 1 2) (f : V → V → ℚ) :
    aroundSum G (fun x u _ _ => f x u) = 12 * ∑ x, ∑ u, A x u * f x u := by
  rw [← around_rev,aroundSum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have t (u y v : V) : (if circuit G x u y v then f x v else 0) =
      f x v * if circuit G x u y v then 1 else 0 := by split <;> simp
  have s : (∑ u, ∑ y, ∑ v, if circuit G x u y v then f x v else 0) =
      ∑ v, f x v * ∑ u, ∑ y, if circuit G x u y v then 1 else 0 := by
    simp only [t,mul_sum]
    rw [sum_congr rfl fun u _ => sum_comm,sum_comm]
  rw [s,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases e : G.Adj x v
  · rw [circuit_total h e,show A x v = 1 by simp [e]]
    ring
  · rw [sum_eq_zero fun u _ => sum_eq_zero fun y _ => ite_eq_right fun w => e w.2.2.2.2.2.symm,
      show A x v = 0 by simp [e]]
    ring

lemma even_across_sum (g : V → ℚ) (x : V) :
    (∑ y ∈ Diagonal.across G x, g y) = (∑ y, g y) - g x - (A *ᵥ g) x := by
  have t (y : V) : (if y ∈ Diagonal.across G x then g y else 0) =
      g y - (if y = x then g y else 0) - A x y * g y := by
    have k := even_gap_value (G := G) x y
    unfold evenGap at k
    have s : (if y ∈ Diagonal.across G x then g y else 0) =
        (if y ∈ Diagonal.across G x then 1 else 0) * g y := by split <;> simp
    rw [s,k,if_congr (eq_comm (a := x)) rfl rfl]
    split <;> ring
  rw [show (∑ y ∈ Diagonal.across G x, g y) = ∑ y, if y ∈ Diagonal.across G x then g y else 0 by
    rw [← sum_filter]; exact sum_congr (by ext; simp) fun _ _ => rfl]
  simp only [t,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte]
  rfl

theorem even_square_sum (h : G.IsSRGWith 99 14 1 2) (g : V → ℚ) :
    aroundSum G (fun x u y v => (g x + g y + g u + g v) ^ 2) =
      664 * (g ⬝ᵥ g) + 88 * (g ⬝ᵥ (A *ᵥ g)) + 8 * (∑ i, g i) ^ 2 := by
  let F1 (x u y v : V) : ℚ := g x ^ 2
  let F2 (x u y v : V) : ℚ := g x * g y
  let F3 (x u y v : V) : ℚ := g x * g u
  have s1 : aroundSum G F1 = 168 * (g ⬝ᵥ g) := by
    have t := around_diagonal h fun x _ => g x ^ 2
    change aroundSum G F1 = _ at t
    rw [t]
    simp only [sum_const,Diagonal.count_across h,nsmul_eq_mul,← mul_sum,dotProduct,sq]
    push_cast
    ring
  have s2 : aroundSum G F2 = 2 * ((∑ i, g i) ^ 2 - g ⬝ᵥ g - g ⬝ᵥ (A *ᵥ g)) := by
    have t := around_diagonal h fun x y => g x * g y
    change aroundSum G F2 = _ at t
    rw [t]
    simp only [← mul_sum,even_across_sum,mul_sub,sum_sub_distrib,← sum_mul,dotProduct]
    ring
  have s3 : aroundSum G F3 = 12 * (g ⬝ᵥ (A *ᵥ g)) := by
    have t := even_edge_sum h fun x u => g x * g u
    change aroundSum G F3 = _ at t
    rw [t]
    simp only [dotProduct,mulVec,mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by ring
  have a1 := around_rot (G := G) F1
  have a2 := around_rot (G := G) fun x u y v => F1 u y v x
  have a3 := around_rot (G := G) fun x u y v => F1 y v x u
  have b1 := around_rot (G := G) F2
  have c1 := around_rot (G := G) F3
  have c2 := around_rot (G := G) fun x u y v => F3 u y v x
  have c3 := around_rot (G := G) fun x u y v => F3 y v x u
  have t : aroundSum G (fun x u y v => (g x + g y + g u + g v) ^ 2) =
      aroundSum G (fun x u y v => F1 x u y v + F1 u y v x + (F1 y v x u + F1 v x u y) +
        2 * (F2 x u y v + F2 u y v x) + 2 * (F3 x u y v + F3 u y v x +
          (F3 y v x u + F3 v x u y))) :=
    even_congr fun x u y v _ => by
      simp only [F1,F2,F3]
      ring
  rw [t]
  simp only [around_add,around_scale]
  linarith only [s1,s2,s3,a1,a2,a3,b1,c1,c2,c3]

lemma even_adj_twice (h : G.IsSRGWith 99 14 1 2) (g : V → ℚ) :
    A *ᵥ (A *ᵥ g) = (12 : ℚ) • g - A *ᵥ g + (2 * ∑ i, g i) • (1 : V → ℚ) := by
  have o : TriangleForest.onesMatrix V *ᵥ g = (∑ i, g i) • (1 : V → ℚ) := by
    funext i
    change (∑ j, TriangleForest.onesMatrix V i j * g j) = (∑ i, g i) * 1
    rw [mul_one]
    exact sum_congr rfl fun j _ => one_mul _
  rw [mulVec_mulVec,adjMatrix_sq_rat h,add_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,o,
    smul_smul]

lemma even_adj_one (h : G.IsSRGWith 99 14 1 2) :
    A *ᵥ (1 : V → ℚ) = (14 : ℚ) • (1 : V → ℚ) := by
  funext i
  change (∑ j, A i j * 1) = 14 * 1
  simp only [mul_one]
  exact degree_sum h i

lemma even_row_load (h : G.IsSRGWith 99 14 1 2) (l : circuit G c d e f) :
    aroundSum G (fun x u y v => (2 * ((loadForm G *ᵥ ℓ (squareMark c d e f)) ⬝ᵥ
      ℓ (squareMark x u y v))) ^ 2) = 15440 := by
  let s := ℓ (squareMark c d e f)
  let t := A *ᵥ s
  let o : V → ℚ := 1
  have ⟨ce,df,cd,de,ef,fc⟩ := l
  have nce := l.missing h
  have ndf := l.rot.missing h
  have ot (g : V → ℚ) : o ⬝ᵥ g = ∑ i, g i := by simp [o,dotProduct]
  have os : o ⬝ᵥ s = 4 := by
    rw [even_load_dot]; simp only [o,Pi.one_apply]; norm_num
  have ts' (i : V) : t i = A i c + A i e + A i d + A i f := even_load_dot (A i) c d e f
  have ts : t ⬝ᵥ s = 8 := by
    rw [even_load_dot,ts',ts',ts',ts']
    simp [cd,cd.symm,de,de.symm,ef,ef.symm,fc,fc.symm,nce,ndf,
      show ¬ G.Adj e c from fun k => nce k.symm,show ¬ G.Adj f d from fun k => ndf k.symm]
    norm_num
  have ss : s ⬝ᵥ s = 4 := by
    rw [even_load_dot]
    simp only [s,even_square_load,Pi.add_apply,Pi.single_apply]
    simp [ce,ce.symm,df,df.symm,cd.ne,cd.ne.symm,de.ne,de.ne.symm,ef.ne,ef.ne.symm,fc.ne,
      fc.ne.symm]
    norm_num
  have oo : o ⬝ᵥ o = 99 := by simp [o,dotProduct,h.card]
  have st : s ⬝ᵥ t = 8 := by rw [dotProduct_comm]; exact ts
  have so : s ⬝ᵥ o = 4 := by rw [dotProduct_comm]; exact os
  have ht : A *ᵥ t = (12 : ℚ) • s - t + (8 : ℚ) • o := by
    have k := even_adj_twice h s
    rw [← ot,os] at k
    rw [show A *ᵥ t = A *ᵥ (A *ᵥ s) from rfl,k]
    norm_num
    rfl
  have ho : A *ᵥ o = (14 : ℚ) • o := even_adj_one h
  have tt : t ⬝ᵥ t = 72 := by
    have k : t ⬝ᵥ t = (A *ᵥ t) ⬝ᵥ s := by
      conv_lhs => rw [show t ⬝ᵥ t = t ⬝ᵥ (A *ᵥ s) from rfl,dotProduct_mulVec,← mulVec_transpose,
        TriangleForest.adjMatrix_transpose]
    rw [k,ht,add_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,ss,ts,os]
    norm_num
  have ot' : o ⬝ᵥ t = 56 := by
    rw [ot,mixed_sum_adj h,← ot,os]
    norm_num
  have tu : t ⬝ᵥ o = 56 := by rw [dotProduct_comm]; exact ot'
  let g : V → ℚ := (3/4 : ℚ) • t - s - (2/9 : ℚ) • o
  have e (x u y v : V) : 2 * ((loadForm G *ᵥ s) ⬝ᵥ ℓ (squareMark x u y v)) =
      g x + g y + g u + g v := by
    have k (i : V) : (loadForm G *ᵥ s) i = g i / 2 := by
      rw [mixed_load_apply,← ot,os]
      change _ = (3/4 * t i - s i - 2/9 * 1) / 2
      change 3/8 * t i - _ - _ = _
      ring
    rw [even_load_dot,k,k,k,k]
    ring
  have q := even_square_sum h g
  have g1 : g ⬝ᵥ g = 41/2 := by
    simp only [g,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      ss,st,ts,tt,so,os,ot',tu,oo]
    norm_num
  have g2 : g ⬝ᵥ (A *ᵥ g) = -5/2 := by
    have k : A *ᵥ g = (3/4 : ℚ) • ((12 : ℚ) • s - t + (8 : ℚ) • o) - t -
        (2/9 : ℚ) • (14 : ℚ) • o := by
      simp only [g,mulVec_sub,mulVec_smul,ht,ho]
      rfl
    rw [k]
    simp only [g,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,dotProduct_add,
      smul_eq_mul,ss,st,ts,tt,so,os,ot',tu,oo]
    norm_num
  have g3 : (∑ i, g i) = 16 := by
    rw [← ot]
    simp only [g,dotProduct_sub,dotProduct_smul,smul_eq_mul,os,ot',oo]
    norm_num
  rw [g1,g2,g3] at q
  rw [even_congr fun x u y v _ => congrArg (· ^ 2) (e x u y v),q]
  norm_num

structure EvenClass (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (Y : Matrix V V ℚ) : Prop where
  symm : Y.IsSymm
  diag : ∀ i, Y i i = 0
  load : ∀ i, (G.adjMatrix ℚ * Y) i i + (G.adjMatrix ℚ * Y * G.adjMatrix ℚ) i i = 2 * loads V Y i

lemma even_image_symm (q : Y.IsSymm) : (mixedImage G Y).IsSymm := by
  have s : (endpoints V (loadForm G *ᵥ ℓ Y)).IsSymm := by
    ext i j
    exact add_comm _ _
  rw [mixed_image_apply,Matrix.IsSymm,transpose_add,transpose_sub,transpose_sub,transpose_smul,
    transpose_smul,transpose_add,transpose_mul,transpose_mul,transpose_mul,transpose_mul,q.eq,
    TriangleForest.adjMatrix_transpose,s.eq,add_comm (Y * A),Matrix.mul_assoc]

lemma even_vertex_zero (h : G.IsSRGWith 99 14 1 2) (q : EvenClass G Y) (a : V) :
    2 * ℓ (mixedImage G Y) a + (A * mixedImage G Y * A) a a - 2 * mixedImage G Y a a -
      ∑ i, A a i * mixedImage G Y i i = 0 := by
  let r := ℓ Y
  let p := loadForm G *ᵥ r
  let J := TriangleForest.onesMatrix V
  have la : ℓ A = (14 : ℚ) • (1 : V → ℚ) := even_adj_one h
  have le : ℓ (endpoints V p) a = 99 * p a + ∑ i, p i := by
    rw [loads_apply]
    change (∑ j, (p a + p j)) = _
    rw [sum_add_distrib,sum_const,card_univ,h.card,nsmul_eq_mul]
    norm_num
  have ya : ℓ (Y * A) = (14 : ℚ) • r := by
    rw [loads_mul,la,mulVec_smul]
    rfl
  have lw : ℓ (mixedImage G Y) a = 24 * r a - ((A *ᵥ r) a + 14 * r a) - 28 * (A *ᵥ r) a +
      (99 * p a + ∑ i, p i) := by
    have e : ℓ (A * Y * A) = (14 : ℚ) • (A *ᵥ r) := by
      rw [Matrix.mul_assoc,loads_mul,ya,mulVec_smul]
    rw [mixed_image_apply,map_add,map_sub,map_sub,map_smul,map_smul,map_add,loads_mul,ya,e,
      Pi.add_apply,le]
    change 24 * r a - ((A *ᵥ r) a + 14 * r a) - 2 * (14 * (A *ᵥ r) a) + _ = _
    ring
  have ay (i : V) : (Y * A) i i = (A * Y) i i := (symm_adj q.symm i i).symm
  have dw (i : V) : mixedImage G Y i i = -4 * r i + 2 * p i := by
    rw [mixed_image_apply]
    change 24 * Y i i - ((A * Y) i i + (Y * A) i i) - 2 * (A * Y * A) i i + (p i + p i) = _
    rw [q.diag,ay]
    linear_combination (-2 : ℚ) * q.load i
  have pa (i : V) : p i = 3/8 * (A *ᵥ r) i - r i / 2 - (∑ j, r j) / 36 := mixed_load_apply r i
  have sp : (∑ i, p i) = 2 * ∑ i, r i := by
    simp only [pa,sum_sub_distrib,← mul_sum,← sum_div,mixed_sum_adj h,sum_const,card_univ,h.card,
      nsmul_eq_mul]
    push_cast
    ring
  have ap : (A *ᵥ p) a = 3/8 * (12 * r a - (A *ᵥ r) a + 2 * ∑ i, r i) - (A *ᵥ r) a / 2 -
      14 * (∑ i, r i) / 36 := by
    have e : p = (3/8 : ℚ) • (A *ᵥ r) - (1/2 : ℚ) • r - ((∑ i, r i) / 36) • (1 : V → ℚ) := by
      funext i
      rw [pa]
      simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
      ring
    rw [e,mulVec_sub,mulVec_sub,mulVec_smul,mulVec_smul,mulVec_smul,even_adj_twice h,even_adj_one h]
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,Pi.add_apply,smul_eq_mul]
    ring
  have dd : (∑ i, A a i * mixedImage G Y i i) = -4 * (A *ᵥ r) a + 2 * (A *ᵥ p) a := by
    simp only [dw,mul_add,sum_add_distrib,mulVec,dotProduct,mul_sum]
    congr 1 <;> exact sum_congr rfl fun i _ => by ring
  have cw : (A * mixedImage G Y * A) a a = 24 * (A * Y * A) a a -
      (24 * (A * Y) a a - 2 * (A * Y * A) a a + 4 * (A *ᵥ r) a) -
        2 * (-24 * (A * Y) a a + (A * Y * A) a a + 48 * r a - 4 * (A *ᵥ r) a + 4 * ∑ i, r i) +
          28 * (A *ᵥ p) a := by
    have sq := adjMatrix_sq_rat h
    have left (X : Matrix V V ℚ) : A * (A * X) = (12 : ℚ) • X - A * X + (2 : ℚ) • (J * X) := by
      rw [← Matrix.mul_assoc,sq,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
        Matrix.one_mul]
    have right (X : Matrix V V ℚ) : X * A * A = (12 : ℚ) • X - X * A + (2 : ℚ) • (X * J) := by
      rw [Matrix.mul_assoc,sq,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,
        Matrix.mul_one]
    have row : (A * Y * J) a a = (A *ᵥ r) a := by rw [loads_ones,loads_mul]
    have col : (J * (Y * A)) a a = (A *ᵥ r) a := by
      rw [← row,loads_ones,loads_apply,Matrix.mul_apply]
      refine sum_congr rfl fun k _ => ?_
      rw [← symm_adj q.symm k a]
      exact one_mul _
    have all : (J * (Y * J)) a a = ∑ i, r i := by
      rw [Matrix.mul_apply]
      exact sum_congr rfl fun k _ => by rw [loads_ones]; exact one_mul _
    have e1 : A * (A * Y) * A = (12 : ℚ) • (Y * A) - A * Y * A + (2 : ℚ) • (J * (Y * A)) := by
      rw [left,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc J]
    have e2 : A * (Y * A) * A = (12 : ℚ) • (A * Y) - A * Y * A + (2 : ℚ) • (A * Y * J) := by
      rw [← Matrix.mul_assoc,right]
    have e3 : A * (A * Y * A) * A = (12 : ℚ) • ((12 : ℚ) • Y - Y * A + (2 : ℚ) • (Y * J)) -
        ((12 : ℚ) • (A * Y) - A * Y * A + (2 : ℚ) • (A * Y * J)) +
          (2 : ℚ) • ((12 : ℚ) • (J * Y) - J * (Y * A) + (2 : ℚ) • (J * (Y * J))) := by
      rw [Matrix.mul_assoc A Y A,left,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,
        Matrix.smul_mul,right,← Matrix.mul_assoc A Y A,right,Matrix.mul_assoc J,right,
        Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul]
    have e4 : (A * endpoints V p * A) a a = 28 * (A *ᵥ p) a := by
      have k (j : V) : (A * endpoints V p) a j = (A *ᵥ p) a + 14 * p j := by
        rw [Matrix.mul_apply]
        change (∑ i, A a i * (p i + p j)) = _
        simp only [mul_add,sum_add_distrib,← sum_mul]
        have s := congrFun la a
        rw [loads_apply] at s
        rw [s]
        change _ = (∑ i, A a i * p i) + _
        simp
      rw [Matrix.mul_apply]
      simp only [k,add_mul,sum_add_distrib,← mul_sum]
      have s := congrFun la a
      rw [loads_apply] at s
      have s' : (∑ j, A j a) = 14 := by
        rw [sum_congr rfl fun j _ => adj_flip_rat j a,s]
        simp
      have s'' : (∑ j, 14 * p j * A j a) = 14 * (A *ᵥ p) a := by
        change _ = 14 * ∑ j, A a j * p j
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by rw [adj_flip_rat j a]; ring
      rw [s',s'']
      ring
    have w : A * mixedImage G Y * A = (24 : ℚ) • (A * Y * A) - (A * (A * Y) * A + A * (Y * A) * A) -
        (2 : ℚ) • (A * (A * Y * A) * A) + A * endpoints V p * A := by
      rw [mixed_image_apply]
      simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.add_mul,Matrix.sub_mul,
        Matrix.smul_mul]
      rfl
    rw [w,e1,e2,e3]
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    rw [e4,row,col,all,ay,q.diag,show (Y * J) a a = r a from loads_ones Y a a,
      symmetric_load q.symm a a]
    ring
  have t : (A * Y) a a + (A * Y * A) a a = 2 * r a := q.load a
  rw [lw,dw a,cw,dd,ap,sp,pa a]
  linear_combination (24 : ℚ) * t

def evenCover (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (g : V → ℚ) : Matrix V V ℚ :=
  endpoints V g + G.adjMatrix ℚ * Matrix.diagonal g * G.adjMatrix ℚ

lemma even_cover_apply (g : V → ℚ) (i j : V) :
    evenCover G g i j = g i + g j + ∑ a, A a i * A a j * g a := by
  unfold evenCover
  rw [Matrix.add_apply,Matrix.mul_apply]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_diagonal,adj_flip_rat i a]
  ring

lemma even_cover_circuit (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (g : V → ℚ) :
    evenCover G g x y = g x + g y + (g u + g v) := by
  rw [even_cover_apply]
  congr 1
  have t (a : V) : A a x * A a y * g a = if a ∈ ({u,v} : Finset V) then g a else 0 := by
    rw [← w.parents h]
    by_cases p : G.Adj a x
    · by_cases q : G.Adj a y
      · rw [ite_eq_left (Diagonal.mem_common.mpr ⟨p.symm,q.symm⟩)]; simp [p,q]
      · rw [ite_eq_right fun m => q (Diagonal.mem_common.mp m).2.symm]; simp [q]
    · rw [ite_eq_right fun m => p (Diagonal.mem_common.mp m).1.symm]; simp [p]
  simp only [t]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_pair w.2.1]

lemma even_cover_diag (g : V → ℚ) (i : V) : evenCover G g i i = 2 * g i + (A *ᵥ g) i := by
  rw [even_cover_apply]
  have t (a : V) : A a i * A a i * g a = A i a * g a := by
    rw [adj_flip_rat i a]
    rcases adj_cases (G := G) a i with c|c <;> rw [c.2] <;> ring
  simp only [t]
  change _ + ∑ a, A i a * g a = _ + ∑ a, A i a * g a
  ring

lemma even_cover_pair (h : G.IsSRGWith 99 14 1 2) (q : EvenClass G Y) (g : V → ℚ) :
    entryPair (evenCover G g) (mixedImage G Y) =
      ∑ i, evenCover G g i i * mixedImage G Y i i := by
  let W := mixedImage G Y
  have s : W.IsSymm := even_image_symm q.symm
  have a : entryPair (evenCover G g) W = ∑ a, g a * (2 * ℓ W a + (A * W * A) a a) := by
    rw [evenCover,entry_add,endpoint_loads g s,entry_right,entry_left,
      TriangleForest.adjMatrix_transpose,← Matrix.mul_assoc]
    have k : entryPair (Matrix.diagonal g) (A * W * A) = ∑ a, g a * (A * W * A) a a := by
      unfold entryPair
      refine sum_congr rfl fun a _ => ?_
      rw [sum_eq_single a]
      · rw [Matrix.diagonal_apply_eq]
      · intro b _ n
        rw [Matrix.diagonal_apply_ne _ n.symm,zero_mul]
      · simp
    rw [k,dotProduct,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  have b : (∑ i, evenCover G g i i * W i i) =
      ∑ a, g a * (2 * W a a + ∑ i, A a i * W i i) := by
    have k : (∑ i, (A *ᵥ g) i * W i i) = ∑ a, g a * ∑ i, A a i * W i i := by
      simp only [mulVec,dotProduct,sum_mul,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by rw [adj_flip_rat i a]; ring
    simp only [even_cover_diag,add_mul,sum_add_distrib,mul_add,k]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  change entryPair (evenCover G g) W = ∑ i, evenCover G g i i * W i i
  rw [a,b,← sub_eq_zero,← sum_sub_distrib]
  refine sum_eq_zero fun a _ => ?_
  linear_combination g a * even_vertex_zero h q a

lemma even_far_split (X W : Matrix V V ℚ) : evenFar G X W =
    entryPair X W - (∑ i, X i i * W i i) - ∑ i, ∑ j, A i j * (X i j * W i j) := by
  rw [even_far_gap,entryPair,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have t (j : V) : evenGap G i j * (X i j * W i j) =
      X i j * W i j - (if i = j then X i j * W i j else 0) - A i j * (X i j * W i j) := by
    rw [even_gap_value]
    split <;> ring
  simp only [t,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte]

lemma even_tip_pair (g : V → ℚ) (W : Matrix V V ℚ) :
    (∑ a, g a * entryPair (tipMark G a) W) = ∑ i, ∑ j, A i j * (evenCover G g i j * W i j) := by
  simp only [entryPair,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have t (a : V) : g a * (tipMark G a i j * W i j) = A i j * W i j *
      ((if i = a then g a else 0) + (if j = a then g a else 0) + A a i * A a j * g a) := by
    change g a * (A i j * ((if i = a then 1 else 0) + (if j = a then 1 else 0) + A a i * A a j) *
      W i j) = _
    split <;> split <;> ring
  rw [sum_congr rfl fun a _ => t a,← mul_sum,sum_add_distrib,sum_add_distrib,sum_ite_eq,
    sum_ite_eq,ite_eq_left (mem_univ i),ite_eq_left (mem_univ j),even_cover_apply]
  ring

theorem even_star_sum (h : G.IsSRGWith 99 14 1 2) (q : EvenClass G Y) (g : V → ℚ) :
    aroundSum G (fun x u y v => mixedForm G (squareMark x u y v) Y * (g x + g y + g u + g v)) =
      -8 * ∑ a, g a * mixedForm G (tipMark G a) Y := by
  let W := mixedImage G Y
  have s : W.IsSymm := even_image_symm q.symm
  let F (x u y v : V) : ℚ := W x y * (g x + g y + (g u + g v))
  have a : aroundSum G (fun x u y v =>
      mixedForm G (squareMark x u y v) Y * (g x + g y + g u + g v)) =
      aroundSum G (fun x u y v => 2 * F x u y v + 2 * F u y v x) :=
    even_congr fun x u y v _ => by
      rw [square_mark_form,show mixedImage G Y y x = mixedImage G Y x y from s.apply x y,
        show mixedImage G Y v u = mixedImage G Y u v from s.apply u v]
      simp only [F,W]
      ring
  have b : aroundSum G F = 2 * evenFar G (evenCover G g) W := by
    have t := around_diagonal h fun x y => evenCover G g x y * W x y
    have k : aroundSum G F = aroundSum G (fun x _ y _ => evenCover G g x y * W x y) :=
      even_congr fun x u y v w => by
        rw [even_cover_circuit h w]
        simp only [F]
        ring
    rw [k,t]
    rfl
  have c := even_far_split (G := G) (evenCover G g) W
  rw [even_cover_pair h q g,sub_self,zero_sub,← even_tip_pair] at c
  have r := around_rot (G := G) F
  rw [a]
  simp only [around_add,around_scale]
  rw [r,b,c]
  change _ = -8 * ∑ a, g a * entryPair (tipMark G a) W
  ring

lemma even_square_class (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    EvenClass G (squareMark x u y v) := by
  refine ⟨square_mark_symm x u y v,fun i => ?_,fun i => ?_⟩
  · have z {a b : V} (n : a ≠ b) : Matrix.single a b (1 : ℚ) i i = 0 :=
      Matrix.single_apply_of_ne _ _ _ _ _ fun p => n (p.1.trans p.2.symm)
    unfold squareMark
    rw [Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,z w.1,z w.1.symm,z w.2.1,z w.2.1.symm]
    norm_num
  · have a (p q : V) : (A * evenPair p q) i i = A i p * (if i = q then 1 else 0) +
        A i q * if i = p then 1 else 0 := by
      have t (b c : V) := sandwich_entry A (1 : Matrix V V ℚ) i i b c
      simp only [Matrix.mul_one,Matrix.one_apply] at t
      unfold evenPair
      rw [Matrix.mul_add,Matrix.add_apply,t,t,if_congr (eq_comm (a := q)) rfl rfl,
        if_congr (eq_comm (a := p)) rfl rfl]
    have o {p q : V} (n : ¬ G.Adj p q) : (A * evenPair p q) i i = 0 := by
      rw [a]
      by_cases c : i = q
      · subst i
        by_cases e : q = p
        · subst q; simp
        · simp [e,show ¬ G.Adj q p from fun k => n k.symm]
      · by_cases e : i = p
        · subst i; simp [c,n]
        · simp [c,e]
    have k : ℓ (squareMark x u y v) i = (if i = x then 1 else 0) + (if i = y then 1 else 0) +
        (if i = u then 1 else 0) + if i = v then 1 else 0 := by
      rw [even_square_load]
      simp only [Pi.add_apply,Pi.single_apply]
    rw [k,even_square_split,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Matrix.add_apply,
      o (w.missing h),o (w.rot.missing h),even_pair_cross,even_pair_cross]
    linear_combination 2 * apex_pair h w i + 2 * apex_pair h w.rot i

lemma even_tip_class (h : G.IsSRGWith 99 14 1 2) (a : V) : EvenClass G (tipMark G a) := by
  let K := tipMark G a
  have ks : K.IsSymm := tip_mark_symm a
  have kv (i j : V) : K i j =
      A i j * ((if i = a then 1 else 0) + (if j = a then 1 else 0) + A a i * A a j) := rfl
  refine ⟨tip_mark_symm a,fun i => ?_,fun i => ?_⟩
  · change K i i = 0
    rw [kv,show A i i = 0 by simp,zero_mul]
  have l2 : (A * K) i i = ℓ K i := by
    rw [Matrix.mul_apply,loads_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [ks.apply i j,kv,← mul_assoc,adj_square_rat]
  have l3 : (A * K * A) i i = 14 * (if i = a then 1 else 0) + 2 * A i a := by
    have e (k j : V) : A i j * K j k * A k i = (if j = a then A i j * (A j k * A k i) else 0) +
        (if k = a then A k i * (A i j * A j k) else 0) +
          (if i = a then 1 else 0) * (A i j * (A i j * (A j k * A k i))) := by
      have third : A i j * A j k * A k i * (A a j * A a k) =
          (if i = a then 1 else 0) * (A i j * (A i j * (A j k * A k i))) := by
        rcases adj_cases (G := G) j k with c|c
        · rw [c.2]; ring
        rcases adj_cases (G := G) i j with d|d
        · rw [d.2]; ring
        rcases adj_cases (G := G) k i with g|g
        · rw [g.2]; ring
        rw [c.2,d.2,g.2]
        by_cases r : i = a
        · subst a
          rw [d.2,adj_flip_rat i k,g.2,ite_eq_left rfl]
          norm_num
        · rw [ite_eq_right r]
          have n : ¬ (G.Adj a j ∧ G.Adj a k) := fun p =>
            r (Diagonal.unique h c.1 d.1.symm g.1 p.1.symm p.2.symm)
          rcases adj_cases (G := G) a j with p|p
          · rw [p.2]; ring
          rcases adj_cases (G := G) a k with q|q
          · rw [q.2]; ring
          exact (n ⟨p.1,q.1⟩).elim
      rw [kv]
      have o : A i j * (A j k * ((if j = a then 1 else 0) + (if k = a then 1 else 0) +
          A a j * A a k)) * A k i = A i j * A j k * A k i * (if j = a then 1 else 0) +
            A i j * A j k * A k i * (if k = a then 1 else 0) +
              A i j * A j k * A k i * (A a j * A a k) := by ring
      rw [o,third]
      split <;> split <;> ring
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply,sum_mul]
    simp only [e,sum_add_distrib,sum_ite_eq',← ite_sum_zero,mem_univ,↓reduceIte,← mul_sum]
    have p1 : A i a * (∑ k, A a k * A k i) = A i a := by
      rw [adj_flip_rat i a]
      exact face_tip_common h a i
    have p2 : A a i * (∑ k, A i k * A k a) = A i a := by
      rw [adj_flip_rat a i]
      exact face_tip_common h i a
    have p3 : (∑ k, ∑ j, A i j * (A i j * (A j k * A k i))) = 14 := by
      rw [sum_comm,← degree_sum h i]
      refine sum_congr rfl fun j _ => ?_
      have t := face_tip_common h j i
      rw [← mul_sum,← mul_sum,adj_flip_rat i j,t,adj_square_rat]
    rw [p1,p2,p3]
    ring
  change (A * K) i i + (A * K * A) i i = 2 * ℓ K i
  rw [l2,l3,tip_form_load h,adj_flip_rat a i]
  ring

lemma even_form_comm (p : X.IsSymm) (q : Y.IsSymm) : mixedForm G X Y = mixedForm G Y X := by
  have a : entryPair X (shift G Y) = entryPair Y (shift G X) := by
    rw [entry_trace p,← shift_pairing,entry_trace q,trace_mul_comm]
  have b : entryPair X (A * Y * A) = entryPair Y (A * X * A) := by
    rw [← sandwich_apply,← sandwich_apply,entry_comm Y,dual_pair,sandwich_dual]
  have c : (loadForm G *ᵥ ℓ Y) ⬝ᵥ ℓ X = (loadForm G *ᵥ ℓ X) ⬝ᵥ ℓ Y := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,mixed_load_transpose]
  rw [shift_apply,shift_apply,entry_add_right (A * Y + Y * A),entry_add_right (A * X + X * A),
    entry_comm Y X] at a
  rw [mixed_form_value p,mixed_form_value q,b,c,entry_comm Y X]
  linear_combination -a

lemma even_image_adj (h : G.IsSRGWith 99 14 1 2) : mixedImage G A = 0 := by
  have sq := adjMatrix_sq_rat h
  have e : endpoints V (loadForm G *ᵥ ℓ A) = (56 : ℚ) • TriangleForest.onesMatrix V := by
    ext i j
    have k (i : V) : (loadForm G *ᵥ ℓ A) i = 28 := by
      have l (i : V) : ℓ A i = 14 := by rw [loads_apply]; exact degree_sum h i
      have m : (A *ᵥ ℓ A) i = 196 := by
        change (∑ j, A i j * ℓ A j) = 196
        simp only [l]
        rw [← sum_mul,degree_sum h]
        norm_num
      rw [mixed_load_apply,m]
      simp only [l,sum_const,card_univ,h.card,nsmul_eq_mul]
      norm_num
    change (loadForm G *ᵥ ℓ A) i + (loadForm G *ᵥ ℓ A) j = 56 * 1
    rw [k,k]
    norm_num
  rw [mixed_image_apply,e,sq,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,sq,ones_adj_mul h]
  module

lemma even_tip_sum (h : G.IsSRGWith 99 14 1 2) (a : V) :
    (∑ b, mixedForm G (tipMark G b) (tipMark G a)) = 0 := by
  have t : (∑ b, (1 : ℚ) * entryPair (tipMark G b) (mixedImage G (tipMark G a))) =
      entryPair ((3 : ℚ) • A) (mixedImage G (tipMark G a)) := by
    rw [even_tip_pair (fun _ => 1)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have n : A i j * evenCover G (fun _ => 1) i j = 3 * A i j := by
      rw [even_cover_apply]
      have k := face_tip_common h i j
      have s : (∑ a, A a i * A a j * 1) = ∑ k, A i k * A k j :=
        sum_congr rfl fun a _ => by rw [adj_flip_rat i a]; ring
      rw [s]
      linear_combination k
    rw [← mul_assoc,n]
    rfl
  simp only [one_mul] at t
  change (∑ b, entryPair (tipMark G b) (mixedImage G (tipMark G a))) = 0
  have s := even_form_comm (G := G) (X := A) (Y := tipMark G a)
    TriangleForest.adjMatrix_transpose (tip_mark_symm a)
  have z : mixedForm G (tipMark G a) A = 0 := by
    rw [mixedForm,even_image_adj h]
    simp [entryPair]
  rw [t,entry_smul]
  change 3 * mixedForm G A (tipMark G a) = 0
  rw [s,z,mul_zero]

lemma even_around_sum {ι : Type*} (s : Finset ι) (F : ι → V → V → V → V → ℚ) :
    aroundSum G (fun x u y v => ∑ i ∈ s, F i x u y v) = ∑ i ∈ s, aroundSum G (F i) := by
  simp only [around_walks]
  exact sum_comm

theorem even_cross (h : G.IsSRGWith 99 14 1 2) :
    evenDouble G (fun x u y v c d e f => mixedForm G (squareMark x u y v) (squareMark c d e f) *
      (2 * ((loadForm G *ᵥ ℓ (squareMark c d e f)) ⬝ᵥ ℓ (squareMark x u y v)))) =
      64 * (3/4 * (∑ a, ∑ b, A a b * mixedForm G (tipMark G a) (tipMark G b)) -
        ∑ a, mixedForm G (tipMark G a) (tipMark G a)) := by
  let m (a b : V) : ℚ := 2 * loadForm G a b
  let Γ (a : V) (Y : Matrix V V ℚ) : ℚ := mixedForm G (tipMark G a) Y
  have mv (a b : V) : m a b = 3/4 * A a b - (if a = b then 1 else 0) - 1/18 := by
    change 2 * (3/8 * A a b - 1/2 * (1 : Matrix V V ℚ) a b - 1/36 * 1) = _
    rw [Matrix.one_apply]
    ring
  have gv (a c d e f : V) : 2 * (loadForm G *ᵥ ℓ (squareMark c d e f)) a =
      m a c + m a e + m a d + m a f := by
    change 2 * (loadForm G a ⬝ᵥ ℓ (squareMark c d e f)) = _
    rw [even_load_dot]
    simp only [m]
    ring
  have one {c d e f : V} (l : circuit G c d e f) : aroundSum G (fun x u y v =>
      mixedForm G (squareMark x u y v) (squareMark c d e f) *
        (2 * ((loadForm G *ᵥ ℓ (squareMark c d e f)) ⬝ᵥ ℓ (squareMark x u y v)))) =
      ∑ a, -8 * (mixedForm G (squareMark c d e f) (tipMark G a) *
        (m a c + m a e + m a d + m a f)) := by
    have t := even_star_sum h (even_square_class h l)
      fun a => 2 * (loadForm G *ᵥ ℓ (squareMark c d e f)) a
    refine (even_congr fun x u y v _ => ?_).trans (t.trans ?_)
    · rw [even_load_dot]
      ring
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [gv,even_form_comm (tip_mark_symm a) (square_mark_symm c d e f)]
    ring
  have two (a : V) : aroundSum G (fun c d e f => -8 * (mixedForm G (squareMark c d e f)
      (tipMark G a) * (m a c + m a e + m a d + m a f))) =
        64 * ∑ b, m a b * Γ b (tipMark G a) := by
    rw [around_scale (-8) fun c d e f => mixedForm G (squareMark c d e f)
      (tipMark G a) * (m a c + m a e + m a d + m a f),even_star_sum h (even_tip_class h a) (m a)]
    ring
  have three (a : V) : (∑ b, m a b * Γ b (tipMark G a)) =
      3/4 * (∑ b, A a b * Γ a (tipMark G b)) - Γ a (tipMark G a) := by
    have t (b : V) : m a b * Γ b (tipMark G a) = 3/4 * (A a b * Γ a (tipMark G b)) -
        (if a = b then Γ b (tipMark G a) else 0) - 1/18 * Γ b (tipMark G a) := by
      have s : Γ b (tipMark G a) = Γ a (tipMark G b) :=
        even_form_comm (tip_mark_symm b) (tip_mark_symm a)
      rw [mv,← s]
      split <;> ring
    simp only [t,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,↓reduceIte]
    rw [show (∑ b, Γ b (tipMark G a)) = 0 from even_tip_sum h a]
    ring
  unfold evenDouble
  rw [even_comm,even_congr fun c d e f l => one l,even_around_sum]
  simp only [two,three,← mul_sum,sum_sub_distrib]
  rfl

omit [Fintype V] in
lemma even_square_turn (x u y v : V) : squareMark u y v x = squareMark x u y v := by
  unfold squareMark
  abel

lemma even_square_entry (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    mixedImage G (squareMark x u y v) x y = 365/18 := by
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  have nxy := w.missing h
  have p (i : V) (t : A i x + A i y + A i u + A i v = 2) (s : ℓ (squareMark x u y v) i = 1) :
      (loadForm G *ᵥ ℓ (squareMark x u y v)) i = 5/36 := by
    have o : (∑ j, ℓ (squareMark x u y v) j) = 4 := by
      have k := even_load_dot (fun _ => 1) x u y v
      simp only [dotProduct,one_mul] at k
      rw [k]
      norm_num
    have m : (A *ᵥ ℓ (squareMark x u y v)) i = 2 := by
      rw [← t]
      exact even_load_dot (A i) x u y v
    rw [mixed_load_apply,m,s,o]
    norm_num
  have px : (loadForm G *ᵥ ℓ (squareMark x u y v)) x = 5/36 := by
    refine p x ?_ ?_
    · simp [nxy,xu,vx.symm]
      norm_num
    · rw [even_square_load]
      simp [xy,xu.ne,vx.ne.symm]
  have py : (loadForm G *ᵥ ℓ (squareMark x u y v)) y = 5/36 := by
    refine p y ?_ ?_
    · simp [show ¬ G.Adj y x from fun k => nxy k.symm,uy.symm,yv]
      norm_num
    · rw [even_square_load]
      simp [xy.symm,uy.ne.symm,yv.ne]
  rw [mixed_image_apply]
  change 24 * squareMark x u y v x y - (A * squareMark x u y v + squareMark x u y v * A) x y -
    2 * (A * squareMark x u y v * A) x y + ((loadForm G *ᵥ ℓ (squareMark x u y v)) x +
      (loadForm G *ᵥ ℓ (squareMark x u y v)) y) = _
  have a : squareMark x u y v x y = 1 := by
    simp [squareMark,xy.symm,xu.ne.symm,vx.ne]
  have b : (A * squareMark x u y v + squareMark x u y v * A) x y = 0 := by
    have k : A * squareMark x u y v + squareMark x u y v * A =
        (A * evenPair x y + evenPair x y * A) + (A * evenPair u v + evenPair u v * A) := by
      rw [even_square_split,Matrix.mul_add,Matrix.add_mul]
      abel
    rw [k,Matrix.add_apply,even_pair_steps,even_pair_steps]
    simp [xy,xy.symm,xu.ne,vx.ne.symm,uy.ne.symm,yv.ne]
  have c : (A * squareMark x u y v * A) x y = 2 := by
    rw [even_square_split,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,even_pair_cross,
      even_pair_cross]
    simp [nxy,xu,vx.symm,uy.symm,yv]
    norm_num
  rw [a,b,c,px,py]
  norm_num

lemma square_self (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    mixedForm G (squareMark x u y v) (squareMark x u y v) = 730/9 := by
  have s := even_image_symm (G := G) (square_mark_symm x u y v)
  have a := even_square_entry h w
  have b := even_square_entry h w.rot
  rw [even_square_turn] at b
  rw [square_mark_form,s.apply x y,s.apply u v,a,b]
  norm_num

lemma even_form_split (p : X.IsSymm) (Y : Matrix V V ℚ) : mixedForm G X Y =
    2 * entryPair X (evenMove G Y) + 2 * ((loadForm G *ᵥ ℓ Y) ⬝ᵥ ℓ X) := by
  rw [mixed_form_value p,even_move_apply,entry_sub_right,entry_sub_right,entry_smul_right,
    entry_smul_right]
  ring

theorem even_load_total (h : G.IsSRGWith 99 14 1 2) : evenDouble G (fun x u y v c d e f =>
    (2 * ((loadForm G *ᵥ ℓ (squareMark c d e f)) ⬝ᵥ ℓ (squareMark x u y v))) ^ 2) =
      256798080 := by
  unfold evenDouble
  rw [even_comm,even_congr fun c d e f l => (even_row_load h l).trans (mul_one (15440 : ℚ)).symm,
    around_scale 15440 fun _ _ _ _ => 1,around_count h]
  norm_num

theorem square_pairs (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (fun x u y v => aroundSum G (fun c d e f =>
      mixedForm G (squareMark x u y v) (squareMark c d e f) ^ 2)) ≤
        1562520960 - 11520 * ((prismPairs G).card : ℚ) + 512 * (∑ w : Walk G, met w) +
          768 * aroundSum G (fun x _ y _ => ((cubeSets G x y).card : ℚ)) := by
  let E (x u y v c d e f : V) : ℚ :=
    entryPair (squareMark x u y v) (evenMove G (squareMark c d e f)) ^ 2
  let R (x u y v c d e f : V) : ℚ :=
    2 * ((loadForm G *ᵥ ℓ (squareMark c d e f)) ⬝ᵥ ℓ (squareMark x u y v))
  let K (x u y v c d e f : V) : ℚ := mixedForm G (squareMark x u y v) (squareMark c d e f)
  have t : evenDouble G (fun x u y v c d e f => K x u y v c d e f ^ 2) =
      evenDouble G (fun x u y v c d e f => 4 * E x u y v c d e f +
        2 * (K x u y v c d e f * R x u y v c d e f) + -1 * R x u y v c d e f ^ 2) :=
    even_double_congr fun x u y v c d e f _ _ => by
      have s : K x u y v c d e f = 2 * entryPair (squareMark x u y v)
          (evenMove G (squareMark c d e f)) + R x u y v c d e f :=
        even_form_split (square_mark_symm x u y v) _
      rw [s]
      simp only [E]
      ring
  have a : evenDouble G E ≤ _ := even_form_total h
  have b : evenDouble G (fun x u y v c d e f => K x u y v c d e f * R x u y v c d e f) = _ :=
    even_cross h
  have c : evenDouble G (fun x u y v c d e f => R x u y v c d e f ^ 2) = _ := even_load_total h
  have s : (∑ a, mixedForm G (tipMark G a) (tipMark G a)) = 27720 := by
    simp only [tip_self h,sum_const,card_univ,h.card,nsmul_eq_mul]
    norm_num
  rw [tip_adjacent h,s] at b
  change evenDouble G (fun x u y v c d e f => K x u y v c d e f ^ 2) ≤ _
  rw [t,even_double_add,even_double_add,even_double_scale 4 E,
    even_double_scale 2 fun x u y v c d e f => K x u y v c d e f * R x u y v c d e f,
    even_double_scale (-1) fun x u y v c d e f => R x u y v c d e f ^ 2,b,c]
  linarith only [a]

end Conway99.Correspondence
