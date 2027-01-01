module

public import Conway99.PrismTrim

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs prism_count)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b e f k p r t : V} {X Y W : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "Q" => trim G
local notation "Θ" => thinProjection G
local notation "O" => opposite G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma common_three (h : G.IsSRGWith 99 14 1 2) (n : x ≠ y)
    (xa : G.Adj x a) (ya : G.Adj y a) (xb : G.Adj x b) (yb : G.Adj y b)
    (xc : G.Adj x e) (yc : G.Adj y e) (ab : a ≠ b) (ac : a ≠ e) (bc : b ≠ e) : False := by
  have s : ({a,b,e} : Finset V) ⊆ Diagonal.common G x y := by
    intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact Diagonal.mem_common.mpr ⟨xa,ya⟩
    · exact Diagonal.mem_common.mpr ⟨xb,yb⟩
    · exact Diagonal.mem_common.mpr ⟨xc,yc⟩
  have c := card_le_card s
  rw [card_insert_of_notMem (by simp [ab,ac]),card_insert_of_notMem (by simp [bc]),
    card_singleton,Diagonal.card_common] at c
  by_cases g : G.Adj x y
  · rw [h.of_adj _ _ g] at c; omega
  · rw [h.of_not_adj n g] at c; omega

lemma tip_single {c d s : V} (q : ∀ p r k, G.Adj p r → G.Adj r k → G.Adj p k → G.Adj p x →
    G.Adj r y → G.Adj r u → G.Adj k v → p = c ∧ r = d ∧ k = s) : tipWalk G x u y v ≤ 1 := by
  have o (i j : V) : A i j = 0 ∨ G.Adj i j ∧ A i j = 1 := by
    rw [_root_.SimpleGraph.adjMatrix_apply]
    by_cases a : G.Adj i j
    · exact Or.inr ⟨a,ite_eq_left a⟩
    · exact Or.inl (ite_eq_right a)
  have t (p r k : V) : A p r * A r k * A p k * (edgeWalk G x y p r * edgeWalk G u v r k) ≤
      if p = c then if r = d then if k = s then 1 else 0 else 0 else 0 := by
    have n : (0 : ℚ) ≤ if p = c then if r = d then if k = s then 1 else 0 else 0 else 0 := by
      split
      · split
        · split
          · exact zero_le_one
          · exact le_rfl
        · exact le_rfl
      · exact le_rfl
    unfold edgeWalk
    rcases o p r with a|⟨a,a'⟩
    · rw [a]; simpa only [zero_mul] using n
    rcases o r k with b|⟨b,b'⟩
    · rw [b]; simpa only [mul_zero,zero_mul] using n
    rcases o p k with c|⟨c,c'⟩
    · rw [c]; simpa only [mul_zero,zero_mul] using n
    rcases o p x with d|⟨d,d'⟩
    · rw [d]; simpa only [mul_zero,zero_mul] using n
    rcases o r y with e|⟨e,e'⟩
    · rw [e]; simpa only [mul_zero,zero_mul] using n
    rcases o r u with f|⟨f,f'⟩
    · rw [f]; simpa only [mul_zero,zero_mul] using n
    rcases o k v with g|⟨g,g'⟩
    · rw [g]; simpa only [mul_zero] using n
    obtain ⟨rfl,rfl,rfl⟩ := q p r k a b c d e f g
    rw [a',b',c',d',e',f',g',ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl]
    simp only [mul_one,le_refl]
  calc
    _ ≤ ∑ p, ∑ r, ∑ k, if p = c then if r = d then if k = s then (1 : ℚ) else 0 else 0 else 0 :=
      sum_le_sum fun p _ => sum_le_sum fun r _ => sum_le_sum fun k _ => t p r k
    _ = 1 := by
      rw [sum_eq_single c,sum_eq_single d,sum_eq_single s,ite_eq_left rfl,ite_eq_left rfl,
        ite_eq_left rfl]
      · exact fun k _ n => by rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_right n]
      · exact fun n => (n (mem_univ _)).elim
      · exact fun r _ n => sum_eq_zero fun k _ => by rw [ite_eq_left rfl,ite_eq_right n]
      · exact fun n => (n (mem_univ _)).elim
      · exact fun p _ n => sum_eq_zero fun r _ => sum_eq_zero fun k _ => ite_eq_right n
      · exact fun n => (n (mem_univ _)).elim

lemma tip_pair (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (l : circuit G v y r k)
    (s : G.Adj u r) : tipWalk G x u y v + tipWalk G v y r k ≤ 3 := by
  have uy := w.2.2.2.1
  have xu := w.2.2.1
  have yv := w.2.2.2.2.1
  have vx := w.2.2.2.2.2
  have yr := l.2.2.2.1
  have rk := l.2.2.2.2.1
  have kv := l.2.2.2.2.2
  have nxy : ¬ G.Adj x y := w.missing h
  have nuv : ¬ G.Adj u v := w.rot.missing h
  have nvr : ¬ G.Adj v r := l.missing h
  by_cases m : ∃ g, g ≠ u ∧ G.Adj g x ∧ G.Adj g r ∧ G.Adj g k
  · obtain ⟨g,gu,gx,gr,gk⟩ := m
    have second : tipWalk G v y r k ≤ 1 := by
      refine tip_single (c := y) (d := u) (s := r) fun p i j pi ij pj pv ir iy jk => ?_
      have iu : i = u := Diagonal.unique h yr iy.symm ir.symm uy.symm s.symm
      subst i
      have pc : p ∈ Diagonal.common G u v := Diagonal.mem_common.mpr ⟨pi.symm,pv.symm⟩
      rw [w.rot.parents h,mem_insert,mem_singleton] at pc
      rcases pc with rfl|rfl
      · exact ⟨rfl,rfl,Diagonal.unique h uy ij pj s yr⟩
      · have xk : p ≠ k := by
          rintro rfl
          exact w.1 (Diagonal.unique h s xu.symm rk uy yr.symm)
        exact (common_three h xk gx.symm gk.symm vx.symm kv pj jk.symm
          (fun e => nvr (e ▸ gr))
          (fun e => nxy (Diagonal.unique h s (e ▸ ij) gr.symm uy yr.symm ▸ gx.symm))
          (fun e => nuv (e ▸ ij))).elim
    linarith only [second,tip_two h w]
  · have first : tipWalk G x u y v ≤ 1 := by
      refine tip_single (c := u) (d := r) (s := y) fun p i j pi ij pj px iy iu jv => ?_
      have ir : i = r := Diagonal.unique h uy iu.symm iy.symm s yr
      subst i
      by_cases e : p = u
      · subst p
        exact ⟨rfl,rfl,Diagonal.unique h s pj ij uy yr.symm⟩
      have jc : j ∈ Diagonal.common G v r := Diagonal.mem_common.mpr ⟨jv.symm,ij⟩
      rw [l.parents h,mem_insert,mem_singleton] at jc
      rcases jc with rfl|rfl
      · exact (e (Diagonal.unique h yr pj.symm pi.symm uy.symm s.symm)).elim
      · exact (m ⟨p,e,px,pi,pj⟩).elim
    linarith only [first,tip_two h l]

lemma fourth (h : G.IsSRGWith 99 14 1 2) (ne : a ≠ b) (n : ¬ G.Adj a b)
    (e : G.Adj a i) (f : G.Adj i b) : ∃ j, circuit G a i b j := by
  obtain ⟨p,q,w⟩ := circuit_of_across h ((Diagonal.mem_across (G := G)).mpr ⟨ne,n⟩)
  have m : i ∈ Diagonal.common G a b := Diagonal.mem_common.mpr ⟨e,f.symm⟩
  rw [w.parents h,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact ⟨q,w⟩
  · exact ⟨p,w.rev⟩

lemma fourth_unique (h : G.IsSRGWith 99 14 1 2) (w : circuit G a i b j) (l : circuit G a i b k) :
    k = j := by
  have m : k ∈ Diagonal.common G a b := Diagonal.mem_common.mpr ⟨l.2.2.2.2.2.symm,l.2.2.2.2.1⟩
  rw [w.parents h,mem_insert,mem_singleton] at m
  exact m.resolve_left fun e => l.2.1 e.symm

def strip (G : _root_.SimpleGraph V) (x u y v r k : V) : Prop :=
  circuit G x u y v ∧ circuit G v y r k ∧ G.Adj u r

instance (x u y v r k : V) : Decidable (strip G x u y v r k) := by
  unfold strip; infer_instance

lemma strip_right (h : G.IsSRGWith 99 14 1 2) (x u y v : V) :
    (∑ r, ∑ k, if strip G x u y v r k then (1 : ℚ) else 0) =
      if circuit G x u y v then 1 else 0 := by
  by_cases w : circuit G x u y v
  · obtain ⟨r,ur,yr⟩ := Diagonal.triangle h w.2.2.2.1
    have vr : ¬ G.Adj v r := fun e => w.2.1
      (Diagonal.unique h yr w.2.2.2.1.symm ur.symm w.2.2.2.2.1 e.symm)
    have ne : v ≠ r := fun e => w.rot.missing h (e ▸ ur)
    obtain ⟨k,l⟩ := fourth h ne vr w.2.2.2.2.1.symm yr
    rw [ite_eq_left w,sum_eq_single r,sum_eq_single k]
    · exact ite_eq_left ⟨w,l,ur⟩
    · intro b _ n
      exact ite_eq_right fun s => n (fourth_unique h l s.2.1)
    · simp
    · intro b _ n
      exact sum_eq_zero fun k _ => ite_eq_right fun s =>
        n (Diagonal.unique h w.2.2.2.1 s.2.2 s.2.1.2.2.2.1 ur yr)
    · simp
  rw [ite_eq_right w]
  exact sum_eq_zero fun r _ => sum_eq_zero fun k _ => ite_eq_right fun s => w s.1

lemma strip_left (h : G.IsSRGWith 99 14 1 2) (v y r k : V) :
    (∑ x, ∑ u, if strip G x u y v r k then (1 : ℚ) else 0) =
      if circuit G v y r k then 1 else 0 := by
  by_cases l : circuit G v y r k
  · obtain ⟨u,yu,ru⟩ := Diagonal.triangle h l.2.2.2.1
    have uv : ¬ G.Adj u v := fun e => l.1
      (Diagonal.unique h yu l.2.2.1.symm e l.2.2.2.1 ru.symm)
    have ne : u ≠ v := fun e => l.missing h (e ▸ ru.symm)
    obtain ⟨x,w⟩ := fourth h ne uv yu.symm l.2.2.1.symm
    have w' : circuit G x u y v := w.rot.rot.rot
    rw [ite_eq_left l,sum_eq_single x,sum_eq_single u]
    · exact ite_eq_left ⟨w',l,ru.symm⟩
    · intro b _ n
      exact ite_eq_right fun s => n
        (Diagonal.unique h l.2.2.2.1 s.1.2.2.2.1.symm s.2.2.symm yu ru)
    · simp
    · intro b _ n
      refine sum_eq_zero fun i _ => ite_eq_right fun s => ?_
      have iu : i = u := Diagonal.unique h l.2.2.2.1 s.1.2.2.2.1.symm s.2.2.symm yu ru
      subst i
      exact n (fourth_unique h w s.1.rot)
    · simp
  rw [ite_eq_right l]
  exact sum_eq_zero fun r _ => sum_eq_zero fun k _ => ite_eq_right fun s => l s.2.1

def aroundSum (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (F : V → V → V → V → ℚ) : ℚ :=
  ∑ x, ∑ u, ∑ y, ∑ v, if circuit G x u y v then F x u y v else 0

lemma around_right (h : G.IsSRGWith 99 14 1 2) (F : V → V → V → V → ℚ) :
    aroundSum G F = ∑ q : V × V × V × V × V × V,
      if strip G q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 then
        F q.1 q.2.1 q.2.2.1 q.2.2.2.1 else 0 := by
  simp only [Fintype.sum_prod_type,aroundSum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun v _ => ?_
  have t := congrArg (F x u y v * ·) (strip_right h x u y v)
  simp only [mul_sum,mul_ite,mul_one,mul_zero] at t
  exact t.symm

lemma around_left (h : G.IsSRGWith 99 14 1 2) (F : V → V → V → V → ℚ) :
    aroundSum G F = ∑ q : V × V × V × V × V × V,
      if strip G q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 then
        F q.2.2.2.1 q.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 else 0 := by
  have t : aroundSum G F = ∑ q : V × V × V × V × V × V,
      if strip G q.2.2.2.2.1 q.2.2.2.2.2 q.2.1 q.1 q.2.2.1 q.2.2.2.1 then
        F q.1 q.2.1 q.2.2.1 q.2.2.2.1 else 0 := by
    simp only [Fintype.sum_prod_type,aroundSum]
    refine sum_congr rfl fun v _ => sum_congr rfl fun y _ => sum_congr rfl fun r _ =>
      sum_congr rfl fun k _ => ?_
    have t := congrArg (F v y r k * ·) (strip_left h v y r k)
    simp only [mul_sum,mul_ite,mul_one,mul_zero] at t
    exact t.symm
  rw [t]
  exact Fintype.sum_equiv
    { toFun := fun q => (q.2.2.2.2.1,q.2.2.2.2.2,q.2.1,q.1,q.2.2.1,q.2.2.2.1)
      invFun := fun q => (q.2.2.2.1,q.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2,q.1,q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

lemma around_rot (F : V → V → V → V → ℚ) :
    aroundSum G (fun x u y v => F u y v x) = aroundSum G F := by
  simp only [aroundSum,← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun q => (q.2.1,q.2.2.1,q.2.2.2,q.1)
      invFun := fun q => (q.2.2.2,q.1,q.2.1,q.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun q => ?_
  exact if_congr ⟨circuit.rot,fun w => w.rot.rot.rot⟩ rfl rfl

lemma around_rev (F : V → V → V → V → ℚ) :
    aroundSum G (fun x u y v => F x v y u) = aroundSum G F := by
  simp only [aroundSum,← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun q => (q.1,q.2.2.2,q.2.2.1,q.2.1)
      invFun := fun q => (q.1,q.2.2.2,q.2.2.1,q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun q => ?_
  exact if_congr ⟨circuit.rev,circuit.rev⟩ rfl rfl

lemma around_mono {F H : V → V → V → V → ℚ}
    (t : ∀ x u y v, circuit G x u y v → F x u y v ≤ H x u y v) : aroundSum G F ≤ aroundSum G H :=
  sum_le_sum fun x _ => sum_le_sum fun u _ => sum_le_sum fun y _ => sum_le_sum fun v _ => by
    split
    · next w => exact t x u y v w
    · exact le_rfl

lemma around_add (F H : V → V → V → V → ℚ) :
    aroundSum G (fun x u y v => F x u y v + H x u y v) = aroundSum G F + aroundSum G H := by
  simp only [aroundSum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun v _ => ?_
  split <;> simp

lemma around_scale (c : ℚ) (F : V → V → V → V → ℚ) :
    aroundSum G (fun x u y v => c * F x u y v) = c * aroundSum G F := by
  simp only [aroundSum,mul_sum,mul_ite,mul_zero]

lemma around_diagonal (h : G.IsSRGWith 99 14 1 2) (f : V → V → ℚ) :
    aroundSum G (fun x _ y _ => f x y) = 2 * ∑ x, ∑ y ∈ Diagonal.across G x, f x y := by
  rw [aroundSum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,mul_sum]
  symm
  refine Eq.trans (sum_congr rfl fun y m => ?_)
    (sum_subset (subset_univ (Diagonal.across G x)) fun y _ e => ?_)
  · obtain ⟨u,v,q⟩ := circuit_of_across h m
    have k (r s : V) : (if circuit G x r y s then f x y else 0) =
        (if r = u then if s = v then f x y else 0 else 0) +
          if r = v then if s = u then f x y else 0 else 0 := by
      by_cases w : circuit G x r y s
      · rcases common_pair h w q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · simp [w,q.2.1]
        · simp [w,q.2.1.symm]
      · have a : ¬ (r = u ∧ s = v) := fun e => w (e.1 ▸ e.2 ▸ q)
        have b : ¬ (r = v ∧ s = u) := fun e => w (e.1 ▸ e.2 ▸ q.rev)
        rw [ite_eq_right w]
        split_ifs <;> simp_all
    have o (i j : V) (c : ℚ) : (∑ r, ∑ s, if r = i then if s = j then c else 0 else 0) = c := by
      simp
    simp only [k,sum_add_distrib,o]
    ring
  · exact sum_eq_zero fun u _ => sum_eq_zero fun v _ => ite_eq_right fun w =>
      e ((Diagonal.mem_across (G := G)).mpr ⟨w.1,w.missing h⟩)

lemma around_count (h : G.IsSRGWith 99 14 1 2) : aroundSum G (fun _ _ _ _ => 1) = 16632 := by
  rw [around_diagonal h fun _ _ => 1]
  simp only [sum_const,Diagonal.count_across h,card_univ,h.card,nsmul_eq_mul]
  norm_num

theorem tip_total (h : G.IsSRGWith 99 14 1 2) : aroundSum G (tipWalk G) ≤ 24948 := by
  have a := around_right h (tipWalk G)
  have b := around_left h (tipWalk G)
  have c := around_right h (fun _ _ _ _ => 3)
  have s : aroundSum G (tipWalk G) + aroundSum G (tipWalk G) ≤ aroundSum G (fun _ _ _ _ => 3) := by
    nth_rewrite 1 [a]
    rw [b,c,← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    split
    · next w => exact tip_pair h w.1 w.2.1 w.2.2
    · norm_num
  have t := around_scale (G := G) 3 (fun _ _ _ _ => 1)
  simp only [mul_one] at t
  rw [t,around_count h] at s
  linarith only [s]

lemma tips_around :
    aroundSum G (fun x u y v => tipWalk G x u y v + tipWalk G x v y u + tipWalk G y u x v +
      tipWalk G y v x u + tipWalk G u y v x + tipWalk G u x v y + tipWalk G v y u x +
      tipWalk G v x u y) = 8 * aroundSum G (tipWalk G) := by
  let T := tipWalk G
  have r1 := around_rot (G := G) T
  have r2 := around_rot (G := G) fun x u y v => T u y v x
  have r3 := around_rot (G := G) fun x u y v => T y v x u
  have e0 := around_rev (G := G) T
  have e1 := around_rot (G := G) fun x u y v => T x v y u
  have e2 := around_rot (G := G) fun x u y v => T u x v y
  have e3 := around_rot (G := G) fun x u y v => T y u x v
  rw [around_add,around_add,around_add,around_add,around_add,around_add,around_add]
  simp only [T] at r1 r2 r3 e0 e1 e2 e3
  linarith only [r1,r2,r3,e0,e1,e2,e3]

theorem sandwich_tips (h : G.IsSRGWith 99 14 1 2) :
    entryNorm (Q ∘ₗ sandwich G ∘ₗ P) ≤
      36036 - 2 * ((prismPairs G).card : ℚ) + aroundSum G (tipWalk G) / 6 := by
  let R := Q ∘ₗ sandwich G ∘ₗ P
  let g (x y : V) : ℚ := entryPair (R (Matrix.single x y 1)) (R (Matrix.single x y 1))
  have z (x y : V) (m : y ∉ Diagonal.across G x) : g x y = 0 := by
    have o : P (Matrix.single x y 1) = 0 := by
      apply entry_zero
      rw [entry_trace ((sign_proj h).map_mem _).symm,sign_adjoint h,
        (sign_proj h).map_id _ ((sign_proj h).map_mem _),
        trace_mul_comm,← entry_trace ((sign_proj h).map_mem _).symm,entry_comm,entry_single,
        sign_single h,ite_eq_right m]
    change entryPair (Q (sandwich G (P (Matrix.single x y 1))))
      (Q (sandwich G (P (Matrix.single x y 1)))) = 0
    rw [o,map_zero,map_zero]
    simp [entryPair]
  have l : entryNorm R = ∑ x, ∑ y ∈ Diagonal.across G x, g x y :=
    sum_congr rfl fun x _ => (sum_subset (subset_univ _) fun y _ m => z x y m).symm
  have c : aroundSum G (fun x _ y _ => 48 * g x y) ≤ aroundSum G (fun x u y v =>
      (208 * 1 + (-8) * (Diagonal.directions G x y : ℚ)) + 2 * (tipWalk G x u y v +
        tipWalk G x v y u + tipWalk G y u x v + tipWalk G y v x u + tipWalk G u y v x +
        tipWalk G u x v y + tipWalk G v y u x + tipWalk G v x u y)) := by
    refine around_mono fun x u y v w => ?_
    have e : P (Matrix.single x y 1) = (1/4 : ℚ) • impulse x y u v := by
      rw [← impulse_projection h w]; module
    have r : R (Matrix.single x y 1) = (1/4 : ℚ) • Q (A * impulse x y u v * A) := by
      change Q (sandwich G (P (Matrix.single x y 1))) = _
      rw [e,map_smul,map_smul,sandwich_apply]
    simp only [g]
    rw [r,entry_smul,entry_smul_right]
    linarith only [tip_trim h w]
  have p : (∑ x, ∑ y ∈ Diagonal.across G x, (Diagonal.directions G x y : ℚ)) =
      12 * ((prismPairs G).card : ℚ) := by exact_mod_cast prism_count h
  have d := around_diagonal h fun x y => (Diagonal.directions G x y : ℚ)
  have k := around_diagonal h fun x y => g x y
  rw [around_scale 48 fun x _ y _ => g x y,k,around_add,around_add,around_scale 208 fun _ _ _ _ => 1,
    around_scale (-8) fun x _ y _ => (Diagonal.directions G x y : ℚ),around_count h,d,p,
    around_scale 2 fun x u y v => tipWalk G x u y v + tipWalk G x v y u + tipWalk G y u x v +
      tipWalk G y v x u + tipWalk G u y v x + tipWalk G u x v y + tipWalk G v y u x +
      tipWalk G v x u y,tips_around,← l] at c
  linarith only [c]

lemma thin_tips (h : G.IsSRGWith 99 14 1 2) :
    entryNorm (Θ ∘ₗ sandwich G ∘ₗ P) ≤ 34694 - 2 * ((prismPairs G).card : ℚ) := by
  have a := trim_split h (sandwich G ∘ₗ P)
  linarith only [a,sandwich_tips h,tip_total h,starPart_norm h]

theorem tip_upper (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 754 := by
  have t := edge_rank_test h (thin_tips h) (f := 5) (g := 2) (l := 207) (t := 19/20)
    (by norm_num) (by norm_num) (by norm_num) (205/2)
  by_contra! e
  have k : (755 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  linarith only [t,k,p,prism_moment_bound h,layer_trace h,thin_opposite h]

end Conway99.Correspondence
