module

public import Conway99.SkewCubes

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {r u y g k x v p q s : V}

local notation "A" => G.adjMatrix ℚ
local notation "Z" => doubleMove G
local notation "N" => _root_.SimpleGraph.neighborFinset G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

def runged (w : Walk G) : Prop :=
  Diagonal.directions G w.1.1 w.1.2.2.1 = 1 ∧ walkPrism w = 0

open Classical in
noncomputable def rungValue (w : Walk G) : ℚ := if runged w then 1 else 0

open Classical in
noncomputable def skewValue (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : ℚ :=
  if runged w ∧ ahead h w then 1 else 0

lemma reverse_directions (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    Diagonal.directions G (Walk.reverse w).1.1 (Walk.reverse w).1.2.2.1 =
      Diagonal.directions G w.1.1 w.1.2.2.1 := by
  obtain ⟨x,u,y,v,q,rfl⟩ := walk_cases w
  change Diagonal.directions G v u = Diagonal.directions G x y
  rw [Diagonal.direction_symm,direction_turn h q]

lemma reverse_prism (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    walkPrism (Walk.reverse w) = walkPrism w := by
  obtain ⟨x,u,y,v,q,rfl⟩ := walk_cases w
  obtain ⟨a,ua,ya⟩ := Diagonal.triangle h q.2.2.2.1
  obtain ⟨b,vb,xb⟩ := Diagonal.triangle h q.2.2.2.2.2
  change prismWalk G v y u x = prismWalk G x u y v
  rw [prism_walk h q ua ya xb vb]
  exact prism_walk h (show circuit G v y u x from q.rot.rot.rot.rev) ya ua vb xb

lemma reverse_runged (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    runged (Walk.reverse w) ↔ runged w := by
  unfold runged
  rw [reverse_directions h,reverse_prism h]

lemma prism_steps (h : G.IsSRGWith 99 14 1 2) {w : Walk G}
    (m : walkPrism (Walk.step h (Walk.step h w)) = 0) : walkPrism w = 0 := by
  by_contra n
  exact prism_next h (prism_next h n) m

lemma flat_unprism (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (n : walkPrism w = 0)
    (m : ¬ runged w) : Diagonal.directions G w.1.1 w.1.2.2.1 = 0 := by
  obtain ⟨x,u,y,v,q,rfl⟩ := walk_cases w
  have o : Diagonal.directions G x y ≠ 1 := fun e => m ⟨e,n⟩
  have d := directions_walk h q
  have z : prismWalk G x u y v = 0 := n
  have l := prism_le h q.rev
  rw [z,zero_add] at d
  have b := Diagonal.direction_bounds h (Diagonal.mem_across.mpr ⟨q.1,q.missing h⟩)
  have c : Diagonal.directions G x y ≤ 1 := by
    rw [← d] at l
    exact_mod_cast l
  change Diagonal.directions G x y = 0
  omega

lemma skew_pair (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    skewValue h w + skewValue h (Walk.reverse (Walk.step h (Walk.step h w))) ≤
      rungValue w + flat w - met (Walk.step h w) := by
  classical
  let t := Walk.step h (Walk.step h w)
  have rt : runged (Walk.reverse t) ↔ runged t := reverse_runged h t
  have no (a : runged w ∧ ahead h w) (b : runged (Walk.reverse t) ∧ ahead h (Walk.reverse t)) :
      False := skew_half h a.1.2 a.2 b.2
  have fr : runged w → Diagonal.directions G w.1.1 w.1.2.2.1 ≠ 0 := fun m => by
    rw [m.1]; norm_num
  have ftr (m : runged t) (n : ¬ runged w) : Diagonal.directions G w.1.1 w.1.2.2.1 = 0 :=
    flat_unprism h (prism_steps h m.2) n
  have m1 (m : (Walk.step h w).meets) : Diagonal.directions G w.1.1 w.1.2.2.1 = 0 :=
    flat_back h m
  have m2 (m : (Walk.step h w).meets) : ¬ runged t := fun n => by
    have e := flat_step h m
    change Diagonal.directions G t.1.1 t.1.2.2.1 = 0 at e
    rw [n.1] at e
    norm_num at e
  change skewValue h w + skewValue h (Walk.reverse t) ≤ _
  unfold skewValue rungValue flat met
  by_cases m : (Walk.step h w).meets
  · have a : ¬ runged w := fun n => fr n (m1 m)
    rw [ite_eq_right fun n => a n.1,ite_eq_right fun n => m2 m (rt.mp n.1),ite_eq_right a,
      ite_eq_left (m1 m),ite_eq_left m]
    norm_num
  · rw [ite_eq_right m]
    by_cases a : runged w
    · rw [ite_eq_left a,ite_eq_right (fr a)]
      by_cases b : ahead h w
      · rw [ite_eq_left ⟨a,b⟩,ite_eq_right fun c => no ⟨a,b⟩ c]; norm_num
      · rw [ite_eq_right fun c => b c.2]
        split <;> norm_num
    · rw [ite_eq_right fun c => a c.1,ite_eq_right a]
      by_cases b : runged t
      · rw [ite_eq_left (ftr b a)]
        split <;> norm_num
      · rw [ite_eq_right fun c => b (rt.mp c.1)]
        split <;> norm_num

lemma skew_met (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    skewValue h w + skewValue h (Walk.reverse w) ≤ 2 * rungValue w - met w * (1 - flat w) := by
  classical
  have rt := reverse_runged h w
  unfold skewValue rungValue flat met
  by_cases a : runged w
  · have n : Diagonal.directions G w.1.1 w.1.2.2.1 ≠ 0 := by rw [a.1]; norm_num
    rw [ite_eq_left a,ite_eq_right n]
    by_cases m : w.meets
    · rw [ite_eq_left m]
      by_cases b : ahead h w
      · rw [ite_eq_left ⟨a,b⟩,ite_eq_right fun c => skew_own h m n b c.2]; norm_num
      · rw [ite_eq_right fun c => b c.2]
        split <;> norm_num
    · rw [ite_eq_right m]
      split <;> split <;> norm_num
  · rw [ite_eq_right fun c => a c.1,ite_eq_right fun c => a (rt.mp c.1),ite_eq_right a]
    by_cases m : w.meets
    · have o : walkPrism w = 0 := meets_prism h m
      rw [ite_eq_left m,ite_eq_left (flat_unprism h o a)]; norm_num
    · rw [ite_eq_right m]; norm_num

lemma rungs_total (h : G.IsSRGWith 99 14 1 2) :
    (∑ w : Walk G, rungValue w) = 12 * ((prismPairs G).card : ℚ) - 2 * doubleCount G := by
  classical
  have one (w : Walk G) : rungValue w = (Diagonal.directions G w.1.1 w.1.2.2.1 : ℚ) -
      walkPrism w - if Diagonal.directions G w.1.1 w.1.2.2.1 = 2 then 1 else 0 := by
    obtain ⟨x,u,y,v,q,rfl⟩ := walk_cases w
    have d := directions_walk h q
    have value {x u y v : V} (q : circuit G x u y v) :
        prismWalk G x u y v = 0 ∨ prismWalk G x u y v = 1 := by
      obtain ⟨a,ua,ya⟩ := Diagonal.triangle h q.2.2.2.1
      obtain ⟨b,vb,xb⟩ := Diagonal.triangle h q.2.2.2.2.2
      rw [prism_walk h q ua ya xb vb,_root_.SimpleGraph.adjMatrix_apply]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    have rv : rungValue (Walk.of q) =
        if Diagonal.directions G x y = 1 ∧ prismWalk G x u y v = 0 then (1 : ℚ) else 0 := by
      unfold rungValue
      exact if_congr Iff.rfl rfl rfl
    rw [rv]
    change (if Diagonal.directions G x y = 1 ∧ prismWalk G x u y v = 0 then (1 : ℚ) else 0) =
      (Diagonal.directions G x y : ℚ) - prismWalk G x u y v -
        if Diagonal.directions G x y = 2 then 1 else 0
    have whole {n : ℤ} (e : (Diagonal.directions G x y : ℚ) = (n : ℚ)) :
        Diagonal.directions G x y = n := by exact_mod_cast e
    rcases value q with a|a <;> rcases value q.rev with b|b <;> rw [a,b] at d
    · have e : Diagonal.directions G x y = 0 := whole (by push_cast; linarith only [d])
      rw [a,e]; norm_num
    · have e : Diagonal.directions G x y = 1 := whole (by push_cast; linarith only [d])
      rw [a,e]; norm_num
    · have e : Diagonal.directions G x y = 1 := whole (by push_cast; linarith only [d])
      rw [a,e]; norm_num
    · have e : Diagonal.directions G x y = 2 := whole (by push_cast; linarith only [d])
      rw [a,e]; norm_num
  have a := around_walks (G := G) fun x _ y _ => (Diagonal.directions G x y : ℚ)
  have b := around_walks (G := G) fun x _ y _ => if Diagonal.directions G x y = 2 then (1 : ℚ) else 0
  have pr : (∑ w : Walk G, walkPrism w) = 12 * ((prismPairs G).card : ℚ) := by
    rw [← prism_around h,around_walks]
    rfl
  have p : (∑ x, ∑ y ∈ Diagonal.across G x, (Diagonal.directions G x y : ℚ)) =
      12 * ((prismPairs G).card : ℚ) := by exact_mod_cast Diagonal.prism_count h
  rw [around_diagonal h fun x y => (Diagonal.directions G x y : ℚ),p] at a
  rw [around_diagonal h fun x y => if Diagonal.directions G x y = 2 then (1 : ℚ) else 0] at b
  change 2 * doubleCount G = _ at b
  simp only [one,sum_sub_distrib]
  rw [← a,← b,pr]
  ring

theorem skew_total (h : G.IsSRGWith 99 14 1 2) :
    (∑ w, skewValue h w) ≤ 8316 - 6 * ((prismPairs G).card : ℚ) - 1/2 * ∑ w : Walk G, met w ∧
      (∑ w, skewValue h w) ≤ 12 * ((prismPairs G).card : ℚ) - 2 * doubleCount G -
        1/2 * ∑ w : Walk G, met w * (1 - flat w) := by
  let R : Equiv.Perm (Walk G) := Function.Involutive.toPerm Walk.reverse Walk.reverse_twice
  have s1 (F : Walk G → ℚ) : (∑ w, F (Walk.step h w)) = ∑ w, F w :=
    Equiv.sum_comp (Walk.step h) F
  have r1 (F : Walk G → ℚ) : (∑ w, F (Walk.reverse w)) = ∑ w, F w := Equiv.sum_comp R F
  have a := sum_le_sum (s := univ) fun w _ => skew_pair h w
  have b := sum_le_sum (s := univ) fun w _ => skew_met h w
  have e1 := r1 (skewValue h)
  have e2 := s1 fun w => skewValue h (Walk.reverse w)
  have e3 := s1 fun w => skewValue h (Walk.reverse (Walk.step h w))
  have m := s1 met
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at a b
  rw [rungs_total h] at a b
  constructor
  · linarith only [a,e1,e2,e3,m,flat_total h]
  · linarith only [b,e1]

lemma skew_three (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v)
    (o : Diagonal.directions G x y = 1) (t : 3 ≤ #(cubeSets G x y)) :
    1 ≤ skewValue h (Walk.reverse (Walk.of w)) + skewValue h (Walk.reverse (Walk.of w.rev)) := by
  classical
  have n0 (w : Walk G) : 0 ≤ skewValue h w := by unfold skewValue; split <;> norm_num
  have a := n0 (Walk.reverse (Walk.of w))
  have b := n0 (Walk.reverse (Walk.of w.rev))
  have d := directions_walk h w
  rw [o] at d
  push_cast at d
  by_cases z : prismWalk G x u y v = 0
  · have r : runged (Walk.of w) := ⟨o,z⟩
    have c := cube_skew h w o z t
    have f : skewValue h (Walk.reverse (Walk.of w)) = 1 := by
      unfold skewValue
      rw [ite_eq_left ⟨(reverse_runged h _).mpr r,c⟩]
    linarith only [f,b]
  · have z' : prismWalk G x v y u = 0 := by
      obtain ⟨p,up,yp⟩ := Diagonal.triangle h w.2.2.2.1
      obtain ⟨q,vq,xq⟩ := Diagonal.triangle h w.2.2.2.2.2
      rw [prism_walk h w up yp xq vq] at z d
      have e : A q p = 1 := by
        rw [_root_.SimpleGraph.adjMatrix_apply] at z ⊢
        split at z <;> simp_all
      linarith only [d,e]
    have r : runged (Walk.of w.rev) := ⟨o,z'⟩
    have c := cube_skew h w.rev o z' t
    have f : skewValue h (Walk.reverse (Walk.of w.rev)) = 1 := by
      unfold skewValue
      rw [ite_eq_left ⟨(reverse_runged h _).mpr r,c⟩]
    linarith only [f,a]

lemma cube_skewed (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    (#(cubeSets G x y) : ℚ) ≤ 2 + skewValue h (Walk.reverse (Walk.of w)) +
      skewValue h (Walk.reverse (Walk.of w.rev)) + cornerWalk G x u y v := by
  classical
  have k := cube_limit h w
  have n0 (w : Walk G) : 0 ≤ skewValue h w := by unfold skewValue; split <;> norm_num
  have a := n0 (Walk.reverse (Walk.of w))
  have b := n0 (Walk.reverse (Walk.of w.rev))
  have pos : 0 ≤ cornerWalk G x u y v := by
    unfold cornerWalk
    exact sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _))
      (sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _))
        (sum_nonneg fun _ _ => mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _)))
  have e := Diagonal.direction_bounds h (Diagonal.mem_across.mpr ⟨w.1,w.missing h⟩)
  have o : Diagonal.directions G x y = 0 ∨ Diagonal.directions G x y = 1 ∨
      Diagonal.directions G x y = 2 := by omega
  rcases o with o|o|o
  · rw [o] at k
    norm_num at k
    linarith only [k,a,b]
  · by_cases t : 3 ≤ #(cubeSets G x y)
    · rw [o] at k
      norm_num at k
      have one := skew_three h w o t
      linarith only [k,one]
    · have l : (#(cubeSets G x y) : ℚ) ≤ 2 := by exact_mod_cast (show _ ≤ 2 by omega)
      linarith only [l,a,b,pos]
  · rw [o] at k
    norm_num at k
    linarith only [k,a,b]

end Conway99.Correspondence
