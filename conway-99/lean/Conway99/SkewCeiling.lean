module

public import Conway99.SkewCount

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

lemma flat_after (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : w.meets) :
    Diagonal.directions G (Walk.step h (Walk.step h w)).1.1
      (Walk.step h (Walk.step h w)).1.2.2.1 = 0 := by
  obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h m
  obtain ⟨p,l,e⟩ := step_two h c
  have n : walkPrism (Walk.step h (Walk.step h (Walk.of (c.walk h)))) = 0 := by
    have o := Walk.reverse_two h (Walk.of (c.walk h))
    have a : walkPrism (Walk.reverse (Walk.of (c.walk h))) = 0 := by
      rw [reverse_prism h]
      exact meets_prism h m
    rw [← o] at a
    have b := prism_steps h a
    rwa [reverse_prism h] at b
  refine flat_unprism h n fun o => ?_
  rw [e] at n o
  have d := directions_walk h l
  have z : prismWalk G k r u p = 0 := n
  have one : Diagonal.directions G k u = 1 := o.1
  obtain ⟨f,pf,uf⟩ := Diagonal.triangle h l.2.2.2.2.1.symm
  rw [z,one,zero_add,prism_walk h l.rev pf uf c.gk.symm c.rg] at d
  have gf : G.Adj g f := by
    by_contra i
    simp [i] at d
  have nxp := c.no_partner h l.2.2.2.2.1.symm l.2.2.2.2.2.symm
  have fr : f ≠ r := fun i => l.rot.missing h (i ▸ pf.symm)
  have sq : circuit G g r u x :=
    ⟨((c.corners h).1).1,(c.end_apart h).1.symm,c.rg.symm,c.ru,c.xu.symm,c.xg⟩
  have fx : f = x := Coincidence.pair h sq gf uf fr
  exact nxp (fx ▸ pf.symm)

lemma flat_before (h : G.IsSRGWith 99 14 1 2) {w : Walk G}
    (m : (Walk.step h (Walk.step h w)).meets) :
    Diagonal.directions G w.1.1 w.1.2.2.1 = 0 := by
  have a := flat_after h ((Walk.reverse_meets h _).mpr m)
  rw [Walk.reverse_two] at a
  rwa [reverse_directions h] at a

section Cases

variable {m0 m1 m2 m3 m4 d0 d4 f2 : Prop} [Decidable m0] [Decidable m1] [Decidable m2]
  [Decidable m3] [Decidable m4] [Decidable d0] [Decidable d4] [Decidable f2]

lemma break_cases (n0 : m0 → ¬ m1) (n1 : m1 → ¬ m2) (n2 : m2 → ¬ m3) (n3 : m3 → ¬ m4)
    (a : m1 → f2) (b : m3 → f2) (c : m0 → f2) (d : m4 → f2) (e : m0 → m3 → d0)
    (f : m1 → m4 → d4) (i : d0 → m0) (j : d4 → m4) :
    (if m1 then (1 : ℚ) else 0) + (if m3 then 1 else 0) -
      (if m1 then 1 else 0) * (if m3 then 1 else 0) +
      1/2 * ((if m0 then 1 else 0) - (if d0 then 1 else 0)) +
      1/2 * ((if m4 then 1 else 0) - (if d4 then 1 else 0)) ≤ if f2 then 1 else 0 := by
  by_cases h1 : m1
  · have h0 : ¬ m0 := fun t => n0 t h1
    have g := a h1
    have k0 : ¬ d0 := fun t => h0 (i t)
    by_cases h4 : m4
    · have k4 := f h1 h4
      simp only [h0,h1,h4,g,k0,k4,↓reduceIte]
      split <;> norm_num
    · have k4 : ¬ d4 := fun t => h4 (j t)
      simp only [h0,h1,h4,g,k0,k4,↓reduceIte]
      split <;> norm_num
  by_cases h3 : m3
  · have h4 : ¬ m4 := n3 h3
    have g := b h3
    have k4 : ¬ d4 := fun t => h4 (j t)
    by_cases h0 : m0
    · have k0 := e h0 h3
      simp only [h0,h1,h3,h4,g,k0,k4,↓reduceIte]
      norm_num
    · have k0 : ¬ d0 := fun t => h0 (i t)
      simp only [h0,h1,h3,h4,g,k0,k4,↓reduceIte]
      norm_num
  by_cases h0 : m0
  · have g := c h0
    simp only [h0,h1,h3,g,↓reduceIte]
    by_cases h4 : m4 <;> by_cases k0 : d0 <;> by_cases k4 : d4 <;>
      simp only [h4,k0,k4,↓reduceIte] <;> norm_num
  · have k0 : ¬ d0 := fun t => h0 (i t)
    by_cases h4 : m4
    · have g := d h4
      simp only [h0,h1,h3,h4,g,k0,↓reduceIte]
      split <;> norm_num
    · have k4 : ¬ d4 := fun t => h4 (j t)
      simp only [h0,h1,h3,h4,k0,k4,↓reduceIte]
      split <;> norm_num

end Cases

theorem flat_breaks (h : G.IsSRGWith 99 14 1 2) :
    3 * (∑ w : Walk G, met w) - (∑ w, doubled h w) - (∑ w, linkValue h w) ≤
        ∑ w : Walk G, flat w ∧
      2 * (∑ w : Walk G, met w) - (∑ w, linkValue h w) + (∑ w : Walk G, met w * flat w) ≤
        ∑ w : Walk G, flat w := by
  classical
  let s := Walk.step h
  have s1 (F : Walk G → ℚ) : (∑ w, F (s w)) = ∑ w, F w := Equiv.sum_comp s F
  have one (w : Walk G) : met (s w) + met (s (s (s w))) - met (s w) * met (s (s (s w))) +
      1/2 * (met w - doubled h w) +
        1/2 * (met (s (s (s (s w)))) - doubled h (s (s (s (s w))))) ≤ flat (s (s w)) := by
    unfold met doubled flat
    exact break_cases (meets_next h) (meets_next h) (meets_next h) (meets_next h)
      (flat_step h) (flat_back h) (flat_after h) (flat_before h) (fun a b => ⟨a,b⟩)
      (fun a b => ⟨b,by
        have t := double_period h (w := s w) ⟨a,b⟩
        change (s (s (s (s (s (s (s w))))))).meets
        change s (s (s (s (s (s (s w)))))) = s w at t
        rw [t]
        exact a⟩) (fun a => a.1) fun a => a.1
  have two (w : Walk G) : met (s w) + met (s (s (s w))) - met (s w) * met (s (s (s w))) +
      met (s (s w)) * flat (s (s w)) ≤ flat (s (s w)) := by
    unfold met flat
    by_cases h1 : (s w).meets
    · have h2 := meets_next h h1
      have g := flat_step h h1
      rw [ite_eq_left h1,ite_eq_right h2,ite_eq_left g]
      split <;> norm_num
    by_cases h3 : (s (s (s w))).meets
    · have h2 : ¬ (s (s w)).meets := fun a => meets_next h a h3
      have g := flat_back h h3
      rw [ite_eq_right h1,ite_eq_left h3,ite_eq_right h2,ite_eq_left g]
      norm_num
    rw [ite_eq_right h1,ite_eq_right h3]
    split <;> split <;> norm_num
  have a := sum_le_sum (s := univ) fun w _ => one w
  have b := sum_le_sum (s := univ) fun w _ => two w
  have m1 := s1 met
  have m2 := s1 fun w => met (s w)
  have m3 := s1 fun w => met (s (s w))
  have m4 := s1 fun w => met (s (s (s w)))
  have d1 := s1 (doubled h)
  have d2 := s1 fun w => doubled h (s w)
  have d3 := s1 fun w => doubled h (s (s w))
  have d4 := s1 fun w => doubled h (s (s (s w)))
  have l1 := s1 fun w => met w * met (s (s w))
  have f1 := s1 flat
  have f2 := s1 fun w => flat (s w)
  have g1 := s1 fun w => met w * flat w
  have g2 := s1 fun w => met (s w) * flat (s w)
  have o : (∑ w, linkValue h w) = ∑ w, met w * met (s (s w)) := rfl
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at a b
  constructor
  · linarith only [a,m1,m2,m3,m4,d1,d2,d3,d4,l1,f1,f2,o]
  · linarith only [b,m1,m2,m3,l1,f1,f2,g1,g2,o]

theorem moment_skew (h : G.IsSRGWith 99 14 1 2) :
    tr (Z ∘ₗ Z) ≤ 228690 + 3 * ((prismPairs G).card : ℚ) + 3/8 * (∑ w, skewValue h w) +
      3/16 * aroundSum G (cornerWalk G) := by
  let S (x u y v : V) : ℚ := if w : circuit G x u y v then
    skewValue h (Walk.reverse (Walk.of w)) else 0
  have sv {x u y v : V} (w : circuit G x u y v) :
      S x u y v = skewValue h (Walk.reverse (Walk.of w)) := dite_eq_left w
  let R : Equiv.Perm (Walk G) := Function.Involutive.toPerm Walk.reverse Walk.reverse_twice
  have total : aroundSum G S = ∑ w, skewValue h w := by
    rw [around_walks]
    have e (w : Walk G) : S w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 = skewValue h (Walk.reverse w) :=
      sv w.2
    simp only [e]
    exact Equiv.sum_comp R (skewValue h)
  have a := around_diagonal h fun x b => 6 * (#(cubeSets G x b) : ℚ)
  have m := around_mono (G := G) (F := fun x _ b _ => 6 * (#(cubeSets G x b) : ℚ))
    (H := fun x c b d => (12 * 1 + (6 * S x c b d + 6 * S x d b c)) + 6 * cornerWalk G x c b d)
    fun x c b d w => by
      have k := cube_skewed h w
      rw [← sv w,← sv w.rev] at k
      linarith only [k]
  have t := around_rev (G := G) fun x u y v => 6 * S x u y v
  rw [a,around_add,around_add,around_add,around_scale 12 fun _ _ _ _ => 1,t,around_scale 6 S,
    around_scale 6 (cornerWalk G),total,around_count h] at m
  linarith only [moment_walks h,cube_walks h,m]

theorem skew_ceiling (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 726 := by
  have t := full_rank_test h (thin_met h) (joint_corner h) (hub_edge_square h) (f := 2) (g := 1)
    (l := 80) (p := -6) (t := 53/50) (by norm_num) (by norm_num) (by norm_num) 41
  rw [opposite_trace h,positive_layer_trace h,negative_layer_trace h] at t
  by_contra! e
  have k : (727 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  have y : (∑ w : Walk G, met w * (1 - flat w)) = (∑ w : Walk G, met w) -
      ∑ w : Walk G, met w * flat w := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  have o := (skew_total h).2
  rw [y] at o
  have u : 0 ≤ ∑ w, doubled (G := G) h w := sum_nonneg fun w _ => by
    unfold doubled; split <;> norm_num
  have n : 0 ≤ ∑ w : Walk G, met w := sum_nonneg fun w _ => by
    unfold met; split <;> norm_num
  linarith only [t,k,p,o,u,n,moment_corner h,moment_skew h,corner_met h,met_third h,link_total h,
    (flat_breaks h).1,(flat_breaks h).2,flat_total h,(skew_total h).1,double_nonneg (G := G)]

end Conway99.Correspondence
