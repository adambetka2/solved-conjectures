module

public import Conway99.CubeCorners

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {r u y g k x v : V}

local notation "A" => G.adjMatrix ℚ
local notation "Z" => doubleMove G
local notation "N" => _root_.SimpleGraph.neighborFinset G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma capped_meets {w : Walk G} (m : capped w) : w.meets := by
  obtain ⟨r,g,k,c,-⟩ := m
  exact ⟨r,g,k,c⟩

lemma capped_form (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (m : capped (Walk.of (c.walk h))) : ∃ a e i, G.Adj x a ∧ G.Adj u a ∧ G.Adj x e ∧
      G.Adj g e ∧ G.Adj r i ∧ G.Adj i a ∧ G.Adj i e := by
  obtain ⟨r',g',k',d,a,e,i,p⟩ := m
  change Coincidence G r' u y g' k' x v at d
  obtain ⟨e1,e2,-⟩ := same_walk h c d
  subst e1 e2
  exact ⟨a,e,i,p⟩

lemma capped_rest (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : capped w)
    (n : capped (Walk.reverse w)) : Diagonal.directions G w.1.1 w.1.2.2.1 = 0 ∨
      Diagonal.directions G (swapWalk h w).1.1 (swapWalk h w).1.2.2.1 = 0 := by
  obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h (capped_meets m)
  rw [swap_of h c]
  change Diagonal.directions G x y = 0 ∨ Diagonal.directions G x k = 0
  obtain ⟨a,e,i,xa,ua,xe,ge,ri,ia,ie⟩ := capped_form h c m
  have n' : capped (Walk.of ((c.rev h).walk h)) := n
  obtain ⟨b,f,j,vb,yb,vf,kf,rj,jb,jf⟩ := capped_form h (c.rev h) n'
  by_cases o : G.Adj a b
  · refine Or.inr (flat_form h c.swap xe ge vf kf fun p => ?_)
    exact c.capped_own h xa ua vb yb o xe ge vf kf p ri ia ie rj jb jf
  · exact Or.inl (flat_form h c xa ua vb yb o)

theorem capped_total (h : G.IsSRGWith 99 14 1 2) :
    (∑ w : Walk G, capValue w) ≤ ∑ w : Walk G, met w ∧
      2 * (∑ w : Walk G, capValue w) ≤ (∑ w : Walk G, met w) +
        2 * ∑ w : Walk G, met w * flat w := by
  classical
  let R : Equiv.Perm (Walk G) := Function.Involutive.toPerm Walk.reverse Walk.reverse_twice
  have r1 (F : Walk G → ℚ) : (∑ w, F (Walk.reverse w)) = ∑ w, F w := Equiv.sum_comp R F
  have w1 (F : Walk G → ℚ) : (∑ w, F (swapWalk h w)) = ∑ w, F w :=
    Equiv.sum_comp (swapEquiv h) F
  have one (w : Walk G) : capValue w ≤ met w := by
    unfold capValue met
    by_cases m : capped w
    · rw [ite_eq_left m,ite_eq_left (capped_meets m)]
    · rw [ite_eq_right m]
      split <;> norm_num
  have two (w : Walk G) : capValue w + capValue (Walk.reverse w) ≤
      met w + met w * flat w + met (swapWalk h w) * flat (swapWalk h w) := by
    unfold capValue met flat
    by_cases m : w.meets
    · have s := (swap_meets h w).mpr m
      rw [ite_eq_left m,ite_eq_left s]
      by_cases a : capped w
      · by_cases b : capped (Walk.reverse w)
        · rw [ite_eq_left a,ite_eq_left b]
          rcases capped_rest h a b with o|o
          · rw [ite_eq_left o]
            split <;> norm_num
          · rw [ite_eq_left o]
            split <;> norm_num
        · rw [ite_eq_left a,ite_eq_right b]
          split <;> split <;> norm_num
      · rw [ite_eq_right a]
        split <;> split <;> split <;> norm_num
    · have a : ¬ capped w := fun n => m (capped_meets n)
      have b : ¬ capped (Walk.reverse w) := fun n =>
        m ((Walk.reverse_meets h w).mp (capped_meets n))
      have s : ¬ (swapWalk h w).meets := fun n => m ((swap_meets h w).mp n)
      rw [ite_eq_right m,ite_eq_right a,ite_eq_right b,ite_eq_right s]
      norm_num
  have a := sum_le_sum (s := univ) fun w _ => two w
  have b := r1 capValue
  have c := w1 fun w => met w * flat w
  simp only [sum_add_distrib] at a
  exact ⟨sum_le_sum fun w _ => one w,by linarith only [a,b,c]⟩

theorem moment_capped (h : G.IsSRGWith 99 14 1 2) :
    tr (Z ∘ₗ Z) ≤ 228690 + 3 * ((prismPairs G).card : ℚ) + 3/8 * (∑ w, skewValue h w) +
      3/16 * ∑ w : Walk G, capValue w := by
  let S (x u y v : V) : ℚ := if w : circuit G x u y v then
    skewValue h (Walk.reverse (Walk.of w)) else 0
  let K (x u y v : V) : ℚ := if w : circuit G x u y v then
    capValue (capSource h (Walk.of w)) else 0
  have sv {x u y v : V} (w : circuit G x u y v) :
      S x u y v = skewValue h (Walk.reverse (Walk.of w)) := dite_eq_left w
  have kv {x u y v : V} (w : circuit G x u y v) :
      K x u y v = capValue (capSource h (Walk.of w)) := dite_eq_left w
  let R : Equiv.Perm (Walk G) := Function.Involutive.toPerm Walk.reverse Walk.reverse_twice
  have total : aroundSum G S = ∑ w, skewValue h w := by
    rw [around_walks]
    have e (w : Walk G) : S w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 = skewValue h (Walk.reverse w) :=
      sv w.2
    simp only [e]
    exact Equiv.sum_comp R (skewValue h)
  have total' : aroundSum G K = ∑ w : Walk G, capValue w := by
    rw [around_walks]
    have e (w : Walk G) : K w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 = capValue (capSource h w) := kv w.2
    simp only [e]
    exact Equiv.sum_comp (capSource h) capValue
  have a := around_diagonal h fun x b => 6 * (#(cubeSets G x b) : ℚ)
  have m := around_mono (G := G) (F := fun x _ b _ => 6 * (#(cubeSets G x b) : ℚ))
    (H := fun x c b d => (12 * 1 + (6 * S x c b d + 6 * S x d b c)) + 6 * K x c b d)
    fun x c b d w => by
      have k := cube_capped h w
      rw [← sv w,← sv w.rev,← kv w] at k
      linarith only [k]
  have t := around_rev (G := G) fun x u y v => 6 * S x u y v
  rw [a,around_add,around_add,around_add,around_scale 12 fun _ _ _ _ => 1,t,around_scale 6 S,
    around_scale 6 K,total,total',around_count h] at m
  linarith only [m,moment_walks h,cube_walks h]

theorem cap_ceiling (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 725 := by
  have t := full_rank_test h (thin_met h) (joint_corner h) (hub_edge_square h) (f := 6) (g := 3)
    (l := 241) (p := -20) (t := 26/25) (by norm_num) (by norm_num) (by norm_num) 122
  rw [opposite_trace h,positive_layer_trace h,negative_layer_trace h] at t
  by_contra! e
  have k : (726 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  have u : 0 ≤ ∑ w, doubled (G := G) h w := sum_nonneg fun w _ => by
    unfold doubled; split <;> norm_num
  have l : 0 ≤ ∑ w, linkValue (G := G) h w := sum_nonneg fun w _ => by
    unfold linkValue met; split <;> split <;> norm_num
  have y : (∑ w : Walk G, met w * (1 - flat w)) = (∑ w : Walk G, met w) -
      ∑ w : Walk G, met w * flat w := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  have o := (skew_total h).2
  rw [y] at o
  linarith only [t,k,p,u,l,o,moment_capped h,corner_met h,window_total h,link_total h,
    (flat_breaks h).1,flat_total h,skew_waste h,(capped_total h).1,(capped_total h).2,
    double_nonneg (G := G)]

end Conway99.Correspondence
