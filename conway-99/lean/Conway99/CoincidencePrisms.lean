module

public import Conway99.EdgeCeiling
public import Conway99.LooseCorners

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs grids)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {r u y g k x v z : V}

local notation "A" => G.adjMatrix ℚ

namespace Coincidence

lemma hub (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) : circuit G r u x g :=
  ⟨(c.end_apart h).1.symm,c.ug,c.ru,c.xu.symm,c.xg,c.rg.symm⟩

lemma no_direction (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) :
    Diagonal.directions G r x = 0 := by
  obtain ⟨m,um,xm⟩ := Diagonal.triangle h c.xu.symm
  obtain ⟨n,gn,xn⟩ := Diagonal.triangle h c.xg.symm
  have w := c.hub h
  have vg : v ≠ g := fun i => (c.far h).2.2.1 (i ▸ c.vy.symm)
  have l1 : circuit G x v k g := ⟨(c.end_apart h).2.2.1,vg,c.xv,c.vk,c.gk.symm,c.xg.symm⟩
  have l2 := (c.walk h).rev
  have nvg := ((c.rev h).end_apart h).2.2.2
  have nuv := (c.walk h).rot.missing h
  have p1 : ¬ G.Adj k m := fun e => by
    by_cases i : m = v
    · exact nuv (i ▸ um)
    · have j : m = g := pair h l1 xm e i
      exact (c.far h).1 (j ▸ um)
  have p2 : ¬ G.Adj y n := fun e => by
    by_cases i : n = v
    · exact nvg (i ▸ gn.symm)
    · have j : n = u := pair h l2 xn e i
      exact (c.far h).1 (j ▸ gn.symm)
  have d := directions_walk h w
  rw [prism_walk h w um xm c.rk c.gk,prism_walk h w.rev gn xn c.ry c.uy] at d
  simp only [_root_.SimpleGraph.adjMatrix_apply,ite_eq_right p1,ite_eq_right p2,add_zero] at d
  exact_mod_cast d

lemma marks (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) :
    Diagonal.common G r v = Diagonal.tips G r x := by
  have a := (c.rev h).hub h
  have b := c.hub h
  ext i
  rw [a.parents h,mem_insert,mem_singleton]
  simp only [Diagonal.tips,mem_filter,_root_.SimpleGraph.mem_neighborFinset]
  constructor
  · rintro (i|i) <;> rw [i]
    · exact ⟨c.ry,u,by rw [b.parents h]; simp,c.uy.symm⟩
    · exact ⟨c.rk,g,by rw [b.parents h]; simp,c.gk.symm⟩
  · rintro ⟨ri,j,m,ij⟩
    rw [b.parents h,mem_insert,mem_singleton] at m
    rcases m with m|m <;> rw [m] at ij
    · exact Or.inl (Diagonal.unique h c.ru ri ij.symm c.ry c.uy)
    · exact Or.inr (Diagonal.unique h c.rg ri ij.symm c.rk c.gk)

end Coincidence

def central (G : _root_.SimpleGraph V) (r x : V) : Prop :=
  ∃ u y g k v, Coincidence G r u y g k x v

open Classical in
noncomputable def centralMark (G : _root_.SimpleGraph V) (r x : V) : ℚ :=
  if central G r x then 1 else 0

lemma met_central (h : G.IsSRGWith 99 14 1 2) :
    (∑ w : Walk G, met w) ≤ 2 * ∑ r, ∑ x ∈ Diagonal.across G r, centralMark G r x := by
  classical
  have a := around_diagonal h fun r x => centralMark G r x
  rw [← a,around_walks]
  have b : (∑ w : Walk G, met w) = #{w : Walk G | w.meets} := by
    unfold met
    rw [sum_boole]
  have c : (∑ w : Walk G, centralMark G w.1.1 w.1.2.2.1) =
      #{w : Walk G | central G w.1.1 w.1.2.2.1} := by
    unfold centralMark
    rw [sum_boole]
  rw [b,c]
  have E : ∀ w : Walk G, ∃ l : Walk G, w.meets → l.1.2.1 = w.1.2.1 ∧ l.1.2.2.1 = w.1.1 ∧
      ∃ g k, Coincidence G l.1.1 w.1.2.1 w.1.2.2.1 g k w.1.1 w.1.2.2.2 := by
    intro w
    by_cases m : w.meets
    · obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h m
      exact ⟨Walk.of (c.hub h),fun _ => ⟨rfl,rfl,g,k,c⟩⟩
    · exact ⟨w,fun n => (m n).elim⟩
  choose f e using E
  have s : #{w : Walk G | w.meets} ≤ #{w : Walk G | central G w.1.1 w.1.2.2.1} := by
    refine card_le_card_of_injOn f (fun w m => ?_) fun w m z n i => ?_
    · have m' : w.meets := by simpa using m
      obtain ⟨-,b,g,k,c⟩ := e w m'
      have t : central G (f w).1.1 (f w).1.2.2.1 := by
        rw [b]
        exact ⟨_,_,g,k,_,c⟩
      simpa using t
    · have m' : w.meets := by simpa using m
      have n' : z.meets := by simpa using n
      obtain ⟨a1,b1,g1,k1,c1⟩ := e w m'
      obtain ⟨a2,b2,g2,k2,c2⟩ := e z n'
      rw [i] at a1 b1 c1
      have u1 : w.1.2.1 = z.1.2.1 := a1.symm.trans a2
      have x1 : w.1.1 = z.1.1 := b1.symm.trans b2
      obtain ⟨⟨x,u,y,v⟩,w⟩ := w
      obtain ⟨⟨x',u',y',v'⟩,z⟩ := z
      change u = u' at u1
      change x = x' at x1
      subst u1 x1
      change Coincidence G _ u y g1 k1 x v at c1
      change Coincidence G _ u y' g2 k2 x v' at c2
      have y1 : y = y' := Diagonal.unique h c1.ru c1.ry c1.uy c2.ry c2.uy
      subst y1
      have v1 : v' = v := fourth_unique h w z
      subst v1
      rfl
  exact_mod_cast s

theorem met_prisms (h : G.IsSRGWith 99 14 1 2) :
    (∑ w : Walk G, met w) ≤
      16632 - 24 * ((prismPairs G).card : ℚ) + 72 * ((grids G).card : ℚ) := by
  classical
  have E : ∀ r x, ∃ z, x ∈ Diagonal.across G r → z ∈ Diagonal.across G r ∧
      Diagonal.common G r z = Diagonal.tips G r x := by
    intro r x
    by_cases m : x ∈ Diagonal.across G r
    · obtain ⟨z,hz,q⟩ := Diagonal.other_corner h m
      exact ⟨z,fun _ => ⟨hz,q⟩⟩
    exact ⟨r,fun a => (m a).elim⟩
  choose f e using E
  have one (r x : V) (m : x ∈ Diagonal.across G r) : 2 * centralMark G r x ≤
      ((2 - Diagonal.directions G r x - Diagonal.directions G r (f r x) +
        Diagonal.coveredTriples G r x + Diagonal.coveredTriples G r (f r x) : ℤ) : ℚ) := by
    obtain ⟨fz,q⟩ := e r x m
    have n1 := Conway99.Cells.closed_nonneg G r x
    have n2 := Conway99.Cells.closed_nonneg G r (f r x)
    unfold centralMark
    by_cases c : central G r x
    · obtain ⟨u,y,g,k,v,c'⟩ := c
      have rv := (Diagonal.mem_across (G := G)).mpr
        ⟨((c'.rev h).end_apart h).1.symm,fun i => ((c'.rev h).end_apart h).2.1 i.symm⟩
      have i : f r x = v := Diagonal.corner_unique h fz rv (q.trans (c'.marks h).symm)
      rw [ite_eq_left ⟨u,y,g,k,v,c'⟩,i,c'.no_direction h,(c'.rev h).no_direction h]
      rw [i] at n2
      have t : (2 : ℤ) ≤ 2 - 0 - 0 + Diagonal.coveredTriples G r x + Diagonal.coveredTriples G r v
          := by
        linarith only [n1,n2]
      have t' : ((2 : ℤ) : ℚ) ≤ _ := Int.cast_le.mpr t
      push_cast at t' ⊢
      linarith only [t']
    · rw [ite_eq_right c]
      have t := Diagonal.direction_cost h m fz q
      have t' : ((0 : ℤ) : ℚ) ≤ ((2 - Diagonal.directions G r x - Diagonal.directions G r (f r x) +
        Diagonal.coveredTriples G r x + Diagonal.coveredTriples G r (f r x) : ℤ) : ℚ) :=
          Int.cast_le.mpr (by linarith only [t])
      push_cast at t' ⊢
      linarith only [t']
  have row (r : V) : 2 * ∑ x ∈ Diagonal.across G r, centralMark G r x ≤
      ((168 - 2 * ∑ x ∈ Diagonal.across G r, Diagonal.directions G r x +
        2 * ∑ x ∈ Diagonal.across G r, Diagonal.coveredTriples G r x : ℤ) : ℚ) := by
    have s := sum_le_sum (one r)
    rw [← mul_sum,← Int.cast_sum] at s
    have a := Diagonal.sum_opposite h r (f r) (fun x m => e r x m) (Diagonal.directions G r)
    have b := Diagonal.sum_opposite h r (f r) (fun x m => e r x m) (Diagonal.coveredTriples G r)
    have c : (∑ x ∈ Diagonal.across G r, (2 - Diagonal.directions G r x -
        Diagonal.directions G r (f r x) + Diagonal.coveredTriples G r x +
          Diagonal.coveredTriples G r (f r x))) =
        168 - 2 * ∑ x ∈ Diagonal.across G r, Diagonal.directions G r x +
          2 * ∑ x ∈ Diagonal.across G r, Diagonal.coveredTriples G r x := by
      simp only [sum_add_distrib,sum_sub_distrib,a,b,sum_const,Diagonal.count_across h,nsmul_eq_mul]
      push_cast
      ring
    rw [c] at s
    exact s
  have total := sum_le_sum (s := univ) fun r _ => row r
  rw [← mul_sum,← Int.cast_sum] at total
  have p : (∑ r, ∑ x ∈ Diagonal.across G r, Diagonal.directions G r x) =
      12 * ((prismPairs G).card : ℤ) := by exact_mod_cast Diagonal.prism_count h
  have q : (∑ r, ∑ x ∈ Diagonal.across G r, Diagonal.coveredTriples G r x) =
      36 * ((grids G).card : ℤ) := Diagonal.grid_count h
  have c : (∑ r, (168 - 2 * ∑ x ∈ Diagonal.across G r, Diagonal.directions G r x +
      2 * ∑ x ∈ Diagonal.across G r, Diagonal.coveredTriples G r x)) =
      16632 - 24 * ((prismPairs G).card : ℤ) + 72 * ((grids G).card : ℤ) := by
    simp only [sum_add_distrib,sum_sub_distrib,←
        mul_sum,p,q,sum_const,card_univ,h.card,nsmul_eq_mul]
    push_cast
    ring
  rw [c] at total
  push_cast at total
  linarith only [total,met_central h]

end Conway99.Correspondence
