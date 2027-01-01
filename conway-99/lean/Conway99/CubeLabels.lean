module

public import Conway99.SignLabels
public import Conway99.ElevenBlocks

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {f : V → ℂ} {x y z u v : V}

structure CubeLabel (G : _root_.SimpleGraph V) (f : V → ℂ) : Prop extends UnitLabel G f where
  cube : ∀ x, (f x)^3 = 1

lemma CubeLabel.ne_zero (p : CubeLabel G f) (x : V) : f x ≠ 0 := by
  intro e
  have k := p.cube x
  rw [e] at k
  norm_num at k

lemma cube_triangle (h : G.IsSRGWith 99 14 1 2) (p : CubeLabel G f) (a : G.Adj x y)
    (b : G.Adj x z) (c : G.Adj y z) : (f y = f x ∧ f z = f x) ∨ f x + f y + f z = 0 := by
  have n {w : V} (e : f w = -f x) : False := by
    have k := p.cube w
    rw [e,Odd.neg_pow (by decide),p.cube x] at k
    norm_num at k
  rcases unit_label_triangle h p.toUnitLabel a b c with ⟨i,j⟩|k
  · exact .inl ⟨i.resolve_right n,j.resolve_right n⟩
  exact .inr k

lemma cube_distinct (p : CubeLabel G f) (s : f x + f y + f z = 0) : f x ≠ f y := by
  intro e
  have k : f z = -2 * f y := by linear_combination s - e
  have q := p.cube z
  rw [k,mul_pow,p.cube y] at q
  norm_num at q

noncomputable def alike (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ℂ) (x : V) :
    Finset V := by
  classical exact (G.neighborFinset x).filter fun y => f y = f x

lemma mem_alike : y ∈ alike G f x ↔ G.Adj x y ∧ f y = f x := by
  classical
  unfold alike
  simp

lemma turn_alike (h : G.IsSRGWith 99 14 1 2) (p : CubeLabel G f) (x : V) :
    2 * turnValue G f x = 3 * (alike G f x).card - 14 := by
  classical
  have m := around_mate h f x
  have a : 2 * turnValue G f x = ∑ y ∈ G.neighborFinset x, star (f x) * (f y + f (mate h x y)) := by
    rw [← mul_sum,sum_add_distrib,m]
    unfold turnValue around
    ring
  have b : ∑ y ∈ G.neighborFinset x, star (f x) * (f y + f (mate h x y)) =
      ∑ y ∈ G.neighborFinset x, ((-1 : ℂ) + if f y = f x then 3 else 0) := by
    refine sum_congr rfl fun y m => ?_
    have g : G.Adj x y := by simpa using m
    have o := mate_adj h g
    rcases cube_triangle h p g o.1 o.2 with ⟨i,j⟩|k
    · rw [i,j,if_pos rfl]
      linear_combination 2 * p.unit x
    rw [if_neg (cube_distinct p k).symm]
    linear_combination star (f x) * k - p.unit x
  rw [a,b,sum_add_distrib,sum_const,← sum_filter,sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x]
  unfold alike
  simp only [nsmul_eq_mul]
  push_cast
  ring

lemma turn_edge (h : G.IsSRGWith 99 14 1 2) (p : CubeLabel G f) (a : G.Adj x u) :
    turnValue G f u = turnValue G f x := by
  have s := around_edge h p.toUnitLabel a
  have o := mate_adj h a
  have e : turnValue G f u - turnValue G f x = star (f u) * (f x + f (mate h x u)) -
      star (f x) * (f u + f (mate h x u)) := by
    unfold turnValue
    linear_combination star (f x) * star (f u) * s -
      star (f u) * (around G f u - f x - f (mate h x u)) * p.unit x +
      star (f x) * (around G f x - f u - f (mate h x u)) * p.unit u
  apply sub_eq_zero.mp
  rw [e]
  rcases cube_triangle h p a o.1 o.2 with ⟨i,j⟩|k
  · rw [i,j]; ring
  linear_combination (star (f u) - star (f x)) * k - p.unit u + p.unit x

lemma alike_two (h : G.IsSRGWith 99 14 1 2) (p : CubeLabel G f) (n : ∃ x y, f x ≠ f y) (x : V) :
    (alike G f x).card = 2 := by
  classical
  have e (x y : V) : turnValue G f x = turnValue G f y := by
    by_cases i : x = y
    · rw [i]
    by_cases a : G.Adj x y
    · exact (turn_edge h p a).symm
    obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨i,a⟩)
    exact ((turn_edge h p q.2.2.2.1).trans (turn_edge h p q.2.2.1)).symm
  let c := turnValue G f x
  let m := (alike G f x).card
  have cm : 2 * c = 3 * m - 14 := turn_alike h p x
  have r (y : V) : around G f y = c * f y := by
    have t := e y x
    change star (f y) * around G f y = c at t
    linear_combination f y * t - around G f y * p.unit y
  have tot : (14 - c) * ∑ y, f y = 0 := by
    have s := around_swap h f (fun _ => 1)
    have one (y : V) : around G (fun _ => (1 : ℂ)) y = 14 := by
      simp [around,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular y]
    simp only [one,r,one_mul,← mul_sum] at s
    linear_combination -s
  have quad : (c^2 + c - 12) * f x = 2 * ∑ y, f y := by
    have t := label_twice h f x
    change ∑ u ∈ G.neighborFinset x, around G f u = 12 • f x - around G f x + 2 • ∑ y, f y at t
    simp only [r,← mul_sum] at t
    change c * around G f x = _ at t
    rw [r] at t
    simp only [nsmul_eq_mul] at t
    push_cast at t
    linear_combination t
  have mz : ((3 * m - 20) * (3 * m - 6) : ℂ) = 0 ∨ (m : ℂ) = 14 := by
    rcases mul_eq_zero.mp tot with s|s
    · right
      linear_combination -(2/3 : ℂ) * s - cm / 3
    left
    rw [s,mul_zero] at quad
    have t := (mul_eq_zero.mp quad).resolve_right (p.ne_zero x)
    have k : c = (3 * m - 14) / 2 := by linear_combination cm / 2
    rw [k] at t
    linear_combination 4 * t
  rcases mz with s|s
  · have s' : ((3 * m - 20) * (3 * m - 6) : ℤ) = 0 := by exact_mod_cast s
    rcases mul_eq_zero.mp s' with t|t <;> omega
  exfalso
  have full (y : V) : (alike G f y).card = 14 := by
    have a := turn_alike h p y
    rw [e y x] at a
    have b : ((alike G f y).card : ℂ) = m := by
      change 2 * c = _ at a
      linear_combination (cm - a) / 3
    have d : (alike G f y).card = m := by exact_mod_cast b
    rw [d]
    exact_mod_cast s
  have step {y w : V} (a : G.Adj y w) : f w = f y := by
    have q : alike G f y = G.neighborFinset y := by
      refine eq_of_subset_of_card_le (filter_subset _ _) ?_
      rw [full,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular y]
    have i : w ∈ alike G f y := by rw [q]; simpa using a
    exact (mem_alike.mp i).2
  obtain ⟨a,b,n⟩ := n
  apply n
  by_cases i : a = b
  · rw [i]
  by_cases g : G.Adj a b
  · exact (step g).symm
  obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨i,g⟩)
  exact ((step q.2.2.2.1).trans (step q.2.2.1)).symm

lemma alike_mate (h : G.IsSRGWith 99 14 1 2) (p : CubeLabel G f) (n : ∃ x y, f x ≠ f y)
    (a : G.Adj x y) (e : f y = f x) (b : G.Adj x z) (g : f z = f x) : z = y ∨ z = mate h x y := by
  classical
  have o := mate_adj h a
  have m : f (mate h x y) = f x := by
    rcases cube_triangle h p a o.1 o.2 with t|t
    · exact t.2
    exact (cube_distinct p t e.symm).elim
  have s : ({y,mate h x y} : Finset V) ⊆ alike G f x := by
    intro w i
    rcases mem_insert.mp i with rfl|i
    · exact mem_alike.mpr ⟨a,e⟩
    rw [mem_singleton.mp i]
    exact mem_alike.mpr ⟨o.1,m⟩
  have q := eq_of_subset_of_card_le s (by rw [alike_two h p n,card_pair o.2.ne])
  have i : z ∈ ({y,mate h x y} : Finset V) := by rw [q]; exact mem_alike.mpr ⟨b,g⟩
  simpa using i

end Conway99.Correspondence
