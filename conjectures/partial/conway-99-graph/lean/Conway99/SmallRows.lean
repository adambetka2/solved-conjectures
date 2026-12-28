module

public import Conway99.SupportMoments

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V} {w : V → ℤ} {x : V}

def positive (w : V → ℤ) := univ.filter fun i => 0 < w i

omit [DecidableEq V] in
@[simp] lemma mem_positive : x ∈ positive w ↔ 0 < w x := by simp [positive]

omit [DecidableEq V] in
lemma positive_inside (w : V → ℤ) : positive w ⊆ carrier w :=
  fun _ m => mem_carrier.mpr (mem_positive.mp m).ne'

omit [DecidableEq V] in
lemma separated (w : V → ℤ) : Disjoint (positive w) (positive (-w)) := by
  rw [disjoint_left]
  intro i hi hj
  simp only [mem_positive,Pi.neg_apply] at hi hj
  omega

lemma split_size (w : V → ℤ) : (positive w).card + (positive (-w)).card = (carrier w).card := by
  rw [← card_union_of_disjoint (separated w)]
  congr 1
  ext i
  simp only [mem_union,mem_positive,mem_carrier,Pi.neg_apply]
  omega

omit [DecidableEq V] in
lemma Balanced.neg (b : Balanced G S w) : Balanced G S (-w) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    apply b.inside
    simpa using hi
  · simp [b.zero]
  · intro x hx
    simp [b.outside x hx]

lemma Balanced.small_signs (h : G.IsSRGWith 99 14 1 2)
    (b : Balanced G S w) (a : ∀ i, |w i| ≤ 1) :
    (carrier w).card = 2 * (positive w).card ∧
    124 * ((positive w).card : ℤ) - 24 * (positive w).card ^ 2 ≤ 4 * S.card := by
  have E (i : V) : w i = mark (positive w) i - mark (positive (-w)) i := by
    simp only [mark,mem_positive,Pi.neg_apply]
    have := abs_le.mp (a i)
    split_ifs <;> omega
  have T := b.zero
  rw [sum_congr rfl (fun i _ => E i),sum_sub_distrib,mark_sum,mark_sum] at T
  have hn : (positive (-w)).card = (positive w).card := by omega
  refine ⟨by have := split_size w; omega,sign_limit h (separated w)
    ((positive_inside w).trans b.inside) ((positive_inside (-w)).trans b.neg.inside) hn ?_⟩
  intro x hx
  have e := b.outside x hx
  rw [sum_congr rfl fun y _ => by rw [E y,mul_sub,mul_comm (edge G x y),
    mul_comm (edge G x y)],sum_sub_distrib,sum_mark,sum_mark] at e
  exact sub_eq_zero.mp e

lemma Balanced.tiny (h : G.IsSRGWith 99 14 1 2)
    (b : Balanced G S w) (hw : w ≠ 0) (m : S.card ≤ 17) : 10 ≤ energy w := by
  have r := b.support_two hw
  have d := support_energy w
  have f := single_limit h (S := S) (fun _ hx => b.no_single hx)
  have q : 7 ≤ (carrier w).card := by
    by_contra! e
    have l : 2 ≤ ((carrier w).card : ℤ) := by omega
    have u : ((carrier w).card : ℤ) ≤ 6 := by omega
    have t : (S.card : ℤ) ≤ 17 := by omega
    nlinarith
  by_contra! he
  have a : ∀ i, |w i| ≤ 1 := by
    by_contra! ex
    have := energy_excess (w := w) (ex.imp fun _ j => by omega)
    omega
  have ⟨s,t⟩ := b.small_signs h a
  have g : (positive w).card = 4 := by omega
  rw [g] at t
  norm_num at t
  omega

lemma Balanced.small (h : G.IsSRGWith 99 14 1 2)
    (b : Balanced G S w) (hw : w ≠ 0) (m : S.card ≤ 37) :
    energy w = 2 ∨ 8 ≤ energy w := by
  by_cases e : 8 ≤ energy w
  · exact Or.inr e
  have r := b.support_two hw
  have d := support_energy w
  obtain ⟨l,hl⟩ := even_energy b.zero
  have c : (carrier w).card ≠ 3 := by
    intro q
    have f := three_limit h b.inside fun x hx =>
      ⟨b.no_single hx,by have := b.no_cosingle hx; omega⟩
    rw [q] at f
    norm_num at f
    omega
  by_cases g : (carrier w).card = 2
  · obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp g
    have z := row_on_carrier w (fun _ => 1)
    rw [eq,sum_pair ne,one_mul,one_mul] at z
    simp only [one_mul,b.zero] at z
    have t := row_on_carrier w w
    simp only [eq,sum_pair ne,← sq] at t
    change w i ^ 2 + w j ^ 2 = energy w at t
    have a : w i = -w j := by omega
    rw [a,neg_sq] at t
    have p : -1 ≤ w j ∧ w j ≤ 1 := by
      constructor <;> by_contra! y <;> nlinarith
    left
    nlinarith
  have a : ∀ i, |w i| ≤ 1 := by
    by_contra! ex
    have := energy_excess (w := w) (ex.imp fun _ j => by omega)
    omega
  have ⟨s,t⟩ := b.small_signs h a
  have p : (positive w).card = 2 ∨ (positive w).card = 3 := by omega
  rcases p with f|f <;> rw [f] at t <;> norm_num at t <;> omega

end Conway99.Transport
