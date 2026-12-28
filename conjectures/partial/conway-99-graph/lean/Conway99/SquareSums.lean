module

public import Conway99.SquareWeights

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
variable {P : V → V → ℤ} {x u y v : V}

def flagSum (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x u : V) (f : V → V → ℤ) := ∑ y, ∑ v, if circuit G x u y v then f y v else 0

def squareSum (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → V → V → ℤ) := ∑ x, ∑ u, flagSum G x u (f x u)

lemma square_rotate (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → V → V → ℤ) :
    squareSum G (fun x u y v => f u y v x) = squareSum G f := by
  unfold squareSum flagSum
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun x _ => ?_
  exact if_congr ⟨fun h => h.rot,fun h => h.rot.rot.rot⟩ rfl rfl

lemma square_reflect (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → V → V → ℤ) :
    squareSum G (fun x u y v => f x v y u) = squareSum G f := by
  unfold squareSum flagSum
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  exact if_congr ⟨fun h => h.rev,fun h => h.rev⟩ rfl rfl

lemma flag_reflect (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x u : V) (f : V → V → ℤ) :
    flagSum G x u (fun y v => f v y) = flagSum G u x f := by
  unfold flagSum
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun y _ => ?_
  exact if_congr ⟨fun h => h.rot.rev,fun h => h.rot.rev⟩ rfl rfl

lemma flag_sub (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x u : V) (f g : V → V → ℤ) :
    flagSum G x u (fun y v => f y v - g y v) = flagSum G x u f - flagSum G x u g := by
  unfold flagSum
  have E (p : Prop) [Decidable p] (a b : ℤ) :
      (if p then a-b else 0) = (if p then a else 0) - (if p then b else 0) := by
    split <;> simp
  simp only [E,sum_sub_distrib]

lemma square_sub (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (f g : V → V → V → V → ℤ) :
    squareSum G (fun x u y v => f x u y v - g x u y v) = squareSum G f - squareSum G g := by
  simp only [squareSum,flag_sub,sum_sub_distrib]

lemma square_add (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (f g : V → V → V → V → ℤ) :
    squareSum G (fun x u y v => f x u y v + g x u y v) = squareSum G f + squareSum G g := by
  simp only [squareSum,flagSum,ite_add_zero,sum_add_distrib]

lemma square_equal {f g : V → V → V → V → ℤ}
    (e : ∀ x u y v, circuit G x u y v → f x u y v = g x u y v) :
    squareSum G f = squareSum G g := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ =>
    sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
  split
  · exact e x u y v (by assumption)
  · rfl

lemma flag_corner (h : G.IsSRGWith 99 14 1 2) (xu : G.Adj x u) (f : V → ℤ) :
    flagSum G x u (fun _ v => f v) =
    ∑ v, if G.Adj x v ∧ u ≠ v ∧ ¬ G.Adj u v then f v else 0 := by
  unfold flagSum
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  split
  · rename_i e
    obtain ⟨xv,ne,d⟩ := e
    have m : x ∈ Diagonal.common G u v := Diagonal.mem_common.mpr ⟨xu.symm,xv.symm⟩
    have a := Diagonal.two h (Diagonal.mem_across.mpr ⟨ne,d⟩)
    have b : ((Diagonal.common G u v).erase x).card = 1 := by rw [card_erase_of_mem m,a]
    obtain ⟨y,e⟩ := card_eq_one.mp b
    have t : y ∈ (Diagonal.common G u v).erase x := by rw [e]; simp
    obtain ⟨yx,w⟩ := mem_erase.mp t
    obtain ⟨uy,vy⟩ := Diagonal.mem_common.mp w
    have r : circuit G x u y v := ⟨yx.symm,ne,xu,uy,vy.symm,xv.symm⟩
    rw [sum_eq_single_of_mem y (mem_univ _) ?_,ite_eq_left r]
    intro z _ nz
    refine ite_eq_right fun g => nz ?_
    have q : z ∈ (Diagonal.common G u v).erase x :=
      mem_erase.mpr ⟨g.1.symm,Diagonal.mem_common.mpr ⟨g.2.2.2.1,g.2.2.2.2.1.symm⟩⟩
    simpa [e] using q
  · rename_i q
    refine sum_eq_zero fun y _ => ite_eq_right fun p => q ?_
    exact ⟨p.2.2.2.2.2.symm,p.2.1,p.rot.missing h⟩

lemma flag_star (h : G.IsSRGWith 99 14 1 2) (xu : G.Adj x u)
    (xv : G.Adj x v) (uv : G.Adj u v) (f : V → ℤ)
    (s : ∀ i, ¬ G.Adj x i → f i = 0) :
    flagSum G x u (fun _ w => f w) = (∑ i, f i) - f u - f v := by
  rw [flag_corner h xu]
  have F (i : V) : (if G.Adj x i ∧ u ≠ i ∧ ¬ G.Adj u i then f i else 0) =
      f i - (if i = u then f u else 0) - (if i = v then f v else 0) := by
    by_cases e : i = u
    · subst i
      simp [uv.ne]
    by_cases a : i = v
    · subst i
      simp [uv,e]
    rw [ite_eq_right e,ite_eq_right a,sub_zero,sub_zero]
    by_cases b : G.Adj x i
    · exact ite_eq_left ⟨b,Ne.symm e,fun q => a (Diagonal.unique h xu b q xv uv)⟩
    simp [b,s i b]
  simp only [F,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]

lemma diagonal_sum (h : G.IsSRGWith 99 14 1 2) (t : TriangleWeights G P) :
    squareSum G (fun x _ y _ => change G P x y ^ 2) = 2 * totalEnergy (change G P) := by
  unfold squareSum flagSum totalEnergy energy
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases e : x = y
  · subst y
    simp [circuit,t.diagonal h]
  by_cases d : G.Adj x y
  · simp [t.edge_zero d]
  obtain ⟨a,b,ab,g⟩ := card_eq_two.mp (Diagonal.two h (Diagonal.mem_across.mpr ⟨e,d⟩))
  have L (u v : V) : circuit G x u y v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
    have f (i : V) : G.Adj x i ∧ G.Adj y i ↔ i = a ∨ i = b := by
      rw [← Diagonal.mem_common,g,mem_insert,mem_singleton]
    have p := f u
    have q := f v
    unfold circuit
    rw [G.adj_comm (u := u) (v := y),G.adj_comm (u := v) (v := x)]
    grind
  have B (u v : V) : (if circuit G x u y v then change G P x y ^ 2 else 0) =
      (if u = a then if v = b then change G P x y ^ 2 else 0 else 0) +
      (if u = b then if v = a then change G P x y ^ 2 else 0 else 0) := by
    simp only [L]
    split_ifs <;> grind
  simp only [B,sum_add_distrib,← ite_sum_zero,sum_ite_eq',ite_eq_left (mem_univ _)]
  ring

end Conway99.Transport
