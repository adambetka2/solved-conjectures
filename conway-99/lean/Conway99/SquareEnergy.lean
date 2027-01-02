module

public import Conway99.SquareSums

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
variable {P : V → V → ℤ} {x u y v : V}

lemma flag_zero (e : ¬ G.Adj x u) (f : V → V → ℤ) :
    flagSum G x u f = 0 := by
  simp [flagSum,circuit,e]

lemma flag_factor (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x u : V) (a : ℤ)
    (f : V → V → ℤ) : flagSum G x u (fun y v => a * f y v) = a * flagSum G x u f := by
  simp only [flagSum,mul_sum,mul_ite,mul_zero]

lemma corner_zero (h : G.IsSRGWith 99 14 1 2) (t : TriangleWeights G P) :
    squareSum G (fun x u _ v => signedPart P x u * signedPart P x v) = 0 := by
  refine sum_eq_zero fun x _ => sum_eq_zero fun u _ => ?_
  by_cases e : G.Adj x u
  · obtain ⟨v,xv,uv⟩ := Diagonal.triangle h e
    rw [flag_factor G x u _ (fun _ z => signedPart P x z),
      flag_star h e xv uv (signedPart P x) (fun _ m => t.off m),t.balanced h]
    rw [← sub_add_eq_sub_sub,t.turn_sign e xv uv,sub_zero,mul_zero]
  · exact flag_zero e _

lemma cross_zero (h : G.IsSRGWith 99 14 1 2) (t : TriangleWeights G P) :
    squareSum G (fun x u y v => difference P x u y v * difference P u y v x) = 0 := by
  have a := square_rotate G (fun x u _ v => P v x * P x u)
  have b := square_rotate G (fun x u y v => P v y * P u y)
  have c := square_rotate G (fun x _ y v => P x v * P y v)
  have d := square_rotate G (fun x _ y v => P v y * P x v)
  have r := corner_zero h t
  simp only [signedPart,sub_mul,mul_sub,square_sub] at r
  simp only [difference,sub_mul,mul_sub,square_sub]
  have g : squareSum G (fun x u _ v => P v x * P x u) =
      squareSum G (fun x u _ v => P x u * P v x) := by
    exact square_equal fun _ _ _ _ _ => mul_comm _ _
  have e : squareSum G (fun x u _ v => P x v * P u x) =
      squareSum G (fun x u _ v => P u x * P x v) := by
    exact square_equal fun _ _ _ _ _ => mul_comm _ _
  linarith

def linkEnergy (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℤ) :=
  squareSum G (fun x u y v => difference P x u y v ^ 2)

theorem square_energy (h : G.IsSRGWith 99 14 1 2) (t : TriangleWeights G P) :
    totalEnergy (change G P) = linkEnergy G P := by
  have B : squareSum G (fun x _ y _ => change G P x y ^ 2) =
      squareSum G (fun x u y v =>
        difference P x u y v ^ 2 + difference P u y v x ^ 2 -
        (difference P x u y v * difference P u y v x +
        difference P x u y v * difference P u y v x)) := by
    refine square_equal fun x u y v q => ?_
    rw [q.value h t]
    ring
  rw [diagonal_sum h t,square_sub,square_add,square_add,cross_zero h t,
    square_rotate G (fun x u y v => difference P x u y v ^ 2)] at B
  unfold linkEnergy
  linarith

lemma flag_nonneg (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℤ)
    (x u : V) : 0 ≤ flagSum G x u (fun y v => difference P x u y v ^ 2) := by
  refine sum_nonneg fun y _ => sum_nonneg fun v _ => ?_
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem parallel_of_zero (h : G.IsSRGWith 99 14 1 2) (t : TriangleWeights G P)
    (a : change G P = 0) (q : circuit G x u y v) : P x u = P v y := by
  have z := square_energy h t
  rw [a] at z
  simp only [totalEnergy,energy,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sum_const_zero] at z
  let f (i j k l : V) := if circuit G i j k l then difference P i j k l ^ 2 else 0
  have pos (i j k l : V) : 0 ≤ f i j k l := by
    unfold f
    split <;> first | exact sq_nonneg _ | exact le_rfl
  have eq : linkEnergy G P = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := rfl
  have m : f x u y v ≤ linkEnergy G P := by
    rw [eq]
    refine le_trans (single_le_sum (f := f x u y) (fun l _ => pos _ _ _ l) (mem_univ v)) ?_
    refine le_trans (single_le_sum (f := fun k => ∑ l, f x u k l)
      (fun _ _ => sum_nonneg fun _ _ => pos _ _ _ _) (mem_univ y)) ?_
    refine le_trans (single_le_sum (f := fun j => flagSum G x j (fun k l => difference P x j k l ^ 2))
      (fun j _ => flag_nonneg G P x j) (mem_univ u)) ?_
    exact single_le_sum (f := fun i =>
      ∑ j, flagSum G i j (fun k l => difference P i j k l ^ 2))
      (fun i _ => sum_nonneg fun j _ => flag_nonneg G P i j) (mem_univ x)
  simp only [f,ite_eq_left q,difference] at m
  nlinarith

end Conway99.Transport
