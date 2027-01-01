module

public import Conway99.TurnedTrace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

variable (h : G.IsSRGWith 99 14 1 2)

local notation "H" => (once (G := G))
local notation "K" => (twice (G := G))
local notation "N" => (allStarts h)
local notation "S" => (starTurn h)

lemma vertex_twice : dartPair K S ≤ 48*1386 - 2*bendMass h := by
  have t := sum_le_sum (s := univ) (fun a _ => twice_star h a)
  rw [sum_sub_distrib,sum_const,card_univ,dart_count h,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum,
    mul_comm (1386 : ℚ)] at t
  exact t

lemma vertex_once : dartPair H S = 48*1386 := by
  have s (a b : G.Dart) : once a b * starTurn h a b = 2 * once a b := by
    by_cases q : once a b = 0
    · simp [q]
    obtain ⟨_,u,v,z⟩ := star_once h q
    rw [starTurn,u,v,z]
    ring
  simp only [dartPair,s,← mul_sum,once_card h,sum_const,card_univ,dart_count h,nsmul_eq_mul,
    Nat.cast_ofNat]
  norm_num

lemma starting_vertex (a : G.Dart) (i : V) :
    starWeight a i + starWeight (turn h a) i + starWeight (turn h (turn h a)) i =
      2 * starWeight a i + 2 * (G.adjMatrix ℚ - 1) (tip h a) i := by
  rw [starWeight,starWeight,starWeight,turn_twice]
  change _ + ((G.adjMatrix ℚ - 1) a.snd i + (G.adjMatrix ℚ - 1) (tip h a) i) +
    ((G.adjMatrix ℚ - 1) (tip h a) i + (G.adjMatrix ℚ - 1) a.fst i) = _
  ring

lemma starting_star (p : (parallel G).Adj a b) :
    starTurn h a b + starTurn h (turn h a) b + starTurn h (turn h (turn h a)) b =
      4 - 4*tipContact h a b := by
  have i : (G.adjMatrix ℚ - 1) (tip h a) b.fst = 0 := by
    simp [(tip_separate h p.symm).symm,
      show ¬ G.Adj (tip h a) b.fst from fun e => tip_missing h p.symm e.symm]
  have j : (G.adjMatrix ℚ - 1) (tip h a) b.snd = 0 := by
    simp [(tip_clear h p.symm).symm,
      show ¬ G.Adj (tip h a) b.snd from fun e => tip_inert h p.symm e.symm]
  have r : tip h a ≠ tip h b := fun e => tip_missing h p (e ▸ tip_left h a)
  have k : (G.adjMatrix ℚ - 1) (tip h a) (tip h b) = tipContact h a b := by
    rw [Matrix.sub_apply,Matrix.one_apply,ite_eq_right r,sub_zero]
    rfl
  obtain ⟨v,w,z⟩ := star_parallel h p
  have m := starting_vertex h a b.fst
  have n := starting_vertex h a b.snd
  have t := starting_vertex h a (tip h b)
  rw [i,v] at m
  rw [j,w] at n
  rw [k] at t
  unfold tip at t
  unfold starTurn
  linarith only [m,n,t,z,v,w]

lemma starting_any (v : once a b ≠ 0) :
    starTurn h a b + starTurn h (turn h a) b + starTurn h (turn h (turn h a)) b =
      4 - 4*tipContact h a b := by
  rcases once_ne v with p|p
  · exact starting_star h p
  have z (a : G.Dart) : starTurn h a b.symm = starTurn h a b := by
    change starWeight a b.snd + starWeight a b.fst - 2 * starWeight a (tip h b.symm) = _
    rw [tip_flip,add_comm]
    rfl
  have t := starting_star h p
  rwa [z,z,z,tipContact,tip_flip] at t

lemma vertex_all : dartPair N S = 96*1386 - 4*returnMass G := by
  rw [pair_all,← prism_mass h,dartPair]
  have v (a b : G.Dart) :
      once a b * (starTurn h a b + starTurn h (turn h a) b + starTurn h (turn h (turn h a)) b) =
        4 * once a b - 4 * (once a b * tipContact h a b) := by
    by_cases u : once a b = 0
    · simp [u]
    rw [starting_any h u]
    ring
  simp only [v,sum_sub_distrib,← mul_sum,once_card h,sum_const,card_univ,dart_count h,
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Conway99.Correspondence
