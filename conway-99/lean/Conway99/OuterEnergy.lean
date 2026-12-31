module

public import Conway99.OuterFrame

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {H : Submodule ℚ (V → ℚ)} {T : Finset V} {i j : V}

local notation "A" => G.adjMatrix ℚ

noncomputable def frameRow (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i : V) (c : ℚ) :
    V → ℚ := fun j => G.adjMatrix ℚ i j + if i = j then c else 0

noncomputable def frameCost (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Submodule ℚ (V → ℚ)) (i : V) : ℚ := frameEnergy H (frameRow G i (1/2))

noncomputable def frameEdges (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Submodule ℚ (V → ℚ)) (i : V) : ℚ :=
  ∑ j ∈ G.neighborFinset i, (outerFrame H j i)^2

lemma frame_row_sum (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i : V)
    (c : ℚ) (f : V → ℚ) :
    (∑ j, frameRow G i c j * f j) = (∑ j ∈ G.neighborFinset i, f j) + c * f i := by
  simp only [frameRow,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [← _root_.SimpleGraph.adjMatrix_mulVec_apply (α := ℚ),mulVec_apply,dotProduct]
  rfl

lemma frame_row_energy (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Submodule ℚ (V → ℚ)) (i : V) (c : ℚ) :
    frameEnergy H (frameRow G i c) =
      (∑ j ∈ G.neighborFinset i, ∑ k ∈ G.neighborFinset i, (outerFrame H j k)^2) +
      2*c*frameEdges G H i + c^2*faceMass H i^2 := by
  have e : (∑ k ∈ G.neighborFinset i, (outerFrame H i k)^2) = frameEdges G H i :=
    sum_congr rfl fun k _ => by rw [(outer_frame_symm H).apply k i]
  unfold frameEnergy
  simp_rw [mul_assoc,← mul_sum]
  rw [frame_row_sum]
  simp_rw [frame_row_sum]
  rw [sum_add_distrib,← mul_sum,e,show outerFrame H i i = faceMass H i from rfl]
  unfold frameEdges
  ring

lemma frame_row_gram (h : G.IsSRGWith 99 14 1 2) (j k : V) :
    (∑ i, frameRow G i (1/2) j * frameRow G i (1/2) k) =
      (if j = k then (49/4 : ℚ) else 0) + 2 := by
  let M := A + (1/2 : ℚ) • (1 : Matrix V V ℚ)
  have a : Mᵀ * M = (49/4 : ℚ) • (1 : Matrix V V ℚ) + (2 : ℚ) • TriangleForest.onesMatrix V := by
    unfold M
    rw [transpose_add,TriangleForest.adjMatrix_transpose,transpose_smul,transpose_one,
      Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,adjMatrix_sq_rat h,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul]
    simp only [Matrix.mul_one]
    module
  have b := congrArg (fun N => N j k) a
  simpa only [M,Matrix.mul_apply,transpose_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,mul_ite,mul_one,mul_zero,TriangleForest.onesMatrix,Matrix.of_apply,frameRow] using b

theorem frame_total (h : G.IsSRGWith 99 14 1 2) (H : Submodule ℚ (V → ℚ)) :
    (∑ i, frameCost G H i) = 49/4 * (∑ j, faceMass H j ^ 2) + 2 * finrank ℚ H := by
  have a (k : V) : (∑ j, (outerFrame H j k)^2) = faceMass H k := faceMass_energy H k
  unfold frameCost frameEnergy
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  simp_rw [← sum_mul,frame_row_gram h,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,
    mem_univ,ite_true,← mul_sum]
  rw [sum_comm (f := fun j k => (outerFrame H j k)^2)]
  simp_rw [a,faceMass_sum]
  rfl

noncomputable def activeSites (H : Submodule ℚ (V → ℚ)) : Finset V := by
  classical
  exact univ.filter (columnActive H)

omit [DecidableEq V] in
lemma active_sites_mem : i ∈ activeSites H ↔ columnActive H i := by
  classical
  simp [activeSites]

def activeNeighbors (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (i : V) := S ∩ G.neighborFinset i

lemma frame_support_sum (i : V) (w : H ≤ eigenspaceF G) (j : V) :
    (∑ k ∈ activeNeighbors G (activeSites H) i, outerFrame H k j) = -4 * outerFrame H i j := by
  rw [sum_subset (show activeNeighbors G (activeSites H) i ⊆ G.neighborFinset i from inter_subset_right)
    (fun k a b => outer_frame_inactive H (fun c => b (mem_inter.mpr ⟨active_sites_mem.mpr c,a⟩)) j)]
  have e := congrFun ((mem_eigenspaceF_iff _).mp (w (faceColumn H j).property)) i
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul] at e
  exact e

lemma frame_active_edges (w : H ≤ eigenspaceF G) (i : V) :
    16 * faceMass H i ^ 2 ≤
      ((activeNeighbors G (activeSites H) i).card : ℚ) * frameEdges G H i := by
  let D := activeNeighbors G (activeSites H) i
  have a := sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℚ)) (fun k => outerFrame H k i)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at a
  rw [frame_support_sum i w,show outerFrame H i i = faceMass H i from rfl] at a
  have b : ∑ k ∈ D, (outerFrame H k i)^2 ≤ frameEdges G H i :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => sq_nonneg _
  exact (by nlinarith only [a] :
    16 * faceMass H i ^ 2 ≤ (D.card : ℚ) * ∑ k ∈ D, (outerFrame H k i)^2).trans
    (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))

lemma frame_inactive_bound (w : H ≤ eigenspaceF G) (n : i ∉ activeSites H)
    (b : (activeNeighbors G (activeSites H) i).card ≤ 10) :
    10/9 * (∑ j ∈ G.neighborFinset i, faceMass H j ^ 2) ≤ frameCost G H i := by
  let D := activeNeighbors G (activeSites H) i
  have z : ¬ columnActive H i := fun m => n (active_sites_mem.mpr m)
  have f : faceMass H i = 0 := outer_frame_inactive H z i
  have e : frameEdges G H i = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [(outer_frame_symm H).apply i j,outer_frame_inactive H z,sq,zero_mul]
  rw [frameCost,frame_row_energy,e,f,mul_zero,add_zero,zero_pow (by decide),mul_zero,add_zero,
    mul_sum]
  refine sum_le_sum fun j hj => ?_
  by_cases r : j ∈ activeSites H
  · have m : j ∈ D := mem_inter.mpr ⟨r,hj⟩
    have g : (∑ k ∈ D, outerFrame H k j) = 0 := by
      rw [frame_support_sum i w,outer_frame_inactive H z, mul_zero]
    have s := sum_erase_add _ (fun k => outerFrame H k j) m
    rw [g,show outerFrame H j j = faceMass H j from rfl] at s
    have u := sum_mul_sq_le_sq_mul_sq (D.erase j) (fun _ => (1 : ℚ)) (fun k => outerFrame H k j)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at u
    rw [eq_neg_of_add_eq_zero_left s,neg_sq] at u
    have l : ((D.erase j).card : ℚ) ≤ 9 := by
      rw [card_erase_of_mem m]
      exact_mod_cast (show D.card - 1 ≤ 9 from Nat.sub_le_iff_le_add.mpr b)
    have t := u.trans (mul_le_mul_of_nonneg_right l (sum_nonneg fun _ _ => sq_nonneg _))
    have y : ∑ k ∈ D, (outerFrame H k j)^2 ≤ ∑ k ∈ G.neighborFinset i, (outerFrame H j k)^2 := by
      refine (sum_le_sum_of_subset_of_nonneg (show D ⊆ G.neighborFinset i from inter_subset_right)
        (fun _ _ _ => sq_nonneg _)).trans_eq ?_
      exact sum_congr rfl fun k _ => by rw [(outer_frame_symm H).apply j k]
    rw [← sum_erase_add _ _ m,show outerFrame H j j = faceMass H j from rfl] at y
    linarith
  have a : faceMass H j = 0 := outer_frame_inactive H (fun c => r (active_sites_mem.mpr c)) j
  rw [a,zero_pow (by decide),mul_zero]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma frame_active_bound (w : H ≤ eigenspaceF G) (p : i ∈ activeSites H)
    (b : (activeNeighbors G (activeSites H) i).card ≤ 8)
    {K : Submodule ℚ (V → ℚ)} (l : K ≤ H) (r : finrank ℚ H ≤ finrank ℚ K + 3)
    (z : ∀ f ∈ K, f i = 0 ∧ ∀ j, G.Adj i j → f j = 0) :
    let a := faceMass H i
    let k : ℚ := (activeNeighbors G (activeSites H) i).card
    49/4*a^2 + 161/40*a <
      frameCost G H i - 3/5*(∑ j ∈ G.neighborFinset i, faceMass H j) + 27/100 +
        3/5*k*a + 10/9*(14-k)*a^2 + 27/800*(8-k) := by
  intro a k
  let t := frameWeight k
  have f := frame_local_bound H l r (frameRow G i (1/2-t)) (by
    intro j v m
    by_cases q : i = j
    · rw [← q,(z v m).1,mul_zero]
    by_cases e : G.Adj i j
    · rw [(z v m).2 j e,mul_zero]
    simp [frameRow,q,e])
  rw [frame_row_sum,frame_row_energy] at f
  have d : k ≤ 7 ∨ k = 8 := by
    unfold k
    exact_mod_cast (show (activeNeighbors G (activeSites H) i).card ≤ 7 ∨
      (activeNeighbors G (activeSites H) i).card = 8 by omega)
  have g := frame_scalar (Nat.cast_nonneg _) d (outer_frame_active H (active_sites_mem.mp p))
    (frame_active_edges w i)
  dsimp only at g
  rw [frameCost,frame_row_energy]
  unfold a t at *
  linarith only [f,g]

end Conway99.Correspondence
