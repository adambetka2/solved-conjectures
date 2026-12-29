module

public import Conway99.EdgeSilence

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

variable {Y : Matrix V V ℚ} {x y z : V}

lemma sum_exterior (g : V → ℚ) (e : G.Adj x y) (f : G.Adj x z) (u : y ≠ z) :
    ∑ i ∈ exterior G x y z, g i = (G.adjMatrix ℚ *ᵥ g) x - g y - g z := by
  have m : y ∈ G.neighborFinset x := by simpa using e
  have n : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨u.symm,by simpa using f⟩
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,exterior]
  linarith [sum_erase_add _ g m,sum_erase_add _ g n]

lemma parallel_difference (h : G.IsSRGWith 99 14 1 2) (M : Matrix V V ℚ) (a : G.Dart) (i : V) :
    (∑ b ∈ (parallel G).neighborFinset a, (M i b.fst - M i b.snd)) =
      (M * G.adjMatrix ℚ) i a.fst - (M * G.adjMatrix ℚ) i a.snd + M i a.fst - M i a.snd := by
  obtain ⟨z,e,f⟩ := Diagonal.triangle h a.adj
  rw [sum_sub_distrib,parallel_sum h e f,parallel_sum_snd h e f,
    sum_exterior (M i) a.adj e f.ne,sum_exterior (M i) a.adj.symm f e.ne,
    _root_.SimpleGraph.adjMatrix_mulVec_apply,_root_.SimpleGraph.adjMatrix_mulVec_apply,
    _root_.SimpleGraph.mul_adjMatrix_apply,_root_.SimpleGraph.mul_adjMatrix_apply]
  ring

omit [DecidableEq V] in
lemma projected_shift (p : Y ∈ mixed G) {M : Matrix V V ℚ} {r : ℚ}
    (w : M * G.adjMatrix ℚ = r • M) :
    M * Y * G.adjMatrix ℚ = -(r + 1) • (M * Y) := by
  have u : shift G Y = 0 := p.2
  have t := congrArg (fun N => M * N) u
  rw [shift_apply,Matrix.mul_add,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    w,Matrix.smul_mul,Matrix.mul_zero] at t
  rw [neg_smul,add_smul,one_smul]
  exact eq_neg_of_add_eq_zero_left (by rw [← t]; abel)

lemma projected_mode (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ mixed G) (a : G.Dart)
    {M : Matrix V V ℚ} {r : ℚ} (w : M * G.adjMatrix ℚ = r • M) :
    (∑ b ∈ (parallel G).neighborFinset a, ((M * Y).col b.fst - (M * Y).col b.snd)) =
      (-r) • ((M * Y).col a.fst - (M * Y).col a.snd) := by
  funext i
  simp only [Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply]
  rw [parallel_difference h,projected_shift p w,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul]
  ring

theorem parallel_modes (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ squareSpace G) (a : G.Dart) :
    (∑ b ∈ (parallel G).neighborFinset a, edgeDirection G b.fst b.snd Y) =
      (4 : ℚ) • edgeDirection G a.fst a.snd Y ∧
    (∑ b ∈ (parallel G).neighborFinset a,
      ((projE G * Y).col b.fst - (projE G * Y).col b.snd)) =
      (-3 : ℚ) • ((projE G * Y).col a.fst - (projE G * Y).col a.snd) := by
  have l := projected_mode h p.2 a (projF_mul_adjMatrix h)
  rw [neg_neg] at l
  exact ⟨l,projected_mode h p.2 a (projE_mul_adjMatrix h)⟩

end Conway99.Correspondence
