module

public import Conway99.IsotropicLabels

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def projectedGram (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (Face G) (Face G) (ZMod 3) := incidence G * plane G * (incidence G)ᵀ

lemma row_total (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (L : Face G) :
    ∑ y, incidence G L y = 0 := by
  simp only [incidence, Matrix.of_apply, sum_boole,
    show univ.filter (fun y => y ∈ L.val) = L.val by ext; simp, (triangle_face L).card_eq]
  decide

lemma column_total (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∑ L, incidence G L x = 1 := by
  have b := congrArg (Int.castRingHom (ZMod 3)) (star h x)
  simp only [map_sum, Rigidity.mark, apply_ite (Int.castRingHom _), map_zero, map_one,
    show Int.castRingHom (ZMod 3) 7 = 1 from by decide] at b
  exact b

theorem point_gram (h : G.IsSRGWith 99 14 1 2) :
    (incidence G)ᵀ * incidence G = 1 + G.adjMatrix (ZMod 3) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases a : i = j
  · subst j
    rw [ite_eq_left rfl, _root_.SimpleGraph.adjMatrix_apply, ite_eq_right (G.loopless.irrefl _), add_zero,
      ← column_total h i]
    apply sum_congr rfl
    intro L _
    by_cases q : i ∈ L.val <;> simp [incidence,q]
  rw [ite_eq_right a, zero_add]
  have b := congrArg (Int.castRingHom (ZMod 3)) (faces_cover h i j)
  simp only [map_sum, singleTriangle, Rigidity.edge, apply_ite (Int.castRingHom _),
    map_zero, map_one, ne_eq, a, not_false_eq_true, and_true] at b
  rw [_root_.SimpleGraph.adjMatrix_apply, ← b]
  apply sum_congr rfl
  intro L _
  simp only [Matrix.transpose_apply, incidence, Matrix.of_apply, ite_mul, one_mul, zero_mul, ite_and]

lemma one_label (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (1 : V → ZMod 3) ∈ labels G := by
  apply LinearMap.mem_ker.mpr
  ext L
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Pi.one_apply,
    mul_one, row_total, Pi.zero_apply]

theorem fixed_labels (h : G.IsSRGWith 99 14 1 2) {c : V → ZMod 3} (v : c ∈ labels G) :
    plane G *ᵥ c = c := by
  have k : incidence G *ᵥ c = 0 := LinearMap.mem_ker.mp v
  have z : (Matrix.of fun _ _ : V => (1 : ZMod 3)) *ᵥ c = 0 := by
    exact funext fun _ => label_orthogonal h ⟨1,one_label G⟩ ⟨c,v⟩
  have b : c + G.adjMatrix (ZMod 3) *ᵥ c = 0 := by
    nth_rw 1 [← Matrix.one_mulVec c]
    rw [
      ← Matrix.add_mulVec, ← point_gram h, ← Matrix.mulVec_mulVec, k, Matrix.mulVec_zero]
  rw [plane, Matrix.sub_mulVec, z, zero_sub, eq_neg_of_add_eq_zero_right b, neg_neg]

omit [DecidableEq V] in
lemma restrict_rank {W U K : Type*} [Fintype W] [Fintype U] [Field K]
    (B : Matrix U V K) (X : Matrix V W K)
    (b : LinearMap.ker B.mulVecLin ≤ LinearMap.range X.mulVecLin) :
    (B * X).rank + Module.finrank K (LinearMap.ker B.mulVecLin) = X.rank := by
  have t := (B.mulVecLin.domRestrict (LinearMap.range X.mulVecLin)).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict, ← LinearMap.range_comp, ← mulVecLin_mul,
    LinearMap.ker_domRestrict, (Submodule.comapSubtypeEquivOfLe b).finrank_eq,
    finrank_range_mulVecLin, finrank_range_mulVecLin] at t

theorem projected_rank (h : G.IsSRGWith 99 14 1 2) :
    (projectedGram G).rank + 2 * Module.finrank (ZMod 3) (labels G) = 45 := by
  have k : labels G ≤ LinearMap.range (plane G).mulVecLin :=
    fun c v => ⟨c,fixed_labels h v⟩
  have v : labels G ≤ LinearMap.range (plane G * (incidence G)ᵀ).mulVecLin := by
    intro c b
    obtain ⟨y,e⟩ := label_in_range h b
    exact ⟨y,by rw [mulVecLin_mul, LinearMap.comp_apply, e, mulVecLin_apply, fixed_labels h b]⟩
  have t := restrict_rank (incidence G) _ k
  have u := restrict_rank (incidence G) _ v
  rw [← Matrix.mul_assoc, ← Matrix.rank_transpose (plane G * (incidence G)ᵀ),
    Matrix.transpose_mul, Matrix.transpose_transpose, plane_symm] at u
  rw [plane_rank h] at t
  unfold labels projectedGram
  omega

lemma constant_killed (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    incidence G * (Matrix.of fun _ _ : V => (1 : ZMod 3)) = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, row_total, Matrix.zero_apply]

theorem projected_killed (h : G.IsSRGWith 99 14 1 2) :
    projectedGram G * incidence G = 0 := by
  let J := Matrix.of fun _ _ : V => (1 : ZMod 3)
  have e : plane G * J = J := by
    ext i j
    exact congrFun (fixed_labels h (one_label G)) i
  have t : (incidence G)ᵀ * incidence G = 1 - plane G + J := by
    rw [point_gram h, plane]
    unfold J
    abel
  rw [projectedGram, Matrix.mul_assoc, t, Matrix.mul_assoc, Matrix.mul_add,
    Matrix.mul_sub, Matrix.mul_one, plane_square h, sub_self, zero_add, e, constant_killed]

end Conway99.Ternary
