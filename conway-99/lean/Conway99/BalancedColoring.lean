module

public import Conway99.BalancedSigns

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y z u v t : V} {f : V → ℚ} {r c : ℚ}

open Rigidity

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "D" => diagonal (marker S)

def signBlock (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  diagonal (marker S) * G.adjMatrix ℚ * diagonal (marker S)

local notation "B" => signBlock G S
local notation "H" => gridMatrix S

omit [Fintype V] in
lemma sign_mask (S : Finset V) (x y : V) : gridMatrix S x y = marker S x * marker S y := rfl

lemma sign_block_entry (i j : V) :
    B i j = marker S i * A i j * marker S j := by
  rw [signBlock,Matrix.mul_diagonal,Matrix.diagonal_mul]

lemma sign_block_close : B * D = B := by
  ext i j
  rw [Matrix.mul_diagonal,sign_block_entry,mul_assoc,marker_sq]

lemma sign_block_square : B * B = B * A * D := by
  change B * (D * A * D) = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,sign_block_close]

lemma sign_block_common (i j : V) :
    (B * A) i j = marker S i * ((S ∩ Diagonal.common G i j).card : ℚ) := by
  have t : S ∩ Diagonal.common G i j = (G.neighborFinset j).filter
      (fun z => G.Adj i z ∧ z ∈ S) := by
    ext z
    simp [Diagonal.mem_common,and_assoc,and_comm]
  rw [_root_.SimpleGraph.mul_adjMatrix_apply,t]
  simp only [sign_block_entry,mul_assoc,← mul_sum]
  congr 1
  simp only [_root_.SimpleGraph.adjMatrix_apply,marker,ite_mul,one_mul,zero_mul,← ite_and,sum_boole]

lemma sign_complement (u : ∀ i ∈ S, ∀ j ∉ S, (S ∩ Diagonal.common G i j).card = 1) :
    B * A = B * B + D * J - H := by
  rw [sign_block_square]
  ext i j
  rw [Matrix.sub_apply,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,sign_mask,
    sign_block_common]
  change _ = _ + marker S i * 1 - _
  by_cases a : i ∈ S
  · by_cases b : j ∈ S
    · simp [marker,a,b]
    simp [u i a j b,marker,a,b]
  simp [marker,a]

lemma sign_row (t : ∀ i ∈ S, hit G S i = 9) : B * J = (9 : ℚ) • (D * J) := by
  ext i j
  rw [Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_apply]
  simp only [sign_block_entry,onesMatrix,Matrix.of_apply,mul_one,smul_eq_mul,mul_assoc,← mul_sum]
  have z : ∑ k, A i k * marker S k = (hit G S i : ℚ) := by
    rw [← marker_neighbors]
    exact _root_.SimpleGraph.adjMatrix_mulVec_apply G i (marker S)
  rw [z]
  by_cases a : i ∈ S
  · rw [t i a]; push_cast; ring
  simp [marker,a]

lemma sign_grid_mask : D * J * D = H := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,sign_mask]
  simp [onesMatrix]

lemma sign_grid_right (t : ∀ i ∈ S, hit G S i = 9) : B * H = (9 : ℚ) • H := by
  rw [← sign_grid_mask,← Matrix.mul_assoc,← Matrix.mul_assoc,sign_block_close,sign_row t,
    Matrix.smul_mul]

lemma sign_grid_left (t : ∀ i ∈ S, hit G S i = 9) : H * A * D = (9 : ℚ) • H := by
  have a : Bᵀ = B := by
    rw [signBlock,transpose_mul,transpose_mul,TriangleForest.adjMatrix_transpose,
      diagonal_transpose,← Matrix.mul_assoc]
  have b := congrArg transpose (sign_grid_right (G := G) t)
  rw [transpose_mul,a,(grid_symm _).eq,transpose_smul,(grid_symm _).eq] at b
  have r : H * D = H := by
    ext i j
    rw [Matrix.mul_diagonal,sign_mask,mul_assoc,marker_sq]
  change H * (D * A * D) = _ at b
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,r] at b

lemma sign_cubic (h : G.IsSRGWith 99 14 1 2) (t : ∀ i ∈ S, hit G S i = 9)
    (u : ∀ i ∈ S, ∀ j ∉ S, (S ∩ Diagonal.common G i j).card = 1) :
    B * B * B = (-1 : ℚ) • (B * B) + (12 : ℚ) • B + (13 : ℚ) • H := by
  have a : J * A = (14 : ℚ) • J := by
    have d := congrArg transpose (adjMatrix_mul_ones h)
    rwa [transpose_mul,onesMatrix_transpose,TriangleForest.adjMatrix_transpose,
      transpose_smul,onesMatrix_transpose] at d
  have r := congrArg (fun M => M * A * D) (sign_complement u)
  have f : B * B * A * D = B * B * B := by
    conv_rhs => rw [Matrix.mul_assoc,sign_block_square,← Matrix.mul_assoc,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc B A A,adjMatrix_sq_rat h,Matrix.mul_add,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.smul_mul,sign_block_close,← sign_block_square,sign_row t,Matrix.smul_mul,sign_grid_mask,
    Matrix.sub_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.add_mul,f,sign_grid_left t,
    Matrix.mul_assoc D J A,a,Matrix.mul_smul,Matrix.smul_mul,sign_grid_mask] at r
  linear_combination (norm := module) -r
lemma sign_moments (m : S.card = 54) (t : ∀ i ∈ S, hit G S i = 9) :
    trace B = 0 ∧ (B * B).trace = 486 ∧ trace H = 54 := by
  have a : ∑ i, marker S i = 54 := by simp [marker,m]
  have z (i : V) : (B * B) i i = 9 * marker S i := by
    rw [sign_block_square,Matrix.mul_diagonal,sign_block_common]
    rw [show Diagonal.common G i i = G.neighborFinset i from inter_self _]
    by_cases b : i ∈ S
    · have l := t i b
      rw [Diagonal.hit_eq] at l
      have g : (S ∩ G.neighborFinset i).card = 9 := by omega
      simp [marker,b,g]
    simp [marker,b]
  refine ⟨?_,?_,?_⟩
  · simp [Matrix.trace,sign_block_entry]
  · simp only [Matrix.trace,Matrix.diag_apply,z,← mul_sum,a]
    norm_num
  simpa only [Matrix.trace,Matrix.diag_apply,sign_mask,marker_sq] using a

lemma sign_outer (m : S.card = 54) : H * H = (54 : ℚ) • H := by
  have a : ∑ i, marker S i = 54 := by simp [marker,m]
  ext i j
  have b (k : V) : H i k * H k j = marker S k * H i j := by
    simp only [sign_mask]
    convert congrArg (fun z => z * (marker S i * marker S j)) (marker_sq S k) using 1
    ring
  rw [Matrix.mul_apply,sum_congr rfl fun k _ => b k,← sum_mul,a,Matrix.smul_apply,smul_eq_mul]

omit [DecidableEq V] in
lemma sign_polynomial {X Y : Matrix V V ℚ}
    (l : X * Y = (9 : ℚ) • Y) (r : Y * X = (9 : ℚ) • Y)
    (z : Y * Y = (54 : ℚ) • Y)
    (k : X * X * X = (-1 : ℚ) • (X * X) + (12 : ℚ) • X + (13 : ℚ) • Y) :
    let Q := (1/21 : ℚ) • (X * X + (4 : ℚ) • X) - (13/126 : ℚ) • Y
    Q * Q = Q := by
  dsimp only
  have a : X * X * (X * X) = (13 : ℚ) • (X * X) - (12 : ℚ) • X + (104 : ℚ) • Y := by
    rw [← Matrix.mul_assoc,k,Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.smul_mul,k,r]
    module
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_add,
    Matrix.add_mul]
  rw [a,← Matrix.mul_assoc X X X,k,Matrix.mul_assoc X X Y,l,Matrix.mul_smul,l,r,
    ← Matrix.mul_assoc Y X X,r,Matrix.smul_mul,r,z]
  module

theorem sign_obstruction (h : G.IsSRGWith 99 14 1 2) (m : S.card = 54)
    (t : ∀ i ∈ S, hit G S i = 9) (u : ∀ i ∈ S, ∀ j ∉ S, (S ∩ Diagonal.common G i j).card = 1) :
    False := by
  let Q := (1/21 : ℚ) • (B * B + (4 : ℚ) • B) - (13/126 : ℚ) • H
  have a : H * B = (9 : ℚ) • H := by
    have d : H * D = H := by
      ext i j
      rw [Matrix.mul_diagonal,sign_mask,mul_assoc,marker_sq]
    rw [signBlock,← Matrix.mul_assoc,← Matrix.mul_assoc,d,sign_grid_left t]
  have b : Q * Q = Q := sign_polynomial (sign_grid_right t) a (sign_outer m) (sign_cubic h t u)
  have f : IsIdempotentElem Q.mulVecLin := by
    change Q.mulVecLin * Q.mulVecLin = Q.mulVecLin
    rw [Module.End.mul_eq_comp,← Matrix.mulVecLin_mul,b]
  have g := (LinearMap.IsIdempotentElem.isProj_range Q.mulVecLin f).trace
  rw [Matrix.trace_mulVecLin_eq] at g
  obtain ⟨r,s,w⟩ := sign_moments m t
  have l : Q.trace = 123/7 := by
    unfold Q
    rw [trace_sub,trace_smul,trace_add,trace_smul,trace_smul,r,s,w]
    norm_num
  have v : 7 * Module.finrank ℚ (LinearMap.range Q.mulVecLin) = 123 := by
    exact_mod_cast (show 7 * (Module.finrank ℚ (LinearMap.range Q.mulVecLin) : ℚ) = 123 by
      rw [← g,l]; norm_num)
  omega

theorem full_constant (h : G.IsSRGWith 99 14 1 2) (p : oppositeProduct G f)
    (q : affineLaw G f r c) (s : ∀ i, f i ≠ 0) (a : r = 3 ∨ r = -4) :
    ∃ b : ℚ, ∀ i, f i = b := by
  by_contra n
  obtain ⟨g,v,i,j⟩ := normalized_signs h p q s n
  obtain rfl := sign_positive h v j a
  refine sign_obstruction h (sign_card h v j) ?_ (fun _ x _ y => sign_common h v i j x y)
  intro x m
  rw [sign_partition h v j,mark,ite_eq_left m]
  norm_num

end Conway99.Correspondence
