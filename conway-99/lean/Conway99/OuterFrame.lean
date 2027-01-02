module

public import Conway99.OuterTest

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] (H : Submodule ℚ (V → ℚ))

noncomputable def outerFrame : Matrix V V ℚ :=
  Matrix.of fun i j => (faceColumn H j).val i

noncomputable def frameEnergy (w : V → ℚ) : ℚ :=
  ∑ j, ∑ k, w j * w k * (outerFrame H j k)^2

def OuterLossBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T E F : Finset V, G.IsNClique 3 T → OuterSamples G T E F →
      finrank ℚ (outerTest G T E F) ≤ finrank ℚ (squareSpace G) + 14

lemma outer_frame_symm : (outerFrame H).IsSymm := by
  ext i j
  change (faceColumn H i).val j = (faceColumn H j).val i
  rw [← faceColumn_pair H j (faceColumn H i),← faceColumn_pair H i (faceColumn H j)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma outer_frame_fix {f : V → ℚ} (p : f ∈ H) : outerFrame H *ᵥ f = f := by
  funext i
  rw [mulVec_apply,dotProduct]
  refine Eq.trans ?_ (faceColumn_pair H i ⟨f,p⟩)
  exact sum_congr rfl fun j _ => congrArg (· * f j) ((outer_frame_symm H).apply i j).symm

lemma outer_frame_mul {K : Submodule ℚ (V → ℚ)} (l : K ≤ H) :
    outerFrame H * outerFrame K = outerFrame K := by
  ext i j
  exact congrFun (outer_frame_fix H (l (faceColumn K j).property)) i

lemma outer_frame_trace : (outerFrame H).trace = (finrank ℚ H : ℚ) := faceMass_sum H

lemma outer_frame_inactive {i : V} (m : ¬ columnActive H i) (j : V) :
    outerFrame H i j = 0 := by
  by_contra n
  exact m ⟨_,(faceColumn H j).property,n⟩

lemma outer_frame_active {i : V} (m : columnActive H i) : 0 < faceMass H i := by
  refine lt_of_le_of_ne (faceMass_nonneg H i) ?_
  obtain ⟨w,p,n⟩ := m
  intro e
  have a := faceMass_eval H i ⟨w,p⟩
  rw [← e,zero_mul] at a
  exact n (sq_eq_zero_iff.mp (le_antisymm a (sq_nonneg _)))

lemma frame_energy_trace (w : V → ℚ) :
    let U := outerFrame H * diagonal w * outerFrame H
    (U * U).trace = frameEnergy H w ∧ U.trace = ∑ j, w j * faceMass H j := by
  have a := outer_frame_mul H (K := H) le_rfl
  let P := outerFrame H
  change P * P = P at a
  dsimp only
  constructor
  · have e : (P * diagonal w * P) * (P * diagonal w * P) =
        P * (diagonal w * P * diagonal w * P) := by
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc P P,a]
    change ((P * diagonal w * P) * (P * diagonal w * P)).trace = _
    rw [e,trace_mul_comm,Matrix.mul_assoc _ P P,a]
    rw [Matrix.trace,frameEnergy]
    refine sum_congr rfl fun j _ => ?_
    change (diagonal w * P * diagonal w * P) j j = _
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    change w j * outerFrame H j k * w k * outerFrame H k j = _
    rw [(outer_frame_symm H).apply j k]
    ring
  change (P * diagonal w * P).trace = _
  rw [trace_mul_comm,← Matrix.mul_assoc,a,trace_mul_comm,Matrix.trace]
  exact sum_congr rfl fun j _ => Matrix.diagonal_mul _ _ _ _

lemma frame_local_bound {K : Submodule ℚ (V → ℚ)} (l : K ≤ H)
    (b : finrank ℚ H ≤ finrank ℚ K + 3)
    (w : V → ℚ) (z : ∀ i, ∀ f ∈ K, w i * f i = 0) :
    3/5 * (∑ j, w j * faceMass H j) - 27/100 ≤ frameEnergy H w := by
  let P := outerFrame H
  let R := outerFrame K
  let U := P * diagonal w * P
  let Q := P - R
  have hp : P * P = P := outer_frame_mul H le_rfl
  have hr : R * R = R := outer_frame_mul K le_rfl
  have a : P * R = R := outer_frame_mul H l
  have ps : P.IsSymm := outer_frame_symm H
  have rs : R.IsSymm := outer_frame_symm K
  have b' := congrArg transpose a
  rw [transpose_mul,ps.eq,rs.eq] at b'
  have qq : Q * Q = Q := by
    unfold Q
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hp,hr,a,b',sub_self,sub_zero]
  have qt : Q.trace ≤ 3 := by
    unfold Q P R
    rw [trace_sub,outer_frame_trace,outer_frame_trace,sub_le_iff_le_add']
    exact_mod_cast b
  have d : diagonal w * R = 0 := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact z i _ (faceColumn K j).property
  have uq : U * Q = U := by
    unfold U Q
    rw [Matrix.mul_sub,Matrix.mul_assoc _ P P,hp,Matrix.mul_assoc _ P R,a,
      Matrix.mul_assoc P (diagonal w) R,d,Matrix.mul_zero,sub_zero]
  have us : U.IsSymm := by
    unfold U
    rw [Matrix.IsSymm,transpose_mul,transpose_mul,ps.eq,diagonal_transpose,Matrix.mul_assoc]
  have qs : Q.IsSymm := ps.sub rs
  let D := U - (3/10 : ℚ) • Q
  have ds : D.IsSymm := us.sub (qs.smul _)
  have f : 0 ≤ (D * D).trace := by
    rw [← entry_trace ds]
    exact entry_nonneg _
  obtain ⟨e,g⟩ := frame_energy_trace H w
  change (U * U).trace = _ at e
  change U.trace = _ at g
  unfold D at f
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,qq,uq,trace_sub,trace_sub,trace_sub,trace_smul,
    trace_smul,trace_smul,trace_smul,trace_mul_comm Q U,uq,e,g] at f
  simp only [smul_eq_mul] at f
  linarith

def frameWeight (k : ℚ) : ℚ := 7/4 - (8-k)/7

lemma frame_discriminant (s : ℚ) (hs : 1 ≤ s) :
    0 < 432*s^4 + 6936*s^3 - 37965*s^2 + 49994*s - 784 := by
  let v := s-2
  have e : 432*s^4 + 6936*s^3 - 37965*s^2 + 49994*s - 784 =
      432*v^4 + 10392*(v+1)*v^2 + 3627*v^2 - 4810*v + 9744 := by
    unfold v
    ring
  rw [e]
  have g : 0 ≤ v+1 := by unfold v; linarith
  nlinarith only [mul_nonneg g (sq_nonneg v),sq_nonneg (v^2),sq_nonneg (v-2/3)]

lemma frame_scalar {k a b : ℚ} (ka : 0 ≤ k) (kb : k ≤ 7 ∨ k = 8)
    (pa : 0 < a) (c : 16*a^2 ≤ k*b) :
    let t := frameWeight k
    49/4*a^2 + 161/40*a <
      3/5*(k+1/2-t)*a + 2*t*b + (t-t^2)*a^2 + 10/9*(14-k)*a^2 + 27/800*(8-k) := by
  dsimp only
  have pk : 0 < k := lt_of_le_of_ne ka (by
    intro e
    rw [← e,zero_mul] at c
    nlinarith [sq_pos_of_pos pa])
  let t := frameWeight k
  let A := 32*t + k*(t-t^2+10/9*(14-k)-49/4)
  let B := 3/5*(k+1/2-t)-161/40
  let C := 27/800*(8-k)
  have f : 0 < A*a^2 + k*B*a + k*C := by
    rcases kb with w|w
    · have d : 0 < 4*A*C-k*B^2 := by
        have u := frame_discriminant (8-k) (by linarith)
        unfold A B C t frameWeight
        linarith only [u]
      have r : 0 < C := by unfold C; linarith
      have g := mul_pos (sq_pos_of_pos pa) d
      apply pos_of_mul_pos_right _ (show 0 ≤ 4*C by positivity)
      nlinarith only [g,sq_nonneg (B*a+2*C),mul_nonneg pk.le (sq_nonneg (B*a+2*C))]
    · unfold A B C t frameWeight
      rw [w]
      nlinarith [sq_nonneg a]
  have pt : 0 ≤ t := by unfold t frameWeight; linarith
  apply lt_of_mul_lt_mul_left _ pk.le
  unfold A B C at f
  change _ < k * (3/5*(k+1/2-t)*a + 2*t*b + (t-t^2)*a^2 + 10/9*(14-k)*a^2 + 27/800*(8-k))
  linarith only [f,mul_le_mul_of_nonneg_left c pt]

end Conway99.Correspondence
