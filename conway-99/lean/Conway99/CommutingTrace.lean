module

public import Conway99.CommutingDefects

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2

local notation "R" => ZMod 4
local notation "A" => G.adjMatrix R
local notation "π₄" => diagonalLiftReduce 2
variable {X Y T C : Matrix V V R}

def squarePulses (G : _root_.SimpleGraph V) (s : R) :=
  Submodule.span R {T : Matrix V V R | ∃ i a j b : V, circuit G i a j b ∧
    T = Matrix.single j i 1 + Matrix.single b a s}

omit [Fintype V] [DecidableEq V] in
lemma commuting_half (c : R) (e : 2*c = 0) : π₄ c = 0 := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective c
  rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have v : (4 : ℤ) ∣ 2*z := by
    have d := ZMod.intCast_zmod_eq_zero_iff_dvd (2*z) 4
    apply d.mp
    push_cast
    exact e
  norm_num
  omega

omit [DecidableEq V] in
lemma commuting_trace_skew (s : ∀ i j, X i j = X j i) (d : ∀ i, X i i = 0)
    (k : ∀ i j, T i j + T j i = 0) : (X * T).trace = 0 := by
  let f : V × V → R := fun p => X p.1 p.2 * T p.2 p.1
  have t : ∑ p ∈ (univ : Finset V) ×ˢ univ, f p = 0 := by
    apply sum_involution (fun p _ => p.swap)
    · rintro ⟨i,j⟩ _
      change X i j * T j i + X j i * T i j = 0
      rw [s j i,← mul_add,k,mul_zero]
    · rintro ⟨i,j⟩ _ n e
      have r : j = i := congrArg Prod.fst e
      exact n (by simp [f,r,d])
    · simp
    · simp
  rw [sum_product] at t
  simpa only [Matrix.trace,diag_apply,Matrix.mul_apply,f] using t

omit [DecidableRel G.Adj] in
lemma commuting_pulse {s : R} (p : ∀ i a j b, circuit G i a j b → X i j + s * X a b = 0)
    (t : T ∈ squarePulses G s) : (X * T).trace = 0 := by
  induction t using Submodule.span_induction with
  | mem t m =>
    obtain ⟨i,a,j,b,v,rfl⟩ := m
    rw [Matrix.mul_add,trace_add,Matrix.trace_mul_single,Matrix.trace_mul_single]
    simpa [mul_comm] using p i a j b v
  | zero => simp
  | add _ _ _ _ a b => rw [Matrix.mul_add,trace_add,a,b,add_zero]
  | smul _ _ _ a => rw [Matrix.mul_smul,trace_smul,a,smul_zero]

omit [DecidableEq V] in
lemma commuting_trace_signed (p : DiagonalLiftSigned G X) (T : Matrix V V R) :
    (X * (A * T + T * A + T)).trace = 0 := by
  have r : A * X + X * A = -X := by
    ext i j
    rw [Matrix.add_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
      _root_.SimpleGraph.mul_adjMatrix_apply,Matrix.neg_apply]
    exact add_eq_zero_iff_eq_neg.mp (p.shift i j)
  rw [Matrix.mul_add,trace_add,Matrix.mul_add,trace_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_mul_cycle X T A,← trace_add,← Matrix.add_mul,add_comm (X * A),r,Matrix.neg_mul,
    trace_neg,neg_add_cancel]
omit [DecidableEq V] in
lemma commuting_trace_equal (p : DiagonalLiftEqual G Y) (T : Matrix V V R) :
    (Y * (A * T - T * A)).trace = 0 := by
  have r : A * Y = Y * A := by
    ext i j
    rw [_root_.SimpleGraph.adjMatrix_mul_apply,
      _root_.SimpleGraph.mul_adjMatrix_apply,p.commutes]
  rw [Matrix.mul_sub,trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_mul_cycle Y T A,r,sub_self]

omit [DecidableEq V] in
lemma commuting_trace_half (s : ∀ i j, X i j = X j i) (d : ∀ i, X i i = 0)
    (e : (X * T).trace = 0) (k : ∀ i j, (T - (2 : R) • C) i j + (T - (2 : R) • C) j i = 0) :
    (X.map π₄ * C.map π₄).trace = 0 := by
  have t := commuting_trace_skew s d k
  rw [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul,e,
    zero_sub,neg_eq_zero] at t
  have u := commuting_half _ t
  simpa only [Matrix.trace,diag_apply,Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul] using u

def PulseTest (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (s : R) :=
  {C : Matrix V V R // ∃ T S : Matrix V V R, S ∈ squarePulses G s ∧
    let H := G.adjMatrix R * T + s • (T * G.adjMatrix R) + (if s = 1 then T else 0) +
      S - (2 : R) • C
    ∀ i j, H i j + H j i = 0}

def pulseRead (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V 𝔽 →ₗ[𝔽] (PulseTest G 1 → 𝔽) × (PulseTest G (-1) → 𝔽) where
  toFun Z := (fun t => (bracket G Z * t.val.map π₄).trace,
    fun t => ((Z + bracket G Z) * t.val.map π₄).trace)
  map_add' X Y := by
    simp only [map_add,Pi.add_def,Prod.mk_add_mk,add_add_add_comm X Y (bracket G X) (bracket G Y),
      Matrix.add_mul,trace_add]
  map_smul' c X := by
    simp only [map_smul,RingHom.id_apply,Pi.smul_def,Prod.smul_mk,← smul_add,
      Matrix.smul_mul,trace_smul]

theorem commuting_pulse_test {Z : Matrix V V 𝔽} (m : Z ∈ rootResidues G x 2) :
    pulseRead G Z = 0 := by
  obtain ⟨X,Y,p,rfl⟩ := m
  have b := p.map π₄
  have f : (X + Y).map π₄ = X.map π₄ + Y.map π₄ := by
    ext; simp only [Matrix.map_apply,Matrix.add_apply,map_add]
  have r : bracket G ((X + Y).map π₄) = X.map π₄ := by
    rw [f,map_add,b.signed.binary.2,b.other.binary.2,add_zero]
  have w : (X + Y).map π₄ + bracket G ((X + Y).map π₄) = Y.map π₄ := by
    rw [r,f,add_right_comm,matrix_same,zero_add]
  apply Prod.ext
  · funext ⟨C,T,S,a,d⟩
    change (bracket G ((X + Y).map π₄) * C.map π₄).trace = 0
    rw [r]
    simp only [one_smul,ite_true] at d
    refine commuting_trace_half p.signed.symm p.signed.diag ?_ d
    rw [Matrix.mul_add,trace_add,commuting_trace_signed p.signed,zero_add]
    exact commuting_pulse (fun i a j b v => by rw [one_mul,p.signed.square v,neg_add_cancel]) a
  funext ⟨C,T,S,a,d⟩
  change (((X + Y).map π₄ + bracket G ((X + Y).map π₄)) * C.map π₄).trace = 0
  rw [w]
  simp only [neg_smul,one_smul,show (-1 : R) ≠ 1 by decide,ite_false,add_zero,
    ← sub_eq_add_neg] at d
  refine commuting_trace_half p.other.symm p.other.diag ?_ d
  rw [Matrix.mul_add,trace_add,commuting_trace_equal p.other,zero_add]
  exact commuting_pulse (fun i a j b v => by rw [neg_one_mul,p.other.square v,add_neg_cancel]) a
noncomputable def pulseRank (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  finrank 𝔽 ((rootResidues G x 1).map (pulseRead G))

theorem commuting_pulse_rank (h : G.IsSRGWith 99 14 1 2) (x : V) :
    pulseRank G x ≤ defectGain G x 1 := by
  have t : rootResidues G x 2 ≤ rootResidues G x 1 ⊓ LinearMap.ker (pulseRead G) :=
    le_inf (commuting_decreasing (one_dvd _)) (fun _ m => LinearMap.mem_ker.mpr (commuting_pulse_test m))
  have a := Submodule.finrank_mono t
  have b := image_dimension (rootResidues G x 1) (pulseRead G)
  have c := commuting_defect_rank h x 1
  rw [pow_one] at c
  have r := commuting_rank h x
  unfold pulseRank
  omega

theorem commuting_pulse_target (h : G.IsSRGWith 99 14 1 2)
    (e : 981 ≤ rootRank G x + pulseRank G x) :
    finrank ℚ (commutingPairs G x) ≤ 90 ∧ finrank ℚ (squareSpace G) ≤ 550 :=
  commuting_defect_target (k := 1) h (e.trans (Nat.add_le_add_left (commuting_pulse_rank h x) _))

end Conway99.Correspondence
