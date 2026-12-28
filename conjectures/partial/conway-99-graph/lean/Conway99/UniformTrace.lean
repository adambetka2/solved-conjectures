module

public import Conway99.TriangleTrace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {P : V → V → ℤ}

def residue (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  Matrix.of (edge G) + (3 : ℕ) • constantMatrix V - (3 : ℕ) • (1 : Matrix V V ℤ)

lemma residue_square (h : G.IsSRGWith 99 14 1 2) :
    residue G * residue G = (7 : ℕ) •
      ((3 : ℕ) • (1 : Matrix V V ℤ) - Matrix.of (edge G) + (137 : ℕ) • constantMatrix V) := by
  let J := constantMatrix V
  let A := Matrix.of (edge G)
  have aj : A * J = (14 : ℕ) • J := by
    ext i j
    simp [J,A,Matrix.mul_apply,constantMatrix,degree h]
  have ja : J * A = (14 : ℕ) • J := by
    ext i j
    simp only [J,A,Matrix.mul_apply,constantMatrix,Matrix.of_apply,one_mul,Matrix.smul_apply]
    rw [sum_congr rfl fun k _ => Rigidity.symm k j,degree h]
    norm_num
  have jj : J * J = (99 : ℕ) • J := by
    ext i j
    simp [J,Matrix.mul_apply,constantMatrix,h.card]
  have aa : A * A = (12 : ℕ) • (1 : Matrix V V ℤ) + (2 : ℕ) • J - A := adj_square h
  unfold residue
  simp only [← show A = Matrix.of (edge G) from rfl,← show J = constantMatrix V from rfl,
    sub_mul,add_mul,mul_sub,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,aa,aj,ja,jj]
  abel

lemma residue_nilpotent (h : G.IsSRGWith 99 14 1 2) :
    IsNilpotent ((Int.castRingHom (ZMod 7)).mapMatrix (residue G)) := by
  refine ⟨2,?_⟩
  rw [sq,← map_mul,residue_square h,map_nsmul]
  ext i j
  rw [Matrix.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Matrix.zero_apply]

lemma Selection.residue_trace (t : Selection G P) (h : G.IsSRGWith 99 14 1 2)
    {d : ℤ} (p : ∀ i, loadAt P i = d) : (residue G * Matrix.of P).trace = 396 * d := by
  have r (i : V) : (residue G * Matrix.of P) i i = 4 * d := by
    simp only [residue,sub_mul,add_mul,smul_mul_assoc,one_mul]
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,
      Matrix.of_apply,constantMatrix,one_mul,t.loop]
    have b (j : V) : edge G i j * P j i = P j i := by
      by_cases a : G.Adj i j
      · simp [edge,a]
      simp [t.symmetric j i,t.support a]
    simp only [b,t.weights.column h,p,nsmul_eq_mul]
    ring
  simp only [Matrix.trace,Matrix.diag_apply,r,sum_const,card_univ,h.card,nsmul_eq_mul]
  ring

lemma Selection.load_seven (t : Selection G P) (h : G.IsSRGWith 99 14 1 2)
    {d : ℤ} (p : ∀ i, loadAt P i = d) (z : change G P = 0) : 7 ∣ d := by
  have c : Matrix.of (edge G) * Matrix.of P = Matrix.of P * Matrix.of (edge G) := by
    have a := change_matrix G P
    rw [z] at a
    exact sub_eq_zero.mp a.symm
  have m : Commute (residue G) (Matrix.of P) := by
    show residue G * Matrix.of P = Matrix.of P * residue G
    simp only [residue,sub_mul,add_mul,mul_sub,mul_add,smul_mul_assoc,mul_smul_comm,
      one_mul,mul_one,c,t.weights.uniform h p]
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have q := (Matrix.isNilpotent_trace_of_isNilpotent
    ((m.map (Int.castRingHom (ZMod 7)).mapMatrix).isNilpotent_mul_right
      (residue_nilpotent h))).eq_zero
  rw [← map_mul,reduced_trace,t.residue_trace h p] at q
  have b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp q
  norm_num at b
  omega

theorem uniform_bound (h : G.IsSRGWith 99 14 1 2) (t : Selection G P)
    (n : P ≠ 0) (f : P ≠ edge G) {d : ℤ} (p : ∀ i, loadAt P i = d) :
    144 ≤ totalEnergy (change G P) := by
  refine exchange_energy h (t.weights.exchange h p) t.skew (by norm_num)
    (t.weights.diagonal h) (fun _ _ e => t.weights.edge_zero e) ?_
  intro z
  have b := t.nontrivial h n f p
  have c := t.load_seven h p z
  have nv : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; decide)
  obtain ⟨i⟩ := nv
  have e := t.load_even h i
  rw [p] at e
  omega

end Conway99.Transport
