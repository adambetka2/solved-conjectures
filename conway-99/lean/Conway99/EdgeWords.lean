module

public import Conway99.WeightedMultiplicity

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Matrix Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

def foldTrace (E X : Matrix D D ℚ) : ℚ := (X * E).trace

variable {E H R X Y : Matrix D D ℚ}

omit [DecidableEq D] in
lemma fold_add : foldTrace E (X + Y) = foldTrace E X + foldTrace E Y := by
  rw [foldTrace, Matrix.add_mul, trace_add]; rfl

omit [DecidableEq D] in
lemma fold_sub : foldTrace E (X - Y) = foldTrace E X - foldTrace E Y := by
  rw [foldTrace, Matrix.sub_mul, trace_sub]; rfl

omit [DecidableEq D] in
lemma fold_smul (c : ℚ) : foldTrace E (c • X) = c * foldTrace E X := by
  rw [foldTrace, Matrix.smul_mul, trace_smul]; rfl

omit [DecidableEq D] in
lemma fold_cycle (p : Y * E = E * Y) : foldTrace E (X * Y) = foldTrace E (Y * X) := by
  rw [foldTrace, foldTrace, Matrix.mul_assoc, p, ← Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc]

def edgeCore (H R : Matrix D D ℚ) : Matrix D D ℚ :=
  (16 : ℚ) • (H * H) - (24 : ℚ) • H - (124 : ℚ) • 1 + (16 : ℚ) • (R * H) + (20 : ℚ) • (H * R)

def edgeDual (H R : Matrix D D ℚ) : Matrix D D ℚ :=
  (16 : ℚ) • (H * H) - (24 : ℚ) • H - (124 : ℚ) • 1 + (16 : ℚ) • (H * R) + (20 : ℚ) • (R * H)

lemma core_words (p : H * E = E * H) (q : R * E = E * R) (r : R * R = (2 : ℚ) • 1 + R) :
    foldTrace E (edgeDual H R * (((12 : ℚ) • 1 - H) * edgeCore H R)) =
      3840 * foldTrace E (H * (H * (H * H))) - 1152 * foldTrace E (H * (H * (H * (H * R)))) -
      896 * foldTrace E (H * (H * (R * (H * R)))) - 256 * foldTrace E (H * (H * (H * (H * H)))) -
      6624 * foldTrace E (H * (H * H)) + 15152 * foldTrace E (H * (H * (H * R))) +
      7680 * foldTrace E (H * (R * (H * R))) - 30912 * foldTrace E (H * H) -
      3936 * foldTrace E (H * (H * R)) - 107136 * foldTrace E (H * R) + 56048 * foldTrace E H +
      184512 * foldTrace E 1 := by
  have turnH (X : Matrix D D ℚ) : foldTrace E (H * X) = foldTrace E (X * H) :=
    (fold_cycle p).symm
  have turnR (X : Matrix D D ℚ) : foldTrace E (R * X) = foldTrace E (X * R) :=
    (fold_cycle q).symm
  have rr (X : Matrix D D ℚ) : R * (R * X) = (2 : ℚ) • X + R * X := by
    rw [← Matrix.mul_assoc, r, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  have wth : foldTrace E (R * H) = foldTrace E (H * R) := by
    have u := (turnR (H))
    simpa only [Matrix.mul_assoc] using u
  have whth : foldTrace E (H * (R * H)) = foldTrace E (H * (H * R)) := by
    have u0 : foldTrace E (H * (R * H)) = foldTrace E (R * (H * H)) := by
      simpa only [Matrix.mul_assoc] using turnH (R * H)
    have u1 : foldTrace E (R * (H * H)) = foldTrace E (H * (H * R)) := by
      simpa only [Matrix.mul_assoc] using turnR (H * H)
    exact u0.trans (u1)
  have wthh : foldTrace E (R * (H * H)) = foldTrace E (H * (H * R)) := by
    have u := (turnR (H * H))
    simpa only [Matrix.mul_assoc] using u
  have whhth : foldTrace E (H * (H * (R * H))) = foldTrace E (H * (H * (H * R))) := by
    have u0 : foldTrace E (H * (H * (R * H))) = foldTrace E (H * (R * (H * H))) := by
      simpa only [Matrix.mul_assoc] using turnH (H * (R * H))
    have u1 : foldTrace E (H * (R * (H * H))) = foldTrace E (R * (H * (H * H))) := by
      simpa only [Matrix.mul_assoc] using turnH (R * (H * H))
    have u2 : foldTrace E (R * (H * (H * H))) = foldTrace E (H * (H * (H * R))) := by
      simpa only [Matrix.mul_assoc] using turnR (H * (H * H))
    exact u0.trans (u1.trans (u2))
  have whthh : foldTrace E (H * (R * (H * H))) = foldTrace E (H * (H * (H * R))) := by
    have u0 : foldTrace E (H * (R * (H * H))) = foldTrace E (R * (H * (H * H))) := by
      simpa only [Matrix.mul_assoc] using turnH (R * (H * H))
    have u1 : foldTrace E (R * (H * (H * H))) = foldTrace E (H * (H * (H * R))) := by
      simpa only [Matrix.mul_assoc] using turnR (H * (H * H))
    exact u0.trans (u1)
  have wthhh : foldTrace E (R * (H * (H * H))) = foldTrace E (H * (H * (H * R))) := by
    have u := (turnR (H * (H * H)))
    simpa only [Matrix.mul_assoc] using u
  have wthth : foldTrace E (R * (H * (R * H))) = foldTrace E (H * (R * (H * R))) := by
    have u := (turnR (H * (R * H)))
    simpa only [Matrix.mul_assoc] using u
  have whhhth : foldTrace E (H * (H * (H * (R * H)))) = foldTrace E (H * (H * (H * (H * R)))) := by
    have u0 : foldTrace E (H * (H * (H * (R * H)))) = foldTrace E (H * (H * (R * (H * H)))) := by
      simpa only [Matrix.mul_assoc] using turnH (H * (H * (R * H)))
    have u1 : foldTrace E (H * (H * (R * (H * H)))) = foldTrace E (H * (R * (H * (H * H)))) := by
      simpa only [Matrix.mul_assoc] using turnH (H * (R * (H * H)))
    have u2 : foldTrace E (H * (R * (H * (H * H)))) = foldTrace E (R * (H * (H * (H * H)))) := by
      simpa only [Matrix.mul_assoc] using turnH (R * (H * (H * H)))
    have u3 : foldTrace E (R * (H * (H * (H * H)))) = foldTrace E (H * (H * (H * (H * R)))) := by
      simpa only [Matrix.mul_assoc] using turnR (H * (H * (H * H)))
    exact u0.trans (u1.trans (u2.trans (u3)))
  have whthhh : foldTrace E (H * (R * (H * (H * H)))) = foldTrace E (H * (H * (H * (H * R)))) := by
    have u0 : foldTrace E (H * (R * (H * (H * H)))) = foldTrace E (R * (H * (H * (H * H)))) := by
      simpa only [Matrix.mul_assoc] using turnH (R * (H * (H * H)))
    have u1 : foldTrace E (R * (H * (H * (H * H)))) = foldTrace E (H * (H * (H * (H * R)))) := by
      simpa only [Matrix.mul_assoc] using turnR (H * (H * (H * H)))
    exact u0.trans (u1)
  have whthht : foldTrace E (H * (R * (H * (H * R)))) = foldTrace E (H * (H * (R * (H * R)))) := by
    have u0 : foldTrace E (H * (R * (H * (H * R)))) = foldTrace E (R * (H * (H * (R * H)))) := by
      simpa only [Matrix.mul_assoc] using turnH (R * (H * (H * R)))
    have u1 : foldTrace E (R * (H * (H * (R * H)))) = foldTrace E (H * (H * (R * (H * R)))) := by
      simpa only [Matrix.mul_assoc] using turnR (H * (H * (R * H)))
    exact u0.trans (u1)
  have whthth : foldTrace E (H * (R * (H * (R * H)))) = foldTrace E (H * (H * (R * (H * R)))) := by
    have u0 : foldTrace E (H * (R * (H * (R * H)))) = foldTrace E (R * (H * (R * (H * H)))) := by
      simpa only [Matrix.mul_assoc] using turnH (R * (H * (R * H)))
    have u1 : foldTrace E (R * (H * (R * (H * H)))) = foldTrace E (H * (R * (H * (H * R)))) := by
      simpa only [Matrix.mul_assoc] using turnR (H * (R * (H * H)))
    have u2 : foldTrace E (H * (R * (H * (H * R)))) = foldTrace E (R * (H * (H * (R * H)))) := by
      simpa only [Matrix.mul_assoc] using turnH (R * (H * (H * R)))
    have u3 : foldTrace E (R * (H * (H * (R * H)))) = foldTrace E (H * (H * (R * (H * R)))) := by
      simpa only [Matrix.mul_assoc] using turnR (H * (H * (R * H)))
    exact u0.trans (u1.trans (u2.trans (u3)))
  have wthhhh : foldTrace E (R * (H * (H * (H * H)))) = foldTrace E (H * (H * (H * (H * R)))) := by
    have u := (turnR (H * (H * (H * H))))
    simpa only [Matrix.mul_assoc] using u
  have wthhth : foldTrace E (R * (H * (H * (R * H)))) = foldTrace E (H * (H * (R * (H * R)))) := by
    have u := (turnR (H * (H * (R * H))))
    simpa only [Matrix.mul_assoc] using u
  have wthht : foldTrace E (R * (H * (H * R))) = 2 * foldTrace E (H * H) + foldTrace E (H * (H * R)) := by
    rw [← fold_smul, ← fold_add, turnR (H * (H * R))]
    simp only [Matrix.mul_assoc, r, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  have wthhht : foldTrace E (R * (H * (H * (H * R)))) = 2 * foldTrace E (H * (H * H)) + foldTrace E (H * (H * (H * R))) := by
    rw [← fold_smul, ← fold_add, turnR (H * (H * (H * R)))]
    simp only [Matrix.mul_assoc, r, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  simp only [edgeDual, edgeCore, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, rr,
    fold_add, fold_sub, fold_smul, wth, whth, wthh, whhth, whthh, wthhh, wthth, whhhth, whthhh, whthht, whthth, wthhhh, wthhth, wthht, wthhht]
  ring

end Conway99.Correspondence
