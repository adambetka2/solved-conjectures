module

public import Conway99.PairCutPairing

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l u v : V} {X Y W : Matrix V V ℚ} {a b c d : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "R" => pairCutFrame G
local notation "δ" => (fun i : V => (Pi.single i (1 : ℚ) : V → ℚ))
local notation "F" => pairCutForm
local notation "Γ" => pairCutOperator G
local notation "H" => pairCutPair

theorem pairCut_reflection (h : G.IsSRGWith 99 14 1 2) (p : PairCutLocal G X)
    {t : ℚ} (w : t = 1 ∨ t = -1) (g : Γ X = ((1 + 65 * t) / 2) • X) :
    R * X * R = (-49 * t) • X := by
  let Y := R * X * R + (49 * t) • X
  have y (i j : V) : Y i j = (R * X * R) i j + 49 * t * X i j := rfl
  have z (i j : V) : Γ X i j = (1 + 65 * t) / 2 * X i j :=
    congrArg (fun M => M i j) g
  have a {i u j v : V} (q : circuit G i u j v) :
      Y i j = -16 * (t * X i j + X u v) := by
    rw [y]
    linarith [pairCut_far h p q,z i j]
  have b {i j : V} (e : G.Adj i j) : Y i j = 16 * (1-t) * X i j := by
    rw [y]
    linarith [pairCut_edge h p e,z i j]
  have m : H Y (Y + (32 * t) • X) = 0 := by
    refine pairCut_sum_zero h (fun i j => Y i j * ((Y + (32 * t) • X) i j)) ?_ ?_ ?_
    · intro i
      rw [y,pairCut_frame_diagonal p,p.diag,mul_zero,add_zero,zero_mul]
    · intro i j e
      rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,b e]
      rcases w with rfl|rfl <;> ring
    intro i u j v q
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,a q,a q.rot,p.symm.apply i j]
    rcases w with rfl|rfl <;> ring
  have n : H Y (Y + (-98 * t) • X) = 0 := by
    have d : Y + (-98 * t) • X = R * X * R + (-49 * t) • X := by
      unfold Y
      module
    rw [d]
    unfold Y
    rw [(pairCut_pair_add _ _ _).1,(pairCut_pair_add _ _ _).2,
      (pairCut_pair_add _ _ _).2,(pairCut_pair_smul _ _ _).2,(pairCut_pair_smul _ _ _).1,
      (pairCut_pair_smul (-49 * t) _ _).2,(pairCut_pair_smul _ _ _).1,
      pairCut_comm X (R * X * R),pairCut_frame_orthogonal h p]
    rcases w with rfl|rfl <;> ring
  have e : Y = 0 := by
    apply pairCut_faithful
    rw [(pairCut_pair_add _ _ _).2,(pairCut_pair_smul _ _ _).2] at m n
    linarith only [m,n]
  calc
    R * X * R = Y + (-49 * t) • X := by unfold Y; module
    _ = _ := by rw [e,zero_add]

lemma pairCut_frame_iff (h : G.IsSRGWith 99 14 1 2) (p : PairCutLocal G X)
    {t : ℚ} :
    R * X * R = (-49 * t) • X ↔ R * X = (-t) • (X * R) := by
  constructor
  · intro q
    have u : (R * X * R) * R = R * ((49 : ℚ) • X) := by
      rw [Matrix.mul_assoc R X,Matrix.mul_assoc R (X * R),pairCut_frame_twice h p.centered]
    rw [q,Matrix.smul_mul,Matrix.mul_smul] at u
    ext i j
    have v := congrArg (fun M => M i j) u
    simp only [Matrix.smul_apply,smul_eq_mul] at v ⊢
    linarith
  intro q
  rw [q,Matrix.smul_mul,pairCut_frame_twice h p.centered]
  module

theorem pairCut_positive_iff (h : G.IsSRGWith 99 14 1 2) (p : PairCutLocal G X) :
    Γ X = (33 : ℚ) • X ↔ shift G X = 0 ∧
    ∀ ⦃i u j v⦄, circuit G i u j v → X i j = -X u v := by
  have fr := pairCut_frame_iff h p (t := 1)
  norm_num at fr
  constructor
  · intro g
    have v := pairCut_reflection h p (t := 1) (.inl rfl) (by norm_num; exact g)
    norm_num at v
    have d := fr.mp v
    constructor
    · have a := pairCut_shift (G := G) X
      rw [d,neg_add_cancel,eq_comm,smul_eq_zero] at a
      exact a.resolve_left (by norm_num)
    intro i u j v' q
    have a := pairCut_far h p q
    rw [g,Matrix.smul_apply,v,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul] at a
    linarith
  rintro ⟨d,f⟩
  have a := pairCut_shift (G := G) X
  rw [d,smul_zero,add_eq_zero_iff_eq_neg] at a
  have u := fr.mpr a
  ext i j
  by_cases n : i = j
  · subst j
    change (if i = i then 0 else _) = _
    rw [ite_eq_left rfl,Matrix.smul_apply,p.diag,smul_zero]
  rw [Matrix.smul_apply,smul_eq_mul]
  by_cases e : G.Adj i j
  · have c := pairCut_edge h p e
    rw [u,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul] at c
    linarith
  obtain ⟨k,l,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,e⟩)
  have c := pairCut_far h p q
  rw [u,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul] at c
  linarith [f q]

end Conway99.Correspondence
