module

public import Conway99.PairCutProducts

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

def pairCutPair (X Y : Matrix V V ℚ) : ℚ := ∑ i, ∑ j, X i j * Y i j

local notation "H" => pairCutPair

omit [DecidableEq V] in
lemma pairCut_comm (X Y : Matrix V V ℚ) : H X Y = H Y X := by
  simp only [pairCutPair,mul_comm]

omit [DecidableEq V] in
lemma pairCut_faithful (p : H X X = 0) : X = 0 := by
  let f : V × V → ℚ := fun v => X v.1 v.2
  have t : f ⬝ᵥ f = 0 := by rw [dotProduct,Fintype.sum_prod_type]; exact p
  ext i j
  exact congrFun (dotProduct_self_eq_zero.mp t) (i,j)

omit [DecidableEq V] in
lemma pairCut_pair_left (B X Y : Matrix V V ℚ) :
    H (B * X) Y = H X (Bᵀ * Y) := by
  unfold pairCutPair
  simp only [Matrix.mul_apply,Matrix.transpose_apply,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  ring

omit [DecidableEq V] in
lemma pairCut_pair_right (B X Y : Matrix V V ℚ) :
    H (X * B) Y = H X (Y * Bᵀ) := by
  unfold pairCutPair
  simp only [Matrix.mul_apply,Matrix.transpose_apply,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

omit [DecidableEq V] in
lemma pairCut_pair_add (X Y W : Matrix V V ℚ) :
    H (X + Y) W = H X W + H Y W ∧ H W (X + Y) = H W X + H W Y := by
  simp only [pairCutPair,Matrix.add_apply,add_mul,mul_add,sum_add_distrib,and_self]

omit [DecidableEq V] in
lemma pairCut_pair_smul (r : ℚ) (X Y : Matrix V V ℚ) :
    H (r • X) Y = r * H X Y ∧ H Y (r • X) = r * H Y X := by
  simp only [pairCutPair,Matrix.smul_apply,smul_eq_mul,mul_sum]
  constructor <;> refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_ <;> ring

lemma pairCut_frame_orthogonal (h : G.IsSRGWith 99 14 1 2) (p : PairCutLocal G X) :
    H (R * X * R) (R * X * R) = 2401 * H X X := by
  have l : R * (R * X) = (49 : ℚ) • X := by
    rw [← Matrix.mul_assoc,pairCut_square h,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,
      Matrix.smul_mul,p.left,smul_zero,add_zero]
  have r : R * X * R * R = (49 : ℚ) • (R * X) := by
    rw [Matrix.mul_assoc R X,Matrix.mul_assoc R (X * R),pairCut_frame_twice h p.centered,
      Matrix.mul_smul]
  rw [pairCut_pair_right,(pairCut_frame_symm (G := G)).eq,r,(pairCut_pair_smul _ _ _).2,
    pairCut_pair_left,(pairCut_frame_symm (G := G)).eq,l,(pairCut_pair_smul _ _ _).2]
  ring

lemma pairCut_count (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v) (r : ℚ) :
    (∑ k, ∑ l, if circuit G i k j l then r else 0) = 2 * r := by
  have z (k l : V) :
      (if circuit G i k j l then r else 0) =
      (if k = u then if l = v then r else 0 else 0) +
      (if k = v then if l = u then r else 0 else 0) := by
    by_cases c : circuit G i k j l
    · rcases common_pair h c q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [c,q.2.1]
      simp [c,q.2.1.symm]
    rw [ite_eq_right c]
    split_ifs <;> try simp
    all_goals subst_vars
    all_goals first | exact (c q).elim | exact (c q.rev).elim
  simp_rw [z,sum_add_distrib]
  simp [Finset.sum_ite_irrel,two_mul]

lemma pairCut_sum_zero (h : G.IsSRGWith 99 14 1 2) (D : V → V → ℚ)
    (z : ∀ i, D i i = 0) (e : ∀ ⦃i j⦄, G.Adj i j → D i j = 0)
    (q : ∀ ⦃i u j v⦄, circuit G i u j v → D i j = -D u v) :
    (∑ i, ∑ j, D i j) = 0 := by
  have t (i j : V) : (∑ u, ∑ v, if circuit G i u j v then D i j else 0) = 2 * D i j := by
    by_cases n : i = j
    · subst j
      simp [z]
    by_cases g : G.Adj i j
    · simp [e g]
    obtain ⟨u,v,c⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,g⟩)
    exact pairCut_count h c _
  have f : (∑ i, ∑ j, ∑ u, ∑ v, if circuit G i u j v then D i j else 0) =
      -(∑ i, ∑ j, ∑ u, ∑ v, if circuit G i u j v then D i j else 0) := by
    simp only [← sum_neg_distrib]
    conv_lhs =>
      arg 2
      ext i
      rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    conv_lhs =>
      arg 2
      ext i
      rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases m : circuit G i u j v
    · rw [ite_eq_left m,ite_eq_left m.rot,q m]
    have w : ¬ circuit G u j v i := fun b => m b.rot.rot.rot
    simp [m,w]
  simp_rw [t,← mul_sum] at f
  linarith

end Conway99.Correspondence
