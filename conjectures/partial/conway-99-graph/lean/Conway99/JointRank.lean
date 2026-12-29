module

public import Conway99.JointTrace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "T" => contact G
local notation "U" => reduced G
local notation "B" => potential G
local notation "H" => halfLaplacian G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

local notation "Z" => doubleMove G
local notation "F" => projF G
local notation "D" => negativeLayer G

variable {R : Module.End ℚ (Matrix V V ℚ)}

lemma square_rank_test (h : G.IsSRGWith 99 14 1 2)
    (q : ∀ X, Opposed G (R X))
    (p : ∀ X, R (P X) = R X)
    (k : ∀ X ∈ squareSpace G, R X = 0)
    (s : ∀ X Y, Opposed G X → Opposed G Y → (R X * Y).trace = (X * R Y).trace) (z : ℚ) :
    2 * z * tr R - tr (R ∘ₗ R) ≤
      z^2 * (2079 - Module.finrank ℚ (squareSpace G)) := by
  have e : (signs G).map R = LinearMap.range R := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨X,_,rfl⟩
      exact ⟨X,rfl⟩
    rintro _ ⟨X,rfl⟩
    exact ⟨P X,(sign_proj h).map_mem X,p X⟩
  have v := restrict_rank (signs G) R
  rw [e,signs_dimension h] at v
  have u : squareSpace G ≤ signs G ⊓ LinearMap.ker R :=
    fun X t => ⟨t.1,k X t⟩
  have b : (Module.finrank ℚ (LinearMap.range R) : ℚ) +
      Module.finrank ℚ (squareSpace G) ≤ 2079 := by
    exact_mod_cast (Nat.add_le_add_left (Submodule.finrank_mono u) _).trans_eq v
  let S : Module.End ℚ (Matrix V V ℚ) := (2*z) • LinearMap.id - R
  have t : tr (R ∘ₗ S) ≤ z^2 * Module.finrank ℚ (LinearMap.range R) := by
    apply symmetric_range_bound _ _ (fun X => (q X).symm)
    intro X g
    have r : Opposed G X := by obtain ⟨Y,rfl⟩ := g; exact q Y
    have n := symmetric_trace ((q X).symm.sub (r.symm.smul z))
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,trace_sub,trace_smul,
      smul_eq_mul,trace_mul_comm (R X) X,s X (R X) r (q X)] at n
    simp only [S,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,
      Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul]
    linarith only [n]
  simp only [S,LinearMap.comp_sub,LinearMap.comp_smul,LinearMap.comp_id,map_sub,map_smul,
    smul_eq_mul] at t
  exact t.trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr b) (sq_nonneg _))

def jointMove (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f g l : ℚ) :
    Module.End ℚ (Matrix V V ℚ) :=
  f • (doubleMove G + (12 : ℚ) • signProjection G) + g • contact G + l • negativeLayer G

local notation "Q" => jointMove G

lemma joint_first (h : G.IsSRGWith 99 14 1 2) (f g l : ℚ) :
    tr (Q f g l) = 20790*f + 2079*g + 44*l := by
  simp only [jointMove,map_add,map_smul,double_trace h,negative_trace h,sign_trace h,
    contact_first h,smul_eq_mul]
  ring

lemma joint_rank (h : G.IsSRGWith 99 14 1 2) (f g l z : ℚ) :
    2 * z * (20790*f + 2079*g + 44*l) - tr (Q f g l ∘ₗ Q f g l) ≤
      z^2 * (2079 - Module.finrank ℚ (squareSpace G)) := by
  rw [← joint_first h]
  apply square_rank_test h
  · intro X
    exact (signs G).add_mem ((signs G).add_mem ((signs G).smul_mem _ ((signs G).add_mem
      (double_signs h X) ((signs G).smul_mem _ ((sign_proj h).map_mem X))))
      ((signs G).smul_mem _ (contact_signs h X))) ((signs G).smul_mem _ (negative_signs h X))
  · intro X
    simp only [jointMove,LinearMap.add_apply,LinearMap.smul_apply,double_factor h,contact_factor h,
      negative_factor h,(sign_proj h).map_id _ ((sign_proj h).map_mem X)]
  · intro X p
    have t : L X = 0 := p.2.2
    simp only [jointMove,LinearMap.add_apply,LinearMap.smul_apply,contact_apply,double_mixed h p,
      (sign_proj h).map_id _ p.1,t,map_zero,negative_mixed h p]
    module
  · intro X Y p q
    simp only [jointMove,LinearMap.add_apply,LinearMap.smul_apply,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,double_adjoint h,sign_adjoint h,
      contact_adjoint h,negative_adjoint h p q]

set_option maxHeartbeats 800000 in
lemma joint_second (h : G.IsSRGWith 99 14 1 2) (f g l : ℚ) :
    tr (Q f g l ∘ₗ Q f g l) =
      (tr (Z ∘ₗ Z)+199584)*f^2 + 49896*f*g +
      f*g*(2*tr (Z ∘ₗ T)+tr (T ∘ₗ T)) - g*(f-g)*tr (T ∘ₗ T) +
      (1056+2*tr (D ∘ₗ Z))*f*l + 792*g*l + 44*l^2 := by
  have a : P ∘ₗ P = P := LinearMap.ext fun X => (sign_proj h).map_id _ ((sign_proj h).map_mem X)
  have b : P ∘ₗ Z = Z := LinearMap.ext fun X => (sign_proj h).map_id _ (double_signs h X)
  have c : P ∘ₗ D = D := LinearMap.ext fun X => (sign_proj h).map_id _ (negative_signs h X)
  have d : P ∘ₗ T = T := LinearMap.ext fun X => (sign_proj h).map_id _ (contact_signs h X)
  have t : Z ∘ₗ P = Z := by
    apply LinearMap.ext; intro X; rw [LinearMap.comp_apply,double_factor h]
  have s : D ∘ₗ P = D := by
    apply LinearMap.ext; intro X; rw [LinearMap.comp_apply,negative_factor h]
  have r : T ∘ₗ P = T := by
    apply LinearMap.ext; intro X; rw [LinearMap.comp_apply,contact_factor h]
  have u : tr (Z ∘ₗ D) = tr (D ∘ₗ Z) := LinearMap.trace_comp_comm' _ _
  have v : tr (T ∘ₗ Z) = tr (Z ∘ₗ T) := LinearMap.trace_comp_comm' _ _
  have w : tr (D ∘ₗ T) = 396 := by
    rw [LinearMap.trace_comp_comm',contact_negative h,map_smul,negative_trace h,smul_eq_mul]
    norm_num
  simp only [jointMove,LinearMap.add_comp,LinearMap.comp_add,LinearMap.smul_comp,
    LinearMap.comp_smul,a,b,c,d,t,s,r,negative_id h,map_add,map_smul,smul_eq_mul,
    double_trace h,negative_trace h,sign_trace h,contact_first h,contact_negative h,u,v,w]
  ring

theorem joint_rank_test (h : G.IsSRGWith 99 14 1 2) {f g l : ℚ}
    (p : 0 ≤ g) (q : g ≤ f) (z : ℚ) :
    2 * z * (20790*f + 2079*g + 44*l) -
      ((tr (Z ∘ₗ Z)+199584)*f^2 + 29106*f*g + 27027*g^2 +
        (1056+2*tr (D ∘ₗ Z))*f*l + 792*g*l + 44*l^2) ≤
      z^2 * (2079 - Module.finrank ℚ (squareSpace G)) := by
  have t := joint_rank h f g l z
  rw [joint_second h] at t
  linarith only [t,mul_le_mul_of_nonneg_left (joint_trace h)
    (mul_nonneg (p.trans q) p),mul_le_mul_of_nonneg_left (contact_trace h)
    (mul_nonneg p (sub_nonneg.mpr q))]

theorem joint_upper (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 876 := by
  have t := joint_rank_test h (f := 3) (g := 1) (l := 117)
    (by norm_num) (by norm_num) 58
  by_contra! e
  have d : (877 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  linarith only [t,d,double_moment h,double_negative_trace h]

end Conway99.Correspondence
