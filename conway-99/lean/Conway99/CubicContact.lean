module

public import Conway99.BentCorner

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

local notation "A" => keepEnd G
local notation "B" => flipEnd G
local notation "C" => crossEnd G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma trace_rotate {E : Type*} [AddCommGroup E] [Module ℚ E] [Module.Free ℚ E] [Module.Finite ℚ E]
    (M N D : Module.End ℚ E) :
    LinearMap.trace ℚ _ (M ∘ₗ N ∘ₗ D) = LinearMap.trace ℚ _ (D ∘ₗ M ∘ₗ N) := by
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']

lemma trace_expand {E : Type*} [AddCommGroup E] [Module ℚ E] [Module.Free ℚ E] [Module.Finite ℚ E]
    (M N : Module.End ℚ E) (c : ℚ) :
    LinearMap.trace ℚ _ ((M + c • N) ∘ₗ (M + c • N) ∘ₗ (M + c • N)) =
      LinearMap.trace ℚ _ (M ∘ₗ M ∘ₗ M) +
      3 * c * LinearMap.trace ℚ _ (N ∘ₗ M ∘ₗ M) +
      3 * c^2 * LinearMap.trace ℚ _ (N ∘ₗ N ∘ₗ M) +
      c^3 * LinearMap.trace ℚ _ (N ∘ₗ N ∘ₗ N) := by
  simp only [LinearMap.add_comp,LinearMap.comp_add,LinearMap.smul_comp,LinearMap.comp_smul,
    map_add,map_smul,smul_eq_mul]
  rw [trace_rotate M N M,trace_rotate M M N,trace_rotate M N N,trace_rotate N M N]
  ring

lemma unsigned_cube (h : G.IsSRGWith 99 14 1 2) :
    tr ((A + B) ∘ₗ (A + B) ∘ₗ (A + B)) ≤ 83160 := by
  have t := trace_expand A B 1
  rw [one_smul,flip_keep_keep,← trace_rotate B A B,flip_keep_flip,flip_cube] at t
  linarith [keep_cube h]

lemma single_cross (h : G.IsSRGWith 99 14 1 2) :
    16632 ≤ tr (C ∘ₗ (A + B) ∘ₗ (A + B)) := by
  have p := keep_nonneg G
  have q := flip_nonneg G
  have s := cross_nonneg h
  simp only [LinearMap.add_comp,LinearMap.comp_add,map_add]
  linarith [(s.comp (p.comp p)).trace,(s.comp (p.comp q)).trace,(s.comp (q.comp p)).trace,
    cross_flip_flip h]

def flux (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  keepEnd G + flipEnd G - crossEnd G

lemma trace_difference {E : Type*} [AddCommGroup E] [Module ℚ E] [Module.Free ℚ E]
    [Module.Finite ℚ E] (M N : Module.End ℚ E) :
    LinearMap.trace ℚ _ ((M-N) ∘ₗ (M-N) ∘ₗ (M-N)) =
      LinearMap.trace ℚ _ (M ∘ₗ M ∘ₗ M) -
      3 * LinearMap.trace ℚ _ (N ∘ₗ M ∘ₗ M) +
      3 * LinearMap.trace ℚ _ (N ∘ₗ N ∘ₗ M) -
      LinearMap.trace ℚ _ (N ∘ₗ N ∘ₗ N) := by
  have t := trace_expand M N (-1)
  rw [show (-1 : ℚ) • N = -N by module,← sub_eq_add_neg] at t
  linarith

lemma flux_cube (h : G.IsSRGWith 99 14 1 2) :
    tr (flux G ∘ₗ flux G ∘ₗ flux G) ≤ 108108 := by
  have p := cross_nonneg h
  have t : tr (C ∘ₗ C ∘ₗ (A+B)) = tr (C ∘ₗ C ∘ₗ A) + tr (C ∘ₗ C ∘ₗ B) := by
    rw [LinearMap.comp_add A B C, LinearMap.comp_add (C ∘ₗ A) (C ∘ₗ B) C,map_add]
  rw [flux, trace_difference,t]
  linarith only [unsigned_cube h,single_cross h,cross_cross_flip h,cross_cross_keep h,
    (p.comp (p.comp p)).trace]

lemma flux_eq : flux G = (4 : ℚ) • (signProjection G ∘ₗ A) := by
  rw [flux,crossEnd,sub_sub_cancel]

lemma flux_trace (h : G.IsSRGWith 99 14 1 2) : tr (flux G) = 0 := by
  rw [trace_entries]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  rw [flux_eq,LinearMap.smul_apply,LinearMap.comp_apply,Matrix.smul_apply]
  by_cases m : y ∈ across G x
  · obtain ⟨u,v,q⟩ := circuit_of_across h m
    rw [sign_circuit h _ q,keep_single m m,ite_eq_right (by simp : ¬G.Adj y y),
      keep_single_off q.1,keep_single_off q.2.2.1.ne,keep_single_off q.2.2.2.2.2.ne.symm]
    simp
  rw [sign_apply,ite_eq_right m,smul_zero]

lemma flux_projected (h : G.IsSRGWith 99 14 1 2) :
    signProjection G ∘ₗ flux G = flux G := by
  have p : signProjection G ∘ₗ signProjection G = signProjection G :=
    (sign_proj h).isIdempotentElem
  rw [flux_eq,LinearMap.comp_smul,← LinearMap.comp_assoc,p]

lemma keep_edge_sum (p : Opposed G X) (m : y ∈ across G x) :
    A X x y = (X * G.adjMatrix ℚ) x y := by
  rw [keep_apply _ m,_root_.SimpleGraph.mul_adjMatrix_apply]
  refine sum_subset inter_subset_left ?_
  intro i r n
  by_cases e : x = i
  · subst i; exact p.diag _
  exact p.edge (by_contra fun t => n (mem_inter.mpr ⟨r,mem_across.mpr ⟨e,t⟩⟩))

lemma contact_move (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) :
    (4 : ℚ) • signProjection G (A X) = (2 : ℚ) • (signProjection G (shift G X) - X) := by
  ext i j
  by_cases m : j ∈ across G i
  · obtain ⟨k,l,q⟩ := circuit_of_across h m
    have d := mem_across.mpr ⟨q.2.1,q.rot.missing h⟩
    rw [Matrix.smul_apply,Matrix.smul_apply,Matrix.sub_apply,sign_circuit h _ q,sign_circuit h _ q,
      keep_edge_sum p m,keep_edge_sum p (Diagonal.reverse m),keep_edge_sum p d,
      keep_edge_sum p (Diagonal.reverse d), (shift_symm (G := G) p.symm).apply i j,
      (shift_symm (G := G) p.symm).apply k l, shift_apply,Matrix.add_apply,Matrix.add_apply,
      Matrix.add_apply,Matrix.add_apply,symm_adj p.symm,symm_adj p.symm,p.square q,
      smul_eq_mul,smul_eq_mul]
    ring
  have d : X i j = 0 := by
    rw [← (sign_proj h).map_id X p,sign_apply,ite_eq_right m]
  rw [Matrix.smul_apply,Matrix.smul_apply,Matrix.sub_apply,sign_apply,sign_apply,ite_eq_right m,
    ite_eq_right m,d,sub_zero,smul_zero,smul_zero]

lemma flux_contact (h : G.IsSRGWith 99 14 1 2) :
    flux G ∘ₗ signProjection G = (2 : ℚ) • (contact G - signProjection G) := by
  apply LinearMap.ext
  intro X
  rw [flux_eq,LinearMap.comp_apply, LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,contact_apply]
  exact contact_move h ((sign_proj h).map_mem X)
lemma sign_trace (h : G.IsSRGWith 99 14 1 2) : tr (signProjection G) = 2079 := by
  rw [(sign_proj h).trace,signs_dimension h]
  norm_num

lemma contact_first (h : G.IsSRGWith 99 14 1 2) : tr (contact G) = 2079 := by
  have t := congrArg (LinearMap.trace ℚ _) (flux_contact h)
  rw [LinearMap.trace_comp_comm', flux_projected h,flux_trace h,map_smul,map_sub,
    sign_trace h,smul_eq_mul] at t
  linarith

lemma trace_compressed {E : Type*} [AddCommGroup E] [Module ℚ E] [Module.Free ℚ E]
    [Module.Finite ℚ E] (F P : Module.End ℚ E) (t : P ∘ₗ F = F) :
    LinearMap.trace ℚ _ ((F ∘ₗ P) ∘ₗ (F ∘ₗ P) ∘ₗ (F ∘ₗ P)) =
      LinearMap.trace ℚ _ (F ∘ₗ F ∘ₗ F) := by
  change LinearMap.trace ℚ _ ((F ∘ₗ (P ∘ₗ F) ∘ₗ (P ∘ₗ F)) ∘ₗ P) = _
  rw [t,LinearMap.trace_comp_comm' P]
  change LinearMap.trace ℚ _ ((P ∘ₗ F) ∘ₗ F ∘ₗ F) = _
  rw [t]

theorem contact_cube (h : G.IsSRGWith 99 14 1 2) :
    tr (contact G ∘ₗ contact G ∘ₗ contact G) ≤ 3 * tr (contact G ∘ₗ contact G) + 18711/2 := by
  have a := (trace_compressed _ _ (flux_projected h)).trans_le (flux_cube h)
  rw [flux_contact h] at a
  simp only [LinearMap.smul_comp,LinearMap.comp_smul,map_smul,smul_eq_mul] at a
  let P := signProjection G
  let T := contact G
  have s : P ∘ₗ P = P := (sign_proj h).isIdempotentElem
  have q : P ∘ₗ T = T := by
    change (P ∘ₗ P) ∘ₗ shift G ∘ₗ P = _
    rw [s]
    rfl
  have t := trace_difference T P
  rw [← LinearMap.comp_assoc T T P,q,q,
    s,s,show tr T = 2079 from contact_first h,show tr P = 2079 from sign_trace h] at t
  unfold T P at t
  rw [t] at a
  linarith only [a]

end Conway99.Correspondence
