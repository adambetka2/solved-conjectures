module

public import Conway99.TernaryPlane

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

theorem size_three (h : G.IsSRGWith 99 14 1 2) (c : labels G) (i : ZMod 3) :
    3 ∣ size c.val i := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by rw [h.card]; decide : 0 < Fintype.card V)
  have p : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z →
      c.val x + c.val y + c.val z = 0 := fun _ _ _ a b d => line_sum c a b d
  obtain ⟨j,k,ij,ik,jk,_⟩ := other_colors i
  have t := second_moment p h ij ik jk
  have u := residual_difference p h i j x
  have v := residual_difference p h i k x
  obtain ⟨a,r⟩ : 3 ∣ size c.val i - size c.val j := by omega
  obtain ⟨b,s⟩ : 3 ∣ size c.val i - size c.val k := by omega
  rw [r,s,deviation_eq,show 2 * (3 * a) * (3 * b) = 18 * (a * b) by ring] at t
  omega

lemma label_norm (h : G.IsSRGWith 99 14 1 2) (c : labels G) : c.val ⬝ᵥ c.val = 0 := by
  have d (i : ZMod 3) : (size c.val i : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using size_three h c i)
  calc
    _ = ∑ i : ZMod 3, (size c.val i : ZMod 3) * (i * i) := by
      unfold size color
      push_cast
      simp only [sum_mul]
      rw [sum_comm]
      simp [dotProduct, ite_mul]
    _ = 0 := by simp [d]

theorem label_orthogonal (h : G.IsSRGWith 99 14 1 2) (c d : labels G) :
    c.val ⬝ᵥ d.val = 0 := by
  have a := label_norm h (c + d)
  change (c.val + d.val) ⬝ᵥ (c.val + d.val) = 0 at a
  rw [add_dotProduct, dotProduct_add, dotProduct_add, label_norm h c, label_norm h d,
    dotProduct_comm d.val c.val, zero_add, add_zero, ← two_mul] at a
  exact (mul_eq_zero.mp a).resolve_left (by decide)

theorem label_in_range (h : G.IsSRGWith 99 14 1 2) :
    labels G ≤ LinearMap.range (incidence G)ᵀ.mulVecLin := by
  intro c hc
  let L (i : Face G) := (LinearMap.proj i).comp (incidence G).mulVecLin
  let K : (V → ZMod 3) →ₗ[ZMod 3] ZMod 3 := {
    toFun := fun v => c ⬝ᵥ v
    map_add' := dotProduct_add _
    map_smul' := fun r v => dotProduct_smul r _ v }
  have b : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker K := by
    intro v hv
    have d : v ∈ labels G := LinearMap.mem_ker.mpr (funext fun i =>
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv i))
    exact LinearMap.mem_ker.mpr (label_orthogonal h ⟨c,hc⟩ ⟨v,d⟩)
  obtain ⟨y,e⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker b)
  refine ⟨y,funext fun j => ?_⟩
  have t := DFunLike.congr_fun e (Pi.single j 1)
  simp only [L, K, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, col_apply,
    LinearMap.coe_mk, AddHom.coe_mk, dotProduct_single_one, smul_eq_mul] at t
  simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    using t

end Conway99.Ternary
