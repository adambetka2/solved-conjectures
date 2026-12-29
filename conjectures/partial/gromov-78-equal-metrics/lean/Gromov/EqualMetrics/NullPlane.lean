module

public import Gromov.EqualMetrics.SpanRank
public import Gromov.Pencil

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Module
abbrev Twin (q : ℕ) := R q × R q
abbrev First (n q : ℕ) := R n →ₗ[ℝ] Twin q
abbrev Second (n q : ℕ) := R n →ₗ[ℝ] First n q

def splitDot (x y : Twin q) := x.1 ⬝ᵥ y.1 - x.2 ⬝ᵥ y.2

lemma split_add (x y z : Twin q) :
    splitDot (x + y) z = splitDot x z + splitDot y z := by
  simp only [splitDot,Prod.fst_add,Prod.snd_add,add_dotProduct]
  ring

lemma split_comm (x y : Twin q) : splitDot x y = splitDot y x := by
  unfold splitDot
  rw [dotProduct_comm x.1,dotProduct_comm x.2]

lemma split_smul (a : ℝ) (x y : Twin q) : splitDot (a • x) y = a * splitDot x y := by
  simp [splitDot,smul_dotProduct,mul_sub]

def nullPart (P : Submodule ℝ (Twin q)) : Submodule ℝ (Twin q) where
  carrier := {z | z ∈ P ∧ ∀ w ∈ P, splitDot z w = 0}
  add_mem' := fun {x y} hx hy => ⟨P.add_mem hx.1 hy.1,fun z hz => by
    rw [split_add,hx.2 z hz,hy.2 z hz,zero_add]⟩
  zero_mem' := ⟨P.zero_mem,fun z _ => by simp [splitDot]⟩
  smul_mem' := fun a _ hx => ⟨P.smul_mem a hx.1,fun z hz => by rw [split_smul,hx.2 z hz,mul_zero]⟩

lemma null_coordinates (P : Submodule ℝ (Twin q)) :
    ∃ U : Twin q →ₗ[ℝ] nullPart P,
      (∀ w, ∀ v : nullPart P, (U w).val.1 ⬝ᵥ v.val.1 = splitDot w v.val) ∧
      Function.Surjective U ∧ P ≤ LinearMap.ker U := by
  let S := nullPart P
  let A : S →ₗ[ℝ] Dual ℝ S :=
    { toFun := fun u =>
        { toFun := fun v => u.val.1 ⬝ᵥ v.val.1
          map_add' := by intros; simp [dotProduct_add]
          map_smul' := by intros; simp [dotProduct_smul] }
      map_add' := by intros; ext; simp [add_dotProduct]
      map_smul' := by intros; ext; simp [smul_dotProduct] }
  have eq (z : S) : z.val.1 ⬝ᵥ z.val.1 = z.val.2 ⬝ᵥ z.val.2 :=
    sub_eq_zero.mp (z.property.2 z.val z.property.1)
  have hi : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hh : z.val.1 ⬝ᵥ z.val.1 = 0 := congrArg (fun L : Dual ℝ S => L z) hz
    exact Subtype.ext (Prod.ext (dotProduct_self_eq_zero.mp hh)
      (dotProduct_self_eq_zero.mp ((eq z).symm.trans hh)))
  let e := LinearEquiv.ofBijective A ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi⟩
  let L : Twin q →ₗ[ℝ] Dual ℝ S :=
    { toFun := fun w =>
        { toFun := fun v => splitDot w v.val
          map_add' := by
            intro a b
            change splitDot w (a.val + b.val) = _
            rw [split_comm,split_add,split_comm _ w,split_comm b.val]
          map_smul' := by
            intro c a
            change splitDot w (c • a.val) = c * splitDot w a.val
            rw [split_comm,split_smul,split_comm] }
      map_add' := by intro a b; ext v; exact split_add _ _ _
      map_smul' := by intro a b; ext v; exact split_smul _ _ _ }
  let U := e.symm.toLinearMap.comp L
  refine ⟨U,fun w v => congrArg (fun M : Dual ℝ S => M v) (e.apply_symm_apply (L w)),?_,?_⟩
  · intro v
    refine ⟨(v.val.1,0),?_⟩
    change e.symm (L (v.val.1,0)) = v
    apply e.symm_apply_eq.mpr
    ext z
    change splitDot (v.val.1,0) z.val = v.val.1 ⬝ᵥ z.val.1
    simp [splitDot]
  · intro w hw
    have hh : L w = 0 := by
      ext z
      change splitDot w z.val = 0
      rw [split_comm]
      exact z.property.2 w hw
    change e.symm (L w) = 0
    rw [hh,map_zero]

lemma transport (P : Submodule ℝ (Twin q)) (b : R q) :
    ∃ t : R q, t ⬝ᵥ t ≤ b ⬝ᵥ b ∧ ∀ z ∈ nullPart P, splitDot (t,b) z = 0 := by
  obtain ⟨U,hU,_,_⟩ := null_coordinates P
  let u := U (0,-b)
  have he (v : nullPart P) : u.val.1 ⬝ᵥ v.val.1 = b ⬝ᵥ v.val.2 := by
    simpa [splitDot,neg_dotProduct] using hU (0,-b) v
  have eq (z : nullPart P) : z.val.1 ⬝ᵥ z.val.1 = z.val.2 ⬝ᵥ z.val.2 :=
    sub_eq_zero.mp (z.property.2 z.val z.property.1)
  refine ⟨u.val.1,?_,fun z hz => sub_eq_zero.mpr (he ⟨z,hz⟩)⟩
  have hn : 0 ≤ (b - u.val.2) ⬝ᵥ (b - u.val.2) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm u.val.2 b] at hn
  linarith [eq u,he u]

def pull (J : First n q) : Twin q →ₗ[ℝ] R n where
  toFun z i := splitDot z (J (basisVector i))
  map_add' := by intros; funext; exact split_add _ _ _
  map_smul' := by intros; funext; exact split_smul _ _ _

def difference (B : Second n q) : Twin q →ₗ[ℝ] (R n →ₗ[ℝ] R n) where
  toFun z :=
    { toFun := fun u => pull (B u) z
      map_add' := by
        intro a b
        funext i
        rw [map_add]
        change splitDot z (B a (basisVector i) + B b (basisVector i)) = _ + _
        rw [split_comm,split_add,split_comm _ z,split_comm (B b _)]
        rfl
      map_smul' := by
        intro a b
        funext i
        rw [map_smul]
        change splitDot z (a • B b (basisVector i)) = a * _
        rw [split_comm,split_smul,split_comm]
        rfl }
  map_add' := by intro a b; ext u i; exact split_add _ _ _
  map_smul' := by intro a b; ext u i; exact split_smul _ _ _

def leftPull (J : First n q) := (pull J).comp (LinearMap.inl ℝ (R q) (R q))

lemma left_surj (J : First n q) (hi : Function.Injective (fun u => (J u).1)) :
    Function.Surjective (leftPull J) := by
  let X := (LinearMap.fst ℝ (R q) (R q)).comp J
  have hX : Function.Injective X := hi
  have h : Function.Injective ((leftPull J).comp X) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have he (i : Fin n) : X v ⬝ᵥ X (basisVector i) = 0 := by
      have hh : splitDot (X v,0) (J (basisVector i)) = 0 := congrFun hv i
      simpa [splitDot,X] using hh
    have hz : X v ⬝ᵥ X v = 0 := by
      nth_rw 2 [← basis_sum v]
      simp only [map_sum,map_smul,dotProduct_sum,dotProduct_smul,he,smul_zero,Finset.sum_const_zero]
    exact hX ((dotProduct_self_eq_zero.mp hz).trans (map_zero X).symm)
  intro w
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective h w
  exact ⟨X u,hu⟩

end Gromov.EqualMetrics.Normal
end
