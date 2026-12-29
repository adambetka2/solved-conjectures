module

public import Gromov.EqualMetrics.PairedShapes

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

variable {F G : Surface n}

def plus (F G : Surface n) (x a u : R n) : ℝ := shape F x u a - shape G x u a

def minus (F G : Surface n) (x a u : R n) : ℝ := shape F x u a + shape G x u a

lemma Pair.mixed (p : Pair F G) (x a b u v : R n) :
    plus F G x a u * minus F G x b v + minus F G x a u * plus F G x b v =
    plus F G x a v * minus F G x b u + minus F G x a v * plus F G x b u := by
  unfold plus minus
  linear_combination 2 * p.gauss x u v a b

lemma three_rows {V : Type} (P Q : V → V → ℝ)
    (h : ∀ a b u v, P a u * Q b v + Q a u * P b v = P a v * Q b u + Q a v * P b u)
    {a b c u v w : V} (ha : P a u = 1) (ha' : P a v = 0) (ha'' : P a w = 0)
    (hb : P b u = 0) (hb' : P b v = 1) (hb'' : P b w = 0) (hc : Q c w = 1) : False := by
  have h₁ := h a b u w
  have h₂ := h a b v w
  have h₃ := h a b u v
  have h₄ := h a c u w
  have h₅ := h b c v w
  simp only [ha,ha',ha'',hb,hb',hb'',hc,mul_zero,zero_mul,zero_add,add_zero,one_mul,mul_one] at h₁ h₂ h₃ h₄ h₅
  rw [← h₂,zero_mul] at h₄
  rw [h₁,zero_mul] at h₅
  apply one_ne_zero (α := ℝ)
  linear_combination (h₄ + h₅ - P c w * h₃) / 2

def blend (A B : Surface n) (z : R n) (i : Fin n) :=
  if i.val < 2 then A z i.castSucc else B z i.castSucc

lemma blend_diff {A B : Surface n} (ha : Differentiable ℝ A) (hb : Differentiable ℝ B) :
    Differentiable ℝ (blend A B) := by
  apply differentiable_pi.mpr
  intro i
  unfold blend
  split_ifs
  · exact differentiable_pi.mp ha _
  · exact differentiable_pi.mp hb _

lemma coord_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → R q} (hf : Differentiable ℝ f) (x u : E) (i : Fin q) :
    fderiv ℝ (fun y => f y i) x u = fderiv ℝ f x u i := by
  have he := fderiv_pi (φ := fun i y => f y i) (differentiableAt_pi.mp (hf x))
  exact congrFun (congrArg (fun L : E →L[ℝ] R q => L u) he.symm) i

lemma blend_deriv {A B : Surface n} (ha : Differentiable ℝ A) (hb : Differentiable ℝ B)
    (x u : R n) (i : Fin n) :
    fderiv ℝ (blend A B) x u i =
      if i.val < 2 then fderiv ℝ A x u i.castSucc else fderiv ℝ B x u i.castSucc := by
  rw [← coord_deriv (blend_diff ha hb)]
  unfold blend
  split_ifs
  · exact coord_deriv ha x u _
  · exact coord_deriv hb x u _

lemma Pair.singular (p : Pair F G) (hn : 3 ≤ n) {A B : Surface n}
    (ha : Differentiable ℝ A) (hb : Differentiable ℝ B) (x : R n)
    (hp : ∀ i, ∃ a, ∀ u, fderiv ℝ A x u i = plus F G x a u)
    (hm : ∀ i, ∃ a, ∀ u, fderiv ℝ B x u i = minus F G x a u) :
    ¬ Function.Injective (fderiv ℝ (blend A B) x) := by
  intro hj
  have hs := LinearMap.surjective_of_injective (f := (fderiv ℝ (blend A B) x).toLinearMap) hj
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  obtain ⟨u,hu⟩ := hs (basisVector i)
  obtain ⟨v,hv⟩ := hs (basisVector j)
  obtain ⟨w,hw⟩ := hs (basisVector k)
  obtain ⟨a,ea⟩ := hp i.castSucc
  obtain ⟨b,eb⟩ := hp j.castSucc
  obtain ⟨c,ec⟩ := hm k.castSucc
  have read (z : R n) (l : Fin n) (hz : fderiv ℝ (blend A B) x z = basisVector l) :
      plus F G x a z = basisVector l i ∧ plus F G x b z = basisVector l j ∧
        minus F G x c z = basisVector l k := by
    rw [← hz,blend_deriv ha hb,blend_deriv ha hb,blend_deriv ha hb,← ea,← eb,← ec]
    exact ⟨rfl,rfl,rfl⟩
  have hu' := read u i hu
  have hv' := read v j hv
  have hw' := read w k hw
  have hij : i ≠ j := by simp [i,j]
  have hik : i ≠ k := by simp [i,k]
  have hjk : j ≠ k := by simp [j,k]
  simp only [basisVector,Pi.single_apply,ite_true,ite_false,hij,hik,hjk,
    Ne.symm hij,Ne.symm hik,Ne.symm hjk] at hu' hv' hw'
  exact three_rows _ _ (p.mixed x) hu'.1 hv'.1 hw'.1 hu'.2.1 hv'.2.1 hw'.2.1 hw'.2.2

end Gromov.EqualMetrics.Normal
end
