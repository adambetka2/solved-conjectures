module

public import ControlledCurvature.Coefficient
public import ControlledCurvature.IntegerRows

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

open Finset

variable {q : ℕ} {M : Fin 2 → Fin q → ℤ}

def InPlane (M : Fin 2 → Fin q → ℤ) (u : Fin q → ℤ) : Prop :=
  ∃ x : R 2, ∀ i, frequency M x i = u i

lemma frequency_linear (M : Fin 2 → Fin q → ℤ) (s t : ℝ) (x y : R 2) (i : Fin q) :
    frequency M (s • x + t • y) i = s * frequency M x i + t * frequency M y i := by
  simp [frequency,Fin.sum_univ_two]
  ring

lemma InPlane.linear {u v : Fin q → ℤ} (hu : InPlane M u) (hv : InPlane M v) (s t : ℤ) :
    InPlane M (fun i => s*u i + t*v i) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  refine ⟨(s:ℝ) • x + (t:ℝ) • y,fun i => ?_⟩
  rw [frequency_linear,hx,hy]
  push_cast
  rfl

private lemma primitive {w : Fin q → ℤ} (hw : InPlane M w) (hne : w ≠ 0) :
    ∃ (u : Fin q → ℤ) (g : ℤ), InPlane M u ∧ univ.gcd u = 1 ∧ g ≠ 0 ∧
      ∀ i, w i = g*u i := by
  have hn : (univ : Finset (Fin q)).Nonempty := by
    by_contra ht
    exact hne (funext fun i => (ht ⟨i,mem_univ i⟩).elim)
  obtain ⟨u,he,hg⟩ := extract_gcd w hn
  let g := univ.gcd w
  have eq (i) : w i = g*u i := he i (mem_univ i)
  have hnz : g ≠ 0 := by
    intro hz
    exact hne (funext fun i => by simp [eq i,hz])
  refine ⟨u,g,?_,hg,hnz,eq⟩
  obtain ⟨x,hx⟩ := hw
  refine ⟨(g:ℝ)⁻¹ • x,fun i => ?_⟩
  have h := frequency_linear M (g:ℝ)⁻¹ 0 x x i
  simp only [zero_smul,add_zero,zero_mul,hx,eq,Int.cast_mul] at h
  exact h.trans (inv_mul_cancel_left₀ (by exact_mod_cast hnz) _)

lemma squares_pos {u : Fin q → ℤ} (hu : univ.gcd u = 1) :
    0 < ∑ i, u i ^ 2 := by
  have hne : ∃ i, u i ≠ 0 := by
    by_contra! h
    have hz : (0:ℤ) ∣ univ.gcd u := dvd_gcd fun i _ => by rw [h]
    rw [hu] at hz
    exact zero_ne_one (zero_dvd_iff.mp hz).symm
  obtain ⟨i,hi⟩ := hne
  exact sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ i,sq_pos_of_ne_zero hi⟩

theorem period_basis (hinj : Function.Injective (frequency M)) :
    ∃ (u v : Fin q → ℤ) (l : Fin q), InPlane M u ∧ InPlane M v ∧
      univ.gcd u = 1 ∧ univ.gcd v = 1 ∧ v l = 0 ∧ (∑ i, u i * v i) = 0 := by
  have hzero (a b : ℤ) (h : ∀ i, a*M 0 i + b*M 1 i = 0) : a = 0 ∧ b = 0 := by
    have hz : frequency M ![(a:ℝ),(b:ℝ)] = frequency M 0 := by
      funext i
      simpa [frequency, Fin.sum_univ_two] using
        (show (a:ℝ)*M 0 i + (b:ℝ)*M 1 i = 0 by exact_mod_cast h i)
    have h' := hinj hz
    constructor
    · simpa using congrFun h' 0
    · simpa using congrFun h' 1
  obtain ⟨l,hl⟩ : ∃ l, M 0 l ≠ 0 := by
    by_contra! h
    exact one_ne_zero (hzero 1 0 (by simp [h])).1
  have hr : InPlane M (M 0) := ⟨![1,0],by simp [frequency,Fin.sum_univ_two]⟩
  have hs : InPlane M (M 1) := ⟨![0,1],by simp [frequency,Fin.sum_univ_two]⟩
  obtain ⟨v,g,hv,hv1,hg,he⟩ := primitive (hr.linear hs (-(M 1 l)) (M 0 l)) (by
    intro h
    exact hl (hzero _ _ (fun i => congrFun h i)).2)
  have hvl : v l = 0 := (mul_eq_zero.mp (show g*v l = 0 by rw [← he]; ring)).resolve_left hg
  let B := ∑ i, v i ^ 2
  let T := ∑ i, M 0 i * v i
  have hB : 0 < B := squares_pos hv1
  obtain ⟨u,k,hu,hu1,hk,he'⟩ := primitive (hr.linear hv B (-T)) (by
    intro h
    have hz := congrFun h l
    simp [hvl,hl,hB.ne'] at hz)
  refine ⟨u,v,l,hu,hv,hu1,hv1,hvl,?_⟩
  apply mul_left_cancel₀ hk
  rw [mul_zero,mul_sum]
  calc
    _ = ∑ i, (B * (M 0 i*v i) + (-T)*(v i ^ 2)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_assoc,← he']
      ring
    _ = 0 := by rw [sum_add_distrib,← mul_sum,← mul_sum]; change B*T+(-T)*B = 0; ring

end Gromov.Controlled
end
