module

public import WeakMitter.Phase
public import WeakMitter.Generation

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


structure Dilation (S : Model n m) (s : Block n) where
  e : S.algebra
  lower : S.algebra
  radial : e.val = mulOp (quad s) (quad_smooth s)
  triple : IsSl2Triple ⁅S.generator, e⁆ e lower
  order : S.degree lower ≤ 2
  leading : S.sym 2 lower = -kinetic s

namespace Model

variable (S : Model n m) {s : Block n} {e : S.algebra}

theorem order_dilation (he : e.val = mulOp (quad s) (quad_smooth s)) :
    S.degree ⁅S.generator, e⁆ ≤ 1 ∧ S.sym 1 ⁅S.generator, e⁆ = dot s := by
  have he0 := (S.degree_mul he).le
  refine ⟨S.degree_bracket S.degree_generator he0, ?_⟩
  have h := S.sym_bracket S.degree_generator he0 (by decide)
  rw [S.sym_generator, S.sym_mul he] at h
  exact h.trans (poisson_dilation s)

theorem has_dilation (hS : S.finite) (hs : s.Nonempty) (hq : S.Contains (quad s)) :
    Nonempty (Dilation S s) := by
  obtain ⟨_, hm⟩ := hq
  let e : S.algebra := ⟨_, hm⟩
  have he : e.val = mulOp (quad s) (quad_smooth s) := rfl
  have he' : e ≠ 0 := by
    intro hz
    exact mulOp_ne_zero (quad_ne s hs) (he.symm.trans (congrArg Subtype.val hz))
  let H := ⁅S.generator, e⁆
  have hh : ⁅H, e⁆ = (2 : ℝ) • e := by
    apply Subtype.ext
    change ⁅⁅S.L, e.val⁆, e.val⁆ = (2 : ℝ) • e.val
    rw [he, double_bracket, ← mulOp_smul]
    congr 1
    exact quad_pair s
  obtain ⟨hH, hH'⟩ := S.order_dilation he
  let y := (1 / 2 : ℝ) • ⁅H, S.generator⁆
  have hey : ⁅e, y⁆ = H := by
    have heH : ⁅e, H⁆ = -((2 : ℝ) • e) := by rw [← hh, lie_skew]
    have heL : ⁅e, S.generator⁆ = -H := by unfold H; rw [lie_skew]
    unfold y
    rw [lie_smul, leibniz_lie, heH, heL, neg_lie, smul_lie, heL, lie_neg, lie_self]
    module
  have hy : S.degree y ≤ 2 :=
    (S.filtration 2).smul_mem _ (S.degree_bracket hH S.degree_generator)
  have hy' : S.sym 2 y = -kinetic s := by
    have hp : S.sym 2 ⁅H, S.generator⁆ = poisson (S.sym 1 H) (S.sym 2 S.generator) :=
      S.sym_bracket hH S.degree_generator (by decide)
    unfold y
    change S.sym 1 H = dot s at hH'
    rw [map_smul, hp, hH', S.sym_generator]
    change (1 / 2 : ℝ) • poisson (dot s) (kinetic Finset.univ) = _
    rw [poisson_total]
    module
  have hz : ⁅H, y⁆ + (2 : ℝ) • y ∈ S.filtration 1 := by
    have hp : S.sym 2 ⁅H, y⁆ = poisson (S.sym 1 H) (S.sym 2 y) :=
      S.sym_bracket hH hy (by decide)
    change S.sym 1 H = dot s at hH'
    apply S.degree_drop (d := 2)
    · exact (S.filtration 2).add_mem (S.degree_bracket hH hy) ((S.filtration 2).smul_mem _ hy)
    · rw [map_add, map_smul, hp, hy', hH', poisson_neg_right, poisson_radial]
      module
  obtain ⟨f, ht, hd⟩ := complete_triple_in he' hey hh (S.filtration 1)
    (fun z hz => S.degree_bracket hH (S.mem_filtration.mp hz)) hz
  have hd' : S.degree (y - f) ≤ 1 := hd
  refine ⟨⟨e, f, he, ht, ?_, ?_⟩⟩
  · have hm' : y - (y - f) ∈ S.filtration 2 :=
      (S.filtration 2).sub_mem hy (hd'.trans (by decide : 1 ≤ 2))
    rwa [sub_sub_cancel] at hm'
  · have hp := S.sym_zero (lt_of_le_of_lt hd' (by decide : 1 < 2))
    rw [map_sub, hy'] at hp
    exact (sub_eq_zero.mp hp).symm

end Model

namespace Dilation

variable {S : Model n m} {s : Block n} (R : Dilation S s)

abbrev H : S.algebra := ⁅S.generator, R.e⁆

theorem order_e : S.degree R.e ≤ 0 := (S.degree_mul R.radial).le

theorem sym_e : S.sym 0 R.e = potential s := S.sym_mul R.radial

theorem order_H : S.degree R.H ≤ 1 := (S.order_dilation R.radial).1

theorem sym_H : S.sym 1 R.H = dot s := (S.order_dilation R.radial).2

theorem radial_action {P : S.algebra} {g : Field n} {hg : Smooth g} (hp : P.val = mulOp g hg) :
    ⁅R.H, P⁆.val = mulOp (radialDeriv s g)
      (quad_radial s g ▸ pairing_smooth (quad_smooth s) hg) := by
  change ⁅⁅S.L, R.e.val⁆, P.val⁆ = _
  rw [R.radial, hp, double_bracket]
  congr 1
  exact quad_radial s g

theorem sym_weight {P : S.algebra} {a : ℝ} (hp : ⁅R.H, P⁆ = a • P)
    {d : ℕ} (hd : S.degree P ≤ d) :
    poisson (dot s) (S.sym d P) = a • S.sym d P := by
  have h := S.sym_bracket R.order_H hd (by omega)
  rw [show 1 + d - 1 = d by omega, R.sym_H, hp, map_smul] at h
  exact h.symm

theorem principal_equations {P : S.algebra} {a : ℝ} (hp : Highest R.H R.e a P)
    {d : ℕ} (hd : S.degree P ≤ d) (hd' : 0 < d) :
    shear s (S.sym d P) = 0 ∧
    shear s (transport s (S.sym d P)) = a • S.sym d P ∧
    S.degree ⁅⁅R.lower, P⁆, P⁆ ≤ 2 * d ∧
    S.sym (2 * d) ⁅⁅R.lower, P⁆, P⁆ = -poisson (transport s (S.sym d P)) (S.sym d P) := by
  have h := S.sym_bracket R.order_e hd (by omega)
  rw [hp.1, map_zero, R.sym_e, poisson_potential, eq_neg_iff_add_eq_zero, zero_add] at h
  refine ⟨h, ?_⟩
  have h1 : S.degree ⁅R.lower, P⁆ ≤ d + 1 := (S.degree_bracket R.order hd).trans (by omega)
  have h2 := S.sym_bracket R.order hd (by omega)
  rw [show 2 + d - 1 = d + 1 by omega, R.leading, poisson_neg, poisson_kinetic] at h2
  refine ⟨?_, (S.degree_bracket h1 hd).trans (by omega), ?_⟩
  · have he : ⁅R.e, ⁅R.lower, P⁆⁆ = a • P := by
      rw [leibniz_lie, R.triple.lie_e_f, hp.1, lie_zero, add_zero]
      exact hp.2
    have h3 := S.sym_bracket R.order_e h1 (by omega)
    rw [show 0 + (d + 1) - 1 = d by omega, R.sym_e, h2, poisson_neg_right, poisson_potential,
      neg_neg, he, map_smul] at h3
    exact h3.symm
  · have h3 := S.sym_bracket h1 hd (by omega)
    rw [show d + 1 + d - 1 = 2 * d by omega, h2, poisson_neg] at h3
    exact h3

end Dilation

end WeakMitter
