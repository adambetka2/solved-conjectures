import Path

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Filter Topology
namespace QRF.Hamiltonian
open Bridge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem transverse (v x y : H) :
    ∃ a b : ℝ, 0 < a^2+b^2 ∧ ⟪v,a • x + b • y⟫ = 0 := by
  by_cases h : ⟪v,x⟫ = 0
  · exact ⟨1,0,by norm_num,by simp [h]⟩
  refine ⟨⟪v,y⟫,-⟪v,x⟫,?_,?_⟩
  · linarith only [sq_nonneg ⟪v,y⟫, sq_pos_of_ne_zero h]
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    ring

theorem plane {S : H →L[ℝ] H} {x y : H} {u w : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫ = 0)
    (hu : S x = u • x) (hw : S y = w • y) (hle : w ≤ u)
    (a b : ℝ) :
    ‖a • x+b • y‖^2 = a^2+b^2 ∧
    w*‖a • x+b • y‖^2 ≤ ⟪a • x+b • y,S (a • x+b • y)⟫ := by
  have hn : ‖a • x+b • y‖^2 = a^2+b^2 := by
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho,
      norm_smul,norm_smul,hx,hy,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs]
    ring
  refine ⟨hn,?_⟩
  rw [hn,map_add,map_smul,map_smul,hu,hw]
  simp only [inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    ho, show ⟪y,x⟫ = 0 by rw [real_inner_comm,ho], real_inner_self_eq_norm_sq,hx,hy]
  linarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg a)]

theorem two_modes {S T : H →L[ℝ] H} {x y : H} {u w r : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫ = 0)
    (hu : S x = u • x) (hw : S y = w • y) (hle : w ≤ u)
    (v : H) (upper : ∀ z, ⟪v,z⟫ = 0 → ⟪z,T z⟫ ≤ r*‖z‖^2) :
    w ≤ r+‖S-T‖ := by
  obtain ⟨a,b,hp,hz⟩ := transverse v x y
  let z := a • x+b • y
  obtain ⟨hn,hl⟩ := plane hx hy ho hu hw hle a b
  have hs : 0 < ‖z‖^2 := hn.symm ▸ hp
  have hh := (real_inner_le_norm z ((S-T) z)).trans
    (mul_le_mul_of_nonneg_left ((S-T).le_opNorm z) (norm_nonneg z))
  rw [show (S-T) z = S z-T z from rfl,inner_sub_right] at hh
  apply le_of_mul_le_mul_right _ hs
  change w*‖z‖^2 ≤ ⟪z,S z⟫ at hl
  linarith only [upper z hz,hh,hl]

structure Mesh (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (k : ℕ) (coupling : ℝ) where
  step : H →L[ℝ] H
  top : H
  q : ℝ
  pos : 0 ≤ q
  unit : q ≤ 1
  spectral : ∀ z, ⟪top,z⟫ = 0 → ⟪z,step z⟫ ≤ q^k*‖step‖*‖z‖^2
  family : ℕ → ℕ → Slice 38
  moments : Moments family (q^k)
  tests : ∀ n, ∀ᶠ t in atTop, Nonempty (Path.Tests (family n t).bath k
    (2*(16/3)/(k:ℝ)*coupling))

theorem price {S : H →L[ℝ] H} {x y : H} {E₀ E₁ b : ℝ}
    (hb : 0 ≤ b) (hs : b ≤ 3/8192)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫ = 0)
    (hu : S x = Real.exp (-(16/3)*E₀) • x)
    (hw : S y = Real.exp (-(16/3)*E₁) • y)
    (hle : E₀ ≤ E₁) (hn : ‖S‖ = Real.exp (-(16/3)*E₀))
    (M : ∀ n : ℕ, Mesh H (n+1) b)
    (conv : Tendsto (fun n => (M n).step) atTop (𝓝 S)) :
    3/1232 ≤ E₁-E₀ := by
  have hp (n : ℕ) : (M n).q^(n+1) ≤ 76/77 := by
    have hk : 1 ≤ ((n+1:ℕ):ℝ) := by simp
    have he : (((n+1:ℕ):ℝ)) * (2*(16/3)/((n+1:ℕ):ℝ)*b) = 2*(16/3)*b := by
      field_simp
    exact Path.path_rate (M n).family (M n).moments (M n).tests hk
      (by positivity) (by rw [he]; linarith) (M n).pos (M n).unit
  have hc : Tendsto (fun n => 76/77*‖(M n).step‖+‖S-(M n).step‖)
      atTop (𝓝 (76/77*‖S‖+‖S-S‖)) :=
    (tendsto_const_nhds.mul conv.norm).add (tendsto_const_nhds.sub conv).norm
  have h : Real.exp (-(16/3)*E₁) ≤ 76/77*‖S‖+‖S-S‖ := by
    apply ge_of_tendsto hc
    apply Eventually.of_forall
    intro n
    refine two_modes hx hy ho hu hw (Real.exp_le_exp.mpr (by linarith)) (M n).top ?_
    intro z hz
    exact ((M n).spectral z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hp n) (norm_nonneg _)) (sq_nonneg _))
  rw [sub_self,norm_zero,add_zero,hn,← div_le_iff₀ (Real.exp_pos _),← Real.exp_sub] at h
  linarith only [h,Real.add_one_le_exp (-(16/3)*E₁- -(16/3)*E₀)]

theorem state {E E₀ E₁ a : ℝ} (ha : 0 ≤ a)
    (lower : (1-a)*E₀+a*E₁ ≤ E) (h : 3/1232 ≤ E₁-E₀) :
    (3/1232)*a ≤ E-E₀ := by
  linarith only [mul_le_mul_of_nonneg_left h ha,lower]

end QRF.Hamiltonian

#print axioms QRF.Hamiltonian.transverse
#print axioms QRF.Hamiltonian.plane
#print axioms QRF.Hamiltonian.two_modes
#print axioms QRF.Hamiltonian.price
#print axioms QRF.Hamiltonian.state
