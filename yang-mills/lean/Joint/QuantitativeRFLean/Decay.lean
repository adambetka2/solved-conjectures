import Local

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Filter Topology Finset
namespace QRF.Decay
open QRF.Path
variable {I C H : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def unitCost (a : Bool) : ℝ := if a then 1 else 3/32
def sideCost (a : Bool) (k b : ℝ) := if a then 19*b/16 else 57*(k*b)/32

theorem endCost {t : ℝ} (ht : t ≤ 1/16) :
    2*t+3/32+6/32 ≤ 13/32 := by linarith

theorem segment_mass {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : x ≤ 2*y) (hv : y ≤ 2*x) :
    2*x/(3*min x y)+2*y/(3*min x y) ≤ 2 := by
  rcases le_total x y with h|h
  · rw [min_eq_left h]; field_simp; linarith
  · rw [min_eq_right h]; field_simp; linarith

theorem segment_cost {r : ℝ} (hr : 0 < r) (x k b : ℝ) :
    r*(2*x/(3*r))*sideCost false k b = (19*x/16)*(k*b) := by
  norm_num [sideCost]
  field_simp
  ring

theorem account {k b : ℝ} (hk : 1 ≤ k) (hb : 0 ≤ b) (hs : k*b ≤ 1/256)
    (a : Bool) (m : ℝ) :
    (m-hits a)*unitCost a + ends a*(13/32) + neighbors a*sideCost a k b ≤
        (m-1/8)*unitCost a := by
  cases a <;> norm_num [unitCost,hits,ends,neighbors,sideCost] <;> nlinarith

def debit (L : Layout I C) (k b : ℝ) (j : C) (i : I) :=
  unitCost (L.anchor j) - L.erase j i*unitCost (L.anchor j) +
    L.endpoint j i*(13/32) + L.side j i*sideCost (L.anchor j) k b

theorem row (L : Layout I C) {k b : ℝ}
    (hk : 1 ≤ k) (hb : 0 ≤ b) (hs : k*b ≤ 1/256) (j : C) :
    ∑ i, debit L k b j i ≤ ((Fintype.card I : ℝ)-1/8)*unitCost (L.anchor j) := by
  simp_rw [debit,sum_add_distrib,sum_sub_distrib,← sum_mul,sum_const,
    card_univ,nsmul_eq_mul,L.erase_count]
  have hr : 0 ≤ sideCost (L.anchor j) k b := by unfold sideCost; split <;> positivity
  linarith only [account hk hb hs (L.anchor j) (Fintype.card I),
    L.end_count j,mul_le_mul_of_nonneg_right (L.side_count j) hr]

theorem dual (A : Baths I H) (D : Set H) (x y : H) (hx : x ∈ D)
    (finite : BddAbove ((fun z => ⟪z,y⟫) '' D))
    {m γ B : ℝ} (hm : m = (Fintype.card I : ℝ)) (hg : 0 < γ) (pos : γ < m)
    (stable : ∀ z ∈ D, (m-γ)⁻¹ • A.total z ∈ D)
    (charge : ∀ z ∈ D, ∑ i, ⟪A.Q i z,y⟫ ≤ B) :
    γ*⟪x,y⟫ ≤ B := by
  let W := (fun z => ⟪z,y⟫) '' D
  have hp := sub_pos.mpr pos
  have step (z : H) (hz : z ∈ D) : m*⟪z,y⟫ ≤ (m-γ)*sSup W+B := by
    have hu : ⟪(m-γ)⁻¹ • A.total z,y⟫ ≤ sSup W :=
      le_csSup finite (Set.mem_image_of_mem _ (stable z hz))
    rw [real_inner_smul_left,inv_mul_le_iff₀ hp] at hu
    rw [Baths.total,sum_inner] at hu
    simp_rw [Baths.P,inner_sub_left,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← hm] at hu
    linarith only [hu,charge z hz]
  have hm' := hg.trans pos
  have hu : sSup W ≤ ((m-γ)*sSup W+B)/m := by
    refine csSup_le ⟨_,Set.mem_image_of_mem _ hx⟩ ?_
    rintro _ ⟨z,hz,rfl⟩
    rw [le_div_iff₀ hm',mul_comm]
    exact step z hz
  rw [le_div_iff₀ hm'] at hu
  have ht : ⟪x,y⟫ ≤ sSup W := le_csSup finite (Set.mem_image_of_mem _ hx)
  linarith only [hu,mul_le_mul_of_nonneg_left ht hg.le]

structure Window (n : ℕ) (k b K : ℝ) where
  sites : Type
  [links : Fintype sites]
  space : Type
  [group : NormedAddCommGroup space]
  [hilbert : InnerProductSpace ℝ space]
  A : Baths sites space
  coord : Type
  layout : Layout sites coord
  x : space
  y : space
  D : Set space
  osc : coord → space → ℝ
  start : x ∈ D
  finite : BddAbove ((fun z => ⟪z,y⟫) '' D)
  size : 1 ≤ (Fintype.card sites : ℝ)
  envelope : coord → ℝ
  nonneg : ∀ j, 0 ≤ envelope j
  localEstimate : ∀ z ∈ D, ∀ j i, osc j (A.P i z) ≤ envelope j*debit layout k b j i
  combine : ∀ z ∈ D, ∀ s : ℝ, 0 < s →
    (∀ j, ∑ i, osc j (A.P i z) ≤ s*(envelope j*unitCost (layout.anchor j))) →
    s⁻¹ • A.total z ∈ D
  left : sites → coord
  mid : sites → coord
  right : sites → coord
  spanBound : ∀ z ∈ D, ∀ i, ‖A.Q i z‖ ≤
    osc (left i) z + osc (mid i) z + osc (right i) z
  caps : ∀ z ∈ D, ∀ i, osc (left i) z ≤ 3*envelope (left i)/32 ∧
    osc (mid i) z ≤ envelope (mid i) ∧ osc (right i) z ≤ 3*envelope (right i)/32
  near : ∀ i, envelope (left i) ≤ envelope (mid i) ∧
    envelope (right i) ≤ envelope (mid i)
  dist : sites → ℕ
  weight : ∀ i, envelope (mid i) = (1/2:ℝ)^(dist i)
  active : sites → ℝ
  nonnegCost : ∀ i, 0 ≤ active i
  budget : ∑ i, active i ≤ K
  detector : ∀ i, A.Q i y = 0 ∨ (dist i = n ∧ 19/16*‖y‖ ≤ active i)

attribute [instance] Window.links Window.group Window.hilbert

variable {n : ℕ} {k b K : ℝ}

def Window.cov (W : Window n k b K) := ⟪W.x,W.y⟫

theorem support (W : Window n k b K) (z : W.space) (hz : z ∈ W.D) (i : W.sites) :
    ⟪W.A.Q i z,W.y⟫ ≤ W.active i*(1/2:ℝ)^n := by
  rcases W.detector i with h|⟨hd,hc⟩
  · rw [W.A.adj,h,inner_zero_right]
    exact mul_nonneg (W.nonnegCost i) (by positivity)
  have he : ‖W.A.Q i z‖ ≤ 19/16*(1/2:ℝ)^n := by
    obtain ⟨hl,hm,hr⟩ := W.caps z hz i
    obtain ⟨h1,h2⟩ := W.near i
    have hw := W.weight i
    rw [hd] at hw
    rw [← hw]
    linarith only [hl,hm,hr,h1,h2,W.spanBound z hz i]
  refine (real_inner_le_norm _ _).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg W.y),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1/2:ℝ)^n)]

theorem distant (W : Window n k b K) (hk : 1 ≤ k) (hb : 0 ≤ b) (hs : k*b ≤ 1/256) :
    W.cov ≤ 8*K*(1/2:ℝ)^n := by
  have h : 1/8*⟪W.x,W.y⟫ ≤ K*(1/2:ℝ)^n := by
    refine dual W.A W.D _ _ W.start W.finite rfl (by norm_num)
      (by linarith only [W.size]) ?_ ?_
    · intro z hz
      apply W.combine z hz _ (by linarith only [W.size])
      intro j
      refine (sum_le_sum fun i _ => W.localEstimate z hz j i).trans ?_
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (row W.layout hk hb hs j) (W.nonneg j)]
    · intro z hz
      refine (sum_le_sum fun i _ => support W z hz i).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right W.budget (by positivity)
  unfold Window.cov
  linarith only [h]

theorem root {q B : ℝ} (h : ∀ n : ℕ, q^n ≤ B*(1/2:ℝ)^n) :
    q ≤ 1/2 := by
  by_contra! hq
  have hp : 0 < q := by linarith
  have ht : Tendsto (fun n : ℕ => B*((1/2)/q)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1/2)/q by positivity) ((div_lt_one hp).mpr hq)).const_mul B
  have bad : (1:ℝ) ≤ 0 := by
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hp n),one_mul]
    exact h n
  norm_num at bad

theorem rate {q : ℝ} (W : ∀ n : ℕ, ℕ → Window n k b K)
    (h : ∀ n : ℕ, Tendsto (fun t => (W n t).cov) atTop (𝓝 (q^n)))
    (hk : 1 ≤ k) (hb : 0 ≤ b) (hs : k*b ≤ 1/256) :
    q ≤ 1/2 := by
  apply root (B:=8*K)
  intro n
  exact le_of_tendsto (h n) (Eventually.of_forall fun t => distant (W n t) hk hb hs)

end QRF.Decay

#print axioms QRF.Decay.endCost
#print axioms QRF.Decay.segment_mass
#print axioms QRF.Decay.segment_cost
#print axioms QRF.Decay.account
#print axioms QRF.Decay.row
#print axioms QRF.Decay.dual
#print axioms QRF.Decay.support
#print axioms QRF.Decay.distant
#print axioms QRF.Decay.root
#print axioms QRF.Decay.rate
