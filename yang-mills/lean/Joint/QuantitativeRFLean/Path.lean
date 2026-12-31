import Oscillation
import Bridge
import Clock

noncomputable section
set_option autoImplicit false
open Finset Filter
namespace QRF.Path
open Baths Bridge

def cost (anchor : Bool) : ℝ := if anchor then 1 else 1/8
def hits (anchor : Bool) : ℝ := if anchor then 1 else 2
def ends (anchor : Bool) : ℝ := if anchor then 2 else 0
def neighbors (anchor : Bool) : ℝ := if anchor then 12 else 24
def resample (anchor : Bool) (k b : ℝ) :=
  if anchor then 5*b/4 else 5*(k*b)/4

theorem endpoint {j s : ℝ} (hj : j ≤ 1/64) (hs : s ≤ 11/1000) :
    2*(j+s)+1/4 ≤ 5/16 := by linarith

theorem free_bridge {x y z : ℝ} (hx : |x-1| ≤ 1/200)
    (hy : |y-1| ≤ 1/200) (hz : |z-1| ≤ 1/200) :
    |x*y/z-1| ≤ 22/1000 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  obtain ⟨hm,hv⟩ := abs_le.mp hy
  obtain ⟨hn,hw⟩ := abs_le.mp hz
  have hp : 0 < z := by linarith
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hp,sub_le_iff_le_add,div_le_iff₀ hp]
  constructor
  · nlinarith
  · nlinarith

theorem account {k b : ℝ} (hk : 1 ≤ k) (hb : 0 ≤ b) (hs : k*b ≤ 1/256)
    (a : Bool) (m : ℝ) :
    (m-hits a)*cost a + ends a*(5/16) + neighbors a*resample a k b ≤
        (m-1/4)*cost a := by
  cases a <;> norm_num [cost,hits,ends,neighbors,resample] <;> nlinarith

variable {I C H : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Layout (I C : Type) [Fintype I] where
  anchor : C → Bool
  erase : C → I → ℝ
  endpoint : C → I → ℝ
  side : C → I → ℝ
  erase_count : ∀ j, ∑ i, erase j i = hits (anchor j)
  end_count : ∀ j, ∑ i, endpoint j i ≤ ends (anchor j)
  side_count : ∀ j, ∑ i, side j i ≤ neighbors (anchor j)

def Layout.debit (L : Layout I C) (k b : ℝ) (j : C) (i : I) :=
  cost (L.anchor j) - L.erase j i * cost (L.anchor j) +
    L.endpoint j i*(5/16) + L.side j i*resample (L.anchor j) k b

theorem row (L : Layout I C) {k b : ℝ}
    (hk : 1 ≤ k) (hb : 0 ≤ b) (hs : k*b ≤ 1/256) (j : C) :
    ∑ i, L.debit k b j i ≤ ((Fintype.card I : ℝ)-1/4)*cost (L.anchor j) := by
  simp_rw [Layout.debit,sum_add_distrib,sum_sub_distrib,← sum_mul,sum_const,
    card_univ,nsmul_eq_mul,L.erase_count]
  have hr : 0 ≤ resample (L.anchor j) k b := by unfold resample; split <;> positivity
  linarith only [account hk hb hs (L.anchor j) (Fintype.card I),
    L.end_count j,mul_le_mul_of_nonneg_right (L.side_count j) hr]

structure Tests (A : Baths I H) (k b : ℝ) where
  coord : Type
  layout : Layout I coord
  D : Set H
  dense : Dense D
  osc : coord → H → ℝ
  K : ℝ
  nonempty : 1 ≤ (Fintype.card I : ℝ)
  finite : ∀ x ∈ D, ∃ r : ℝ, 0 ≤ r ∧ ∀ j, osc j x ≤ r*cost (layout.anchor j)
  control : ∀ x ∈ D, ∀ r : ℝ, 0 ≤ r →
    (∀ j, osc j x ≤ r*cost (layout.anchor j)) → ‖x‖ ≤ K*r
  stable : ∀ x ∈ D, A.total x ∈ D
  subadd : ∀ x ∈ D, ∀ j, osc j (A.total x) ≤ ∑ i, osc j (A.P i x)
  localEstimate : ∀ x ∈ D, ∀ r : ℝ, 0 ≤ r →
    (∀ j, osc j x ≤ r*cost (layout.anchor j)) →
    ∀ j i, osc j (A.P i x) ≤ r*layout.debit k b j i

theorem path_gap {A : Baths I H} {k b : ℝ} (T : Tests A k b)
    (hk : 1 ≤ k) (hb : 0 ≤ b) (hs : k*b ≤ 1/256) : A.Gap (1/4) := by
  apply A.oscillation_gap T.D T.dense T.osc (fun j => cost (T.layout.anchor j))
    (by linarith only [T.nonempty]) T.finite T.control T.stable
  intro x hx r hr h j
  refine (T.subadd x hx j).trans ((sum_le_sum
    fun i _ => T.localEstimate x hx r hr h j i).trans ?_)
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (row T.layout hk hb hs j) hr]

theorem path_rate {q b : ℝ} {k : ℕ} (T : ℕ → ℕ → Slice 38)
    (m : Moments T (q^k))
    (tests : ∀ n, ∀ᶠ t in atTop, Nonempty (Tests (T n t).bath k b))
    (hk : 1 ≤ (k:ℝ)) (hb : 0 ≤ b) (hs : (k:ℝ)*b ≤ 1/256)
    (hq : 0 ≤ q) (hu : q ≤ 1) :
    q^k ≤ 76/77 := by
  have h : Stripes.Comparison (q^k) (1/4) (38^2) := by
    refine Bridge.compare T m (by norm_num) (by norm_num) ?_
    intro n
    exact (tests n).mono fun _ ⟨z⟩ => path_gap z hk hb hs
  have hh := Stripes.rate (pow_nonneg hq k) (pow_le_one₀ hq hu) (by norm_num)
    (sq_nonneg 38) h
  have hp := pow_le_one₀ (n:=k) hq hu
  nlinarith only [hh,hp,sq_nonneg (1-q^k),show 0 ≤ q^k by positivity]

theorem time_units {a q : ℝ} {k : ℕ} (ha : 0 < a) (hq : 0 < q)
    (hk : 1 ≤ (k:ℝ)) (h : q^k ≤ 76/77) :
    1/(77*(k:ℝ)*a) ≤ -Real.log q/a := by
  have hh := Real.log_le_sub_one_of_pos (pow_pos hq k)
  rw [Real.log_pow] at hh
  rw [← div_div]
  refine div_le_div_of_nonneg_right ?_ ha.le
  rw [div_le_iff₀ (by positivity)]
  linarith only [h,hh]

end QRF.Path

#print axioms QRF.Path.endpoint
#print axioms QRF.Path.free_bridge
#print axioms QRF.Path.account
#print axioms QRF.Path.row
#print axioms QRF.Path.path_gap
#print axioms QRF.Path.path_rate
#print axioms QRF.Path.time_units
