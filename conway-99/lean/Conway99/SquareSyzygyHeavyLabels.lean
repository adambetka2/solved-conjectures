module

public import Conway99.SquareSyzygyFiveLabels

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {B : _root_.SimpleGraph W} [DecidableRel B.Adj]
  {i j k x y z u v a b : W} {S T : Finset W}

local notation "N₀" => B.neighborFinset

open Diagonal Rigidity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : W → V} {f : W → W → V}

variable (r : SquareSyzygyChart B G c f)
local notation "L₀" => squareSyzygyLayer B
local notation "d₀" => squareSyzygyCountAt B
variable {d e l w m n p q j' a' u' b' v' : W} {y₀ : V}
variable (h : G.IsSRGWith 99 14 1 2)
  (p₀ : ∀ ⦃i j⦄, B.Adj i j → c i ≠ f i j)

local notation "C₀" => univ.image c
local notation "Y₀" => squareSyzygyChartLabels B f

variable (n₁ : Fintype.card W < 18)
local notation "D₀" => squareSyzygyDistant B

local notation "I₀" => squareSyzygyIncidence B

local notation "E₀" => squareSyzygyChartEnds B f
local notation "A₀" => squareSyzygyChartAround G c
local notation "U₀" => squareSyzygyChartUnused B G c f

variable (n₂ : Fintype.card W = 16)

variable {D : Finset V} {t₁ t₂ t₃ : V}

include r h p₀ n₂ in
lemma SquareSyzygyChart.sixteen_centers : (C₀).card = 16 := by
  rw [card_image_of_injective _ (r.injective h p₀ (by omega)),card_univ,n₂]

include r h p₀ n₂ in
theorem SquareSyzygyChart.three_heavy (u : D ⊆ (Y₀)) (q : D.card = 3)
    (l : ∀ t ∈ D, 4 < ((E₀) t).card) : False := by
  have n : Fintype.card W < 18 := by omega
  have d := r.external h p₀ n
  have v := squareSyzygy_sixteen_estimate h (r.sixteen_centers h p₀ n₂)
    (fun _ m => r.node_hits m) (d.mono_right u)
  have k := v.1 q
  have t := sum_le_sum (s:=D) fun t m => show 8 ≤ hit G (C₀) t by
    rw [r.around_hits h p₀ n]
    exact_mod_cast r.heavy_label h p₀ n₂ (u m) (l t m)
  rw [sum_const,nsmul_eq_mul,q] at t
  omega

include r h p₀ n₂ in
lemma SquareSyzygyChart.few_labels (v : (Y₀).card < 10) :
    ∃ t ∈ (Y₀), 8 ≤ hit G (C₀) t := by
  have n : Fintype.card W < 18 := by omega
  by_contra! p
  have q := sum_le_sum (s:=(Y₀)) fun t m => show ((E₀) t).card ≤ 4 by
    by_contra! u
    have d := r.heavy_label h p₀ n₂ m u
    have z := p t m
    rw [r.around_hits h p₀ n] at z
    omega
  rw [r.ends_total h p₀,sum_const,smul_eq_mul] at q
  omega

include r h p₀ n₂ in
theorem SquareSyzygyChart.five_large (u : D ⊆ (Y₀)) (q : D.card = 5)
    (l : ∀ t ∈ D, 6 ≤ ((A₀) t).card) : False := by
  have n : Fintype.card W < 18 := by omega
  have d := r.external h p₀ n
  have v := r.sixteen_centers h p₀ n₂
  have b (t : V) (m : t ∈ D) : 6 ≤ hit G (C₀) t := by
    rw [r.around_hits h p₀ n]
    exact_mod_cast l t m
  have j := squareSyzygy_five_labels h v (fun _ m => r.node_hits m)
    (fun _ m => r.label_hits m) d u q b
  obtain ⟨t,m,k⟩ := r.few_labels h p₀ n₂ j
  have w : 4 ≤ (D.erase t).card := by rw [card_erase_eq_ite]; split <;> omega
  obtain ⟨R,a,e⟩ := exists_subset_card_eq w
  have y : R ⊆ D := a.trans (erase_subset _ _)
  have t₀ : t ∉ R := fun p => notMem_erase _ _ (a p)
  have g : insert t R ⊆ (Y₀) := insert_subset m (y.trans u)
  have z := (squareSyzygy_sixteen_estimate h v (fun _ p => r.node_hits p)
    (d.mono_right g)).2 (by rw [card_insert_of_notMem t₀,e])
  have p := sum_le_sum (s:=R) fun _ p => b _ (y p)
  rw [sum_const,nsmul_eq_mul,e] at p
  rw [sum_insert t₀] at z
  omega

end Conway99.Correspondence
