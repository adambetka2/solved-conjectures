module

public import Conway99.BentReturns
public import Conway99.CoincidencePrisms
public import Conway99.PeriodReach

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Transport CornerForms
open Diagonal (prismPairs grids uncovered)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def gridAllowance (p : ℕ) : ℕ := p + if p % 4 = 2 then 1 else 0

def prismCeiling (m : ℕ) : ℕ :=
  if m = 290 then 571
  else if m ≤ 293 then 693 + 2 * gridAllowance (m - 291)
  else if m = 716 then 451
  else if m = 715 then 819
  else min 849 (693 + 3 * gridAllowance (m - 292))

structure PrismWeights (m k P C K D F : ℚ) : Prop where
  met : 0 ≤ C
  third : C ≤ 5544 - 4 * P
  cube : 0 ≤ K
  budget : K + 2 * C + 12 * P ≤ 49896
  gap : 0 ≤ D
  fourth : 0 ≤ F
  fold : F ≤ 693000 + 56 * P + 10/3 * C
  second : 46 * 6095^2 * k ≤ 98260492176/5 + 552996/5 * (24 * P) - 431259/2 * (4 * C)
  mixed : ∀ a b y : ℚ, 0 ≤ a → 0 ≤ b → 0 ≤ y → m ≤ mixedBound a b y P C K D
  bent : ∀ b g d s : ℚ, 0 ≤ d → 0 ≤ s → 0 ≤ 4840 - 11 * b + g + 22 * d + 49/3 * s →
    46 * (4840 - 11 * b + g + 22 * d + 49/3 * s)^2 * k ≤ bentBound b g d s (24 * P) (4 * C) F

structure PrismData (m P k p g u c : ℕ) (K D F : ℚ) : Prop where
  rank : p + 298 = m + k
  grids : g ≤ p + 1
  residue : g % 4 ≠ 3 → g ≤ p
  six : 6 * g ≤ P
  balance : 3 * P ≤ 2079 + 9 * g ∧ 2079 + 9 * g ≤ 3 * P + u
  moment : 27 * P + 36 * g + u ≤ 24948
  trade : 1956 * P + 16 * u ≤ 1641420 + 396 * g
  cost : c + 24 * P ≤ 16632 + 72 * g
  flat : c ≤ 4 * u
  skew : K + 24 * P + 16 * u ≤ 66528 + (c : ℚ)
  weights : PrismWeights m k P c K D F

def PrismCompatible (m P : ℕ) : Prop :=
  ∃ k p g u c : ℕ, ∃ K D F : ℚ, PrismData m P k p g u c K D F

noncomputable def prismFourth (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  let A := (parallel G).adjMatrix ℚ
  foldTrace (flipSum G) (A * (A * (A * A)))

theorem prism_weights (h : G.IsSRGWith 99 14 1 2) :
    PrismWeights (Module.finrank ℚ (squareSpace G)) (Module.finrank ℚ (edgeKernel G))
      (prismPairs G).card (∑ w : Walk G, met w) (cubeMass G) (diagonalGap G) (prismFourth G) := by
  refine ⟨sum_nonneg fun w _ => (met_range w).1,met_third h,?_,cube_budget h,
    diagonal_gap_nonneg G,?_,?_,?_,fun a b y ha hb hy => weighted_ceiling h ha hb hy,?_⟩
  · unfold cubeMass
    rw [around_walks]
    exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  · unfold prismFourth
    exact fold_nonneg (product_nonneg parallel_nonneg (product_nonneg parallel_nonneg
      (product_nonneg parallel_nonneg parallel_nonneg)))
  · have f := coincidence_fold h
    rw [bend_coincidences h,return_mass_prisms h] at f
    unfold prismFourth
    dsimp only
    linarith only [f]
  · have t := second_test h
    rwa [bend_coincidences h,return_mass_prisms h] at t
  · intro b g d s hd hs hl
    have t := weighted_bent_test h b g d s hd hs hl
    rwa [bend_coincidences h,return_mass_prisms h] at t

theorem uncovered_flats (h : G.IsSRGWith 99 14 1 2) :
    (∑ w : Walk G, flat w) = 8 * ((uncovered G).card : ℚ) := by
  have b : (∑ w : Walk G, flat w) = aroundSum G
      (fun x _ y _ => if Diagonal.directions G x y = 0 then (1 : ℚ) else 0) := by
    rw [around_walks]
    rfl
  rw [b,around_diagonal h fun x y => if Diagonal.directions G x y = 0 then (1 : ℚ) else 0]
  have u := congrArg (Int.cast : ℤ → ℚ) (Diagonal.uncovered_count h)
  unfold Diagonal.squares at u
  push_cast at u
  linarith only [u]

theorem uncovered_meetings (h : G.IsSRGWith 99 14 1 2) :
    (∑ w : Walk G, met w) ≤ 4 * ((uncovered G).card : ℚ) ∧
    cubeMass G + 24 * ((prismPairs G).card : ℚ) + 16 * ((uncovered G).card : ℚ) ≤
      66528 + ∑ w : Walk G, met w := by
  have u := uncovered_flats h
  rw [flat_total h] at u
  refine ⟨by linarith only [u,met_flat h],?_⟩
  have n : 0 ≤ ∑ w : Walk G, met w * (1 - flat w) := by
    refine sum_nonneg fun w _ => mul_nonneg (met_range w).1 ?_
    unfold flat
    split <;> norm_num
  unfold cubeMass
  linarith only [n,u,cubes_capped h,(skew_total h).2,(capped_total h).1]

theorem prism_data (h : G.IsSRGWith 99 14 1 2) :
    ∃ c : ℕ, (c : ℚ) = (∑ w : Walk G, met w) ∧
      PrismData (Module.finrank ℚ (squareSpace G)) (prismPairs G).card
      (Module.finrank ℚ (edgeKernel G)) (Module.finrank ℚ (periodSpace G))
      (grids G).card (uncovered G).card c (cubeMass G) (diagonalGap G) (prismFourth G) := by
  classical
  let c := #{w : Walk G | w.meets}
  have e : (c : ℚ) = ∑ w : Walk G, met w := by simp only [met,sum_boole,c]
  refine ⟨c,e,period_rank h,grid_period h,grid_full h,six_prisms h,Diagonal.prism_balance h,
    Diagonal.prism_grid_bound h,Cells.grid_trade h,?_,?_,?_,?_⟩
  · have t : (c : ℚ) + 24 * (prismPairs G).card ≤ 16632 + 72 * ((grids G).card : ℚ) := by
      linarith only [e,met_prisms h]
    exact_mod_cast t
  · have t := (uncovered_meetings h).1
    rw [← e] at t
    exact_mod_cast t
  · rw [e]
    exact (uncovered_meetings h).2
  · rw [e]
    exact prism_weights h

namespace PrismData

variable {m P k p g u c : ℕ} {K D F : ℚ} (t : PrismData m P k p g u c K D F)
include t

theorem upper :
    m ≤ 716 ∧ (715 ≤ m → P ≤ 819) ∧ (716 ≤ m → P ≤ 451) := by
  have n : (0 : ℚ) ≤ P := Nat.cast_nonneg _
  have w := t.weights
  refine ⟨?_,?_,?_⟩
  · have a := w.mixed (19/125) (3/100) (103/4000) (by norm_num) (by norm_num) (by norm_num)
    unfold mixedBound at a
    have r : (m : ℚ) < 717 := by linarith only [n,a,w.third,w.budget,w.gap]
    have s : m < 717 := by exact_mod_cast r
    omega
  · intro l
    have a := w.mixed (7247/50000) (1123/50000) (3249/125000)
      (by norm_num) (by norm_num) (by norm_num)
    unfold mixedBound at a
    have q : (715 : ℚ) ≤ m := by exact_mod_cast l
    have r : (P : ℚ) < 820 := by linarith only [q,a,w.third,w.budget,w.gap]
    have s : P < 820 := by exact_mod_cast r
    omega
  · intro l
    have a := w.mixed (1477/10000) (1293/50000) (12941/500000)
      (by norm_num) (by norm_num) (by norm_num)
    unfold mixedBound at a
    have q : (716 : ℚ) ≤ m := by exact_mod_cast l
    have r : (P : ℚ) < 452 := by linarith only [q,a,w.third,w.budget,w.gap]
    have s : P < 452 := by exact_mod_cast r
    omega

theorem edge :
    k ≤ 8 ∧ (8 ≤ k → 9 * P ≤ 5144 + 19 * g) ∧
    (7 ≤ k → 32 * P ≤ 22177 + 65 * g ∧ P ≤ 824) := by
  have w := t.weights
  have r : (c : ℚ) + 24 * P ≤ 16632 + 72 * (g : ℚ) := by exact_mod_cast t.cost
  have q : (0 : ℚ) ≤ g := Nat.cast_nonneg _
  refine ⟨?_,?_,?_⟩
  · have a := w.bent (-51) (-327) 35 52 (by norm_num) (by norm_num) (by norm_num)
    unfold bentBound stepBound crossBound at a
    have n : (0 : ℚ) ≤ P := Nat.cast_nonneg _
    have x : (k : ℚ) < 9 := by linarith only [a,n,w.fold,w.second,w.third,w.met]
    have y : k < 9 := by exact_mod_cast x
    omega
  · intro l
    have a := w.bent (-141) (-330) 44 101 (by norm_num) (by norm_num) (by norm_num)
    unfold bentBound stepBound crossBound at a
    have n : (8 : ℚ) ≤ k := by exact_mod_cast l
    have x : 9 * (P : ℚ) ≤ 5144 + 19 * (g : ℚ) := by linarith only [a,n,q,r,w.fold]
    exact_mod_cast x
  · intro l
    have n : (7 : ℚ) ≤ k := by exact_mod_cast l
    constructor
    · have a := w.bent (-224) (-328) 65 147 (by norm_num) (by norm_num) (by norm_num)
      unfold bentBound stepBound crossBound at a
      have x : 32 * (P : ℚ) ≤ 22177 + 65 * (g : ℚ) := by linarith only [a,n,q,r,w.fold]
      exact_mod_cast x
    · have a := w.bent (-353) (-317) 49 205 (by norm_num) (by norm_num) (by norm_num)
      unfold bentBound stepBound crossBound at a
      have x : (P : ℚ) < 825 := by linarith only [a,n,w.fold,w.third]
      have y : P < 825 := by exact_mod_cast x
      omega

end PrismData

theorem grid_allowance_iff (g p : ℕ) :
    g ≤ gridAllowance p ↔ g ≤ p + 1 ∧ (g % 4 ≠ 3 → g ≤ p) := by
  unfold gridAllowance
  split <;> omega

theorem PrismData.profile {m P k p g u c : ℕ} {K D F : ℚ} (t : PrismData m P k p g u c K D F) :
    290 ≤ m ∧ m ≤ 716 ∧ P ≤ prismCeiling m := by
  have rank := t.rank
  obtain ⟨ku,eight,seven⟩ := t.edge
  have gr := t.grids
  have re := t.residue
  obtain ⟨mu,hi,top⟩ := t.upper
  have cap := (Cells.prism_range P).mp ⟨g,u,t.balance,t.moment,t.trade⟩
  have b := t.balance.1
  refine ⟨by omega,mu,?_⟩
  unfold prismCeiling
  split
  · omega
  split
  · unfold gridAllowance
    split <;> omega
  split
  · omega
  split
  · omega
  refine le_min cap ?_
  by_cases s : k ≤ 6
  · have l : g ≤ gridAllowance (m - 292) := (grid_allowance_iff _ _).mpr (by omega)
    omega
  have a := (seven (by omega)).1
  unfold gridAllowance
  split <;> omega

theorem prism_edge (h : G.IsSRGWith 99 14 1 2) :
    (8 ≤ Module.finrank ℚ (edgeKernel G) → 9 * (prismPairs G).card ≤ 5144 + 19 * (grids G).card) ∧
    (7 ≤ Module.finrank ℚ (edgeKernel G) →
      32 * (prismPairs G).card ≤ 22177 + 65 * (grids G).card ∧ (prismPairs G).card ≤ 824) := by
  obtain ⟨_,_,t⟩ := prism_data h
  exact t.edge.2

theorem prism_profile (h : G.IsSRGWith 99 14 1 2) :
    290 ≤ Module.finrank ℚ (squareSpace G) ∧ Module.finrank ℚ (squareSpace G) ≤ 716 ∧
    (prismPairs G).card ≤ prismCeiling (Module.finrank ℚ (squareSpace G)) := by
  obtain ⟨_,_,t⟩ := prism_data h
  exact t.profile

theorem prism_window (h : G.IsSRGWith 99 14 1 2) (r : 838 ≤ (prismPairs G).card) :
    341 ≤ Module.finrank ℚ (squareSpace G) ∧ Module.finrank ℚ (squareSpace G) ≤ 714 ∧
      Module.finrank ℚ (edgeKernel G) ≤ 6 := by
  obtain ⟨_,_,t⟩ := prism_data h
  have e := t.edge.2.2
  have k : Module.finrank ℚ (edgeKernel G) ≤ 6 := by omega
  have b := t.balance.1
  have a := t.rank
  have g := t.grids
  have s := t.residue
  have w := t.upper.2.1
  exact ⟨by omega,by omega,k⟩

theorem heavy_prisms (h : G.IsSRGWith 99 14 1 2) (r : 825 ≤ (prismPairs G).card) :
    Module.finrank ℚ (edgeKernel G) ≤ 6 ∧ Module.finrank ℚ (squareSpace G) ≤ 714 ∧
      (prismPairs G).card ≤ 693 + 3 * gridAllowance (Module.finrank ℚ (squareSpace G) - 292) := by
  obtain ⟨_,_,t⟩ := prism_data h
  have e := t.edge.2.2
  have k : Module.finrank ℚ (edgeKernel G) ≤ 6 := by omega
  have a := t.rank
  have b := t.balance.1
  have g := t.grids
  have s := t.residue
  have w := t.upper.2.1
  have l : (grids G).card ≤ gridAllowance (Module.finrank ℚ (squareSpace G) - 292) :=
    (grid_allowance_iff _ _).mpr (by omega)
  exact ⟨k,by omega,by omega⟩

end Conway99.Correspondence
