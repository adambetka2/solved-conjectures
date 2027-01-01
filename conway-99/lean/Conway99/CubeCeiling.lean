module

public import Conway99.CubeMoment

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs grids)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "T" => contact G
local notation "Z" => doubleMove G
local notation "Θ" => thinProjection G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma tip_total_met (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (tipWalk G) ≤ 16632 + ∑ w : Walk G, met w := by
  have a := sum_le_sum (s := univ) fun w _ => tip_met h w
  have b := around_walks (G := G) fun _ _ _ _ => 1
  rw [around_count h] at b
  rw [← around_walks,sum_add_distrib,← b] at a
  exact a

lemma corner_met (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (cornerWalk G) ≤ ∑ w : Walk G, met w := by
  have a := around_right h (fun x u y v => cornerWalk G v y u x)
  have b := around_left h (fun x u y v => tipWalk G x u y v + -1 * 1)
  have c : aroundSum G (fun x u y v => cornerWalk G v y u x) ≤
      aroundSum G (fun x u y v => tipWalk G x u y v + -1 * 1) := by
    rw [a,b]
    refine sum_le_sum fun q _ => ?_
    split
    · next w => exact corner_tip h w.1 w.2.1 w.2.2
    · exact le_rfl
  have r1 := around_rot (G := G) fun x u y v => cornerWalk G x v y u
  have r2 := around_rot (G := G) fun x u y v => cornerWalk G u x v y
  have r3 := around_rot (G := G) fun x u y v => cornerWalk G y u x v
  have r4 := around_rev (G := G) (cornerWalk G)
  rw [around_add,around_scale (-1) fun _ _ _ _ => 1,around_count h] at c
  linarith only [c,r1,r2,r3,r4,tip_total_met h]

lemma moment_corner (h : G.IsSRGWith 99 14 1 2) :
    tr (Z ∘ₗ Z) ≤ 230769 + 9/2 * ((prismPairs G).card : ℚ) +
      1/16 * aroundSum G (cornerWalk G) := by
  let g (x y : V) : ℚ := (A * P (A * P (Matrix.single x y 1) * A) * A) x y
  have c : aroundSum G (fun x _ y _ => 8 * g x y) ≤ aroundSum G (fun x u y v =>
      226 * 1 + (prismWalk G x u y v + prismWalk G x v y u) + cornerWalk G x u y v +
        -1 * (cornerLoss G x y + turnedLoss G x y)) := by
    refine around_mono fun x u y v w => ?_
    have e := matched_split h w
    rw [← impulse_projection h w,Matrix.mul_smul,Matrix.smul_mul,map_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul] at e
    simp only [g]
    linarith only [e,square_blocked h w]
  have k := around_diagonal h fun x y => g x y
  have l := around_diagonal h fun x y => cornerLoss G x y + turnedLoss G x y
  have s : tr (Z ∘ₗ Z) = ∑ x, ∑ y ∈ Diagonal.across G x, g x y := double_square_trace h
  simp only [sum_add_distrib] at l
  rw [loss_swap] at l
  rw [around_scale 8 fun x _ y _ => g x y,k,around_add,around_add,around_add,around_add,
    around_scale 226 fun _ _ _ _ => 1,around_rev (prismWalk G),
    around_scale (-1) fun x _ y _ => cornerLoss G x y + turnedLoss G x y,l,around_count h,
    prism_around h,← s] at c
  linarith only [c,corner_sum h]

lemma joint_corner (h : G.IsSRGWith 99 14 1 2) :
    tr (Z ∘ₗ T) ≤ -12474 + 1/8 * aroundSum G (cornerWalk G) := by
  have a := around_diagonal h fun x y => 4 * T (Z (Matrix.single x y 1)) x y
  have b := around_mono (G := G) (F := fun x _ y _ => 4 * T (Z (Matrix.single x y 1)) x y)
    (H := fun x u y v => (-6) * 1 + 1/4 * (cornerWalk G y u x v + cornerWalk G x u y v +
      cornerWalk G v y u x + cornerWalk G u y v x)) fun x u y v w => by
        linarith only [double_contact h w]
  have r1 := around_rot (G := G) fun x u y v => cornerWalk G x v y u
  have r2 := around_rot (G := G) fun x u y v => cornerWalk G u x v y
  have r3 := around_rot (G := G) fun x u y v => cornerWalk G y u x v
  have r4 := around_rot (G := G) (cornerWalk G)
  have r5 := around_rev (G := G) (cornerWalk G)
  have r6 := around_rot (G := G) fun x u y v => cornerWalk G v y u x
  have r7 := around_rot (G := G) fun x u y v => cornerWalk G y v x u
  have r8 := around_rot (G := G) fun x u y v => cornerWalk G u y v x
  have t : tr (T ∘ₗ Z) = ∑ x, ∑ y ∈ Diagonal.across G x, T (Z (Matrix.single x y 1)) x y :=
    trace_across fun X _ _ => (contact_signs h (Z X)).out
  rw [LinearMap.trace_comp_comm',t]
  simp only [← mul_sum] at a
  rw [a,around_add,around_scale (-6) fun _ _ _ _ => 1,around_scale (1/4) fun x u y v =>
    cornerWalk G y u x v + cornerWalk G x u y v + cornerWalk G v y u x + cornerWalk G u y v x,
    around_add,around_add,around_add,around_count h] at b
  linarith only [b,r1,r2,r3,r4,r5,r6,r7,r8]

lemma thin_met (h : G.IsSRGWith 99 14 1 2) :
    entryNorm (Θ ∘ₗ sandwich G ∘ₗ P) ≤ 31682 - 122/99 * ((prismPairs G).card : ℚ) +
      1/6 * ∑ w : Walk G, met w := by
  have a := trim_split h (sandwich G ∘ₗ P)
  linarith only [a,sandwich_tips h,tip_total_met h,star_bound h]

theorem cube_ceiling (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 731 := by
  have t := full_rank_test h (thin_met h) (joint_corner h) (edge_square h) (f := 2) (g := 1)
    (l := 81) (p := -6) (t := 53/50) (by norm_num) (by norm_num) (by norm_num) 41
  rw [opposite_trace h,positive_layer_trace h,negative_layer_trace h] at t
  by_contra! e
  have k : (732 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  have g : (0 : ℚ) ≤ (grids G).card := Nat.cast_nonneg _
  have b1 : 3 * ((prismPairs G).card : ℚ) ≤ 2079 + 9 * ((grids G).card : ℚ) := by
    exact_mod_cast (Diagonal.prism_balance h).1
  have b2 : 27 * ((prismPairs G).card : ℚ) + 36 * ((grids G).card : ℚ) ≤ 24948 := by
    have b := Diagonal.prism_grid_bound h
    exact_mod_cast (show 27 * (prismPairs G).card + 36 * (grids G).card ≤ 24948 by omega)
  linarith only [t,k,p,g,b1,b2,moment_corner h,moment_cubes h,corner_met h,met_total h,met_prisms h]

end Conway99.Correspondence
