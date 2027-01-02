module

public import ConformalDecomposition.ThreeDimMachine
public import ConformalDecomposition.LocalRealization
public import WeightedPullbacks.JetLimit
public import WeightedPullbacks.SquareMap

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open Filter Topology Set Metric Matrix Module LinearMap
open Gromov Gromov.Jets Gromov.Jets.RealChart Gromov.Targets Gromov.Nash
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Engine HigherOrderPDE.MongeAmpere
open Wave3.Pullbacks Wave3.Pullbacks.Frame

namespace ConformalDecomposition

section ThreeDimWitness

def U3D : Columns 3 6
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![0, 2, 0]
  | ⟨2, _⟩ => ![0, 0, 1]
  | ⟨3, _⟩ => ![2, 0, 0]
  | ⟨4, _⟩ => ![0, 1, 0]
  | ⟨5, _⟩ => ![0, 0, 1]

def l3D : Fin 3 → Vec 3
  | ⟨0, _⟩ => ![1, 1, 0]
  | ⟨1, _⟩ => ![0, 1, 1]
  | ⟨2, _⟩ => ![1, 0, 1]

def v3D : Fin 3 → Vec 6
  | ⟨0, _⟩ => ![2, 0, 0, -1, 0, 0]
  | ⟨1, _⟩ => ![0, 1, 0, 0, -2, 0]
  | ⟨2, _⟩ => ![0, 0, 1, 0, 0, -1]

def B3D : Shape 3 6 :=
  fun t r => ∑ a : Fin 3, square (l3D a) t * v3D a r

lemma project_U3D_surj : Function.Surjective (project U3D) := by
  intro w
  refine ⟨![w 0, (1 / 2 : ℝ) * w 1, w 2, 0, 0, 0], ?_⟩
  funext i
  fin_cases i <;> simp [project, U3D, Fin.sum_univ_six]

lemma project_U3D_v3D (a : Fin 3) : project U3D (v3D a) = 0 := by
  funext i
  fin_cases a <;> fin_cases i <;> simp [project, U3D, v3D, Fin.sum_univ_six]

lemma v3D_orth (a b : Fin 3) (hab : a ≠ b) : v3D a ⬝ᵥ v3D b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [dotProduct, v3D, Fin.sum_univ_six]

lemma B3D_gauss : Gauss (project U3D).ker B3D := by
  refine ⟨fun t => ?_, fun i j k l => ?_⟩
  · change project U3D (B3D t) = 0
    have hlin : B3D t = ∑ a : Fin 3, square (l3D a) t • v3D a := by
      funext r; simp [B3D, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hlin, map_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [map_smul, project_U3D_v3D a, smul_zero]
  · have hdot (s₁ s₂ : SymSlotP 3 2) :
        B3D s₁ ⬝ᵥ B3D s₂ = ∑ a : Fin 3, square (l3D a) s₁ * square (l3D a) s₂ * (v3D a ⬝ᵥ v3D a) := by
      simp only [dotProduct, B3D, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun r _ => by ring
      · intro b _ hba
        have h0 : ∑ r : Fin 6, square (l3D b) s₁ * v3D b r * (square (l3D a) s₂ * v3D a r) =
            (square (l3D b) s₁ * square (l3D a) s₂) * (v3D b ⬝ᵥ v3D a) := by
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [h0, v3D_orth b a hba, mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hdot, hdot]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [square_slot]
    ring

lemma blockMat_U3D_det (ν : Fin 2) : (blockMat U3D ν).det ≠ 0 := by
  fin_cases ν <;>
    simp [blockMat, U3D, blockIdx, Matrix.det_fin_three]

lemma rich_U3D_B3D :
    (planes c32 0 U3D).range ⊔ (project U3D).ker.map (traceForm B3D) = ⊤ := by
  refine eq_top_iff.mpr fun g _ => ?_

  have hv1 : traceForm B3D (v3D 1) ∈ (project U3D).ker.map (traceForm B3D) :=
    Submodule.mem_map_of_mem (project_U3D_v3D 1)
  let c12 : ℝ := g (slotOf 1 2) / 5
  let g1 : Form 3 := g - c12 • traceForm B3D (v3D 1)
  let c_w0 : ℝ := (g1 (slotOf 1 1) - g1 (slotOf 2 2)) / 3
  let c_w1 : ℝ := (4 * g1 (slotOf 2 2) - g1 (slotOf 1 1)) / 3
  let p : Vec 3 := ![(g1 (slotOf 0 0) - c_w0 - 4 * c_w1) / 2, g1 (slotOf 0 1), g1 (slotOf 0 2)]
  have hmem : planes c32 0 U3D (p, ![c_w0, c_w1]) + c12 • traceForm B3D (v3D 1) ∈
      (planes c32 0 U3D).range ⊔ (project U3D).ker.map (traceForm B3D) :=
    Submodule.add_mem_sup ⟨(p, ![c_w0, c_w1]), rfl⟩ (Submodule.smul_mem _ c12 hv1)
  have heq : planes c32 0 U3D (p, ![c_w0, c_w1]) + c12 • traceForm B3D (v3D 1) = g := by
    funext t
    have ht : t = slotOf (repT t 0) (repT t 1) := (Frame.slot t).symm
    rw [ht]
    set a := repT t 0
    set b := repT t 1
    have htv (i j : Fin 3) : traceForm B3D (v3D 1) (slotOf i j) = 5 * (l3D 1 i * l3D 1 j) := by
      simp only [traceForm, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, B3D, square_slot,
        Fin.sum_univ_three, Fin.sum_univ_six, v3D, l3D]
      norm_num; ring
    have hpl (i j : Fin 3) :
        planes c32 0 U3D (p, ![c_w0, c_w1]) (slotOf i j) =
          ((if i = 0 then p j else 0) + (if j = 0 then p i else 0)) +
          c_w0 * (U3D 0 i * U3D 0 j + U3D 1 i * U3D 1 j + U3D 2 i * U3D 2 j) +
          c_w1 * (U3D 3 i * U3D 3 j + U3D 4 i * U3D 4 j + U3D 5 i * U3D 5 j) := by
      simp only [planes_apply, Pi.add_apply, leading, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.smul_apply, smul_eq_mul, square_slot, coeff, c32, conformalAssignment,
        Fin.sum_univ_six]
      rcases indices i j with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> norm_num <;> ring
    change planes c32 0 U3D (p, ![c_w0, c_w1]) (slotOf a b) +
      c12 * traceForm B3D (v3D 1) (slotOf a b) = g (slotOf a b)
    rw [hpl a b, htv a b]
    have hsym (i j : Fin 3) : g (slotOf i j) = g (slotOf j i) := by rw [slot_comm]
    generalize a = i, b = j
    fin_cases i <;> fin_cases j <;>
      norm_num [p, g1, c_w0, c_w1, c12, U3D, l3D, htv, hsym 1 0, hsym 2 0, hsym 2 1] <;> ring

  rwa [heq] at hmem

def gFlatJet3D : MetricJet 3 :=
  fun t b => if b = 0 then baseMetric U3D t else 0

def mi3 (a b c : ℕ) : MI 3 := ![a, b, c]

def dW3D : Maps 3 2 :=
  fun i b => if b = mi3 4 0 0 then ![120, -120] i else 0

def dZ3D : Maps 3 6 :=
  fun r b =>
    if b = mi3 4 0 0 then ![144, 0, 0, -72, 0, 0] r
    else if b = mi3 5 0 0 then ![-216, -432, 0, -432, -216, 0] r
    else if b = mi3 4 1 0 then ![-72, -144, 0, -144, -72, 0] r
    else 0

lemma deg_mi3 (a b c : ℕ) : deg (mi3 a b c) = a + b + c := by
  simp [deg, mi3, Fin.sum_univ_three]

lemma low_dW3D : Low dW3D 4 := by
  intro i b hb
  have hne : b ≠ mi3 4 0 0 := fun h => by rw [h, deg_mi3] at hb; omega
  simp [dW3D, hne]

lemma low_dZ3D : Low dZ3D 4 := by
  intro r b hb
  have h1 : b ≠ mi3 4 0 0 := fun h => by rw [h, deg_mi3] at hb; omega
  have h2 : b ≠ mi3 5 0 0 := fun h => by rw [h, deg_mi3] at hb; omega
  have h3 : b ≠ mi3 4 1 0 := fun h => by rw [h, deg_mi3] at hb; omega
  simp [dZ3D, h1, h2, h3]

lemma times_deg_four_five {f g : Scalar 3 ℝ} (hg : ∀ b, deg b < 4 → g b = 0)
    (b : MI 3) (hb : deg b = 5) :
    times f g b = f 0 * g b + ∑ i : Fin 3, (b i : ℝ) * f (unitMI i) * g (fun j => if j = i then b j - 1 else b j) := by

  have hrec : ∀ (n_ind : ℕ) (f' : Scalar 3 ℝ) (g' : Scalar 3 ℝ) (c : MI 3),
      deg c = n_ind → (∀ e, deg e + 1 < n_ind → g' e = 0) →
      times f' g' c = f' 0 * g' c +
        ∑ j : Fin 3, (c j : ℝ) * f' (unitMI j) * g' (fun k => if k = j then c k - 1 else c k) := by
    intro n_ind
    induction n_ind with
    | zero =>
      intro f' g' c hc _
      have hc0 : c = 0 := by
        funext j
        have hj : c j ≤ deg c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change c j = 0
        omega
      subst hc0
      simp [times_zero]
    | succ n_ind ih =>
      intro f' g' c hc hg'
      have hex : ∃ p : Fin 3, 0 < c p := by
        by_contra hall; push Not at hall
        have hz : deg c = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
        omega
      obtain ⟨p, hp⟩ := hex
      let c' : MI 3 := fun k => if k = p then c k - 1 else c k
      have hc_eq : c = c' + unitMI p := by
        funext k; by_cases hk : k = p <;> simp [c', unitMI, hk]; omega
      have hdc' : deg c' = n_ind := by rw [hc_eq, deg_step] at hc; omega
      rw [hc_eq, times_next]
      have h1 : times (delta p f') g' c' = delta p f' 0 * g' c' := by
        refine times_principal (delta p f') g' c' fun e he => hg' e (by omega)
      have h2 := ih f' (delta p g') c' hdc' (fun e he => hg' (e + unitMI p) (by rw [deg_step]; omega))
      rw [h1, h2]
      have hsum_eq :
          f' (unitMI p) * g' c' +
          (f' 0 * g' (c' + unitMI p) +
            ∑ j : Fin 3, (c' j : ℝ) * f' (unitMI j) * g' ((fun k => if k = j then c' k - 1 else c' k) + unitMI p)) =
          f' 0 * g' (c' + unitMI p) +
            ∑ j : Fin 3, ((c' + unitMI p) j : ℝ) * f' (unitMI j) *
              g' (fun k => if k = j then (c' + unitMI p) k - 1 else (c' + unitMI p) k) := by
        have hterm (j : Fin 3) :
            ((c' + unitMI p) j : ℝ) * f' (unitMI j) *
              g' (fun k => if k = j then (c' + unitMI p) k - 1 else (c' + unitMI p) k) =
            (if j = p then f' (unitMI p) * g' c' else 0) +
              (c' j : ℝ) * f' (unitMI j) * g' ((fun k => if k = j then c' k - 1 else c' k) + unitMI p) := by
          by_cases hjp : j = p
          · subst hjp
            have hmi1 : (fun k => if k = j then (c' + unitMI j) k - 1 else (c' + unitMI j) k) = c' := by
              funext k; by_cases hk : k = j <;> simp [unitMI, hk]
            by_cases hcj : c' j = 0
            · rw [hmi1]; simp [hcj, unitMI]
            · have hmi2 : (fun k => if k = j then c' k - 1 else c' k) + unitMI j = c' := by
                funext k; by_cases hk : k = j <;> simp [unitMI, hk]; omega
              rw [hmi1, hmi2]; simp [unitMI]
              ring
          · have hmi : (fun k => if k = j then (c' + unitMI p) k - 1 else (c' + unitMI p) k) =
                (fun k => if k = j then c' k - 1 else c' k) + unitMI p := by
              funext k
              by_cases hkj : k = j
              · subst hkj; simp [unitMI, hjp]
              · by_cases hkp : k = p <;> simp [unitMI, hkj, hkp, Ne.symm hjp]
            rw [hmi]; simp [hjp, unitMI]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
        ring
      simpa [delta, zero_add] using hsum_eq
  exact hrec 5 f g b hb (fun e he => hg e (by omega))

lemma fit5_perturbed {w₅ : Maps 3 2} {z₅ z_base : Maps 3 6}
    (hLevel : Level U3D B3D z_base)
    (hw5 : Matches w₅ (initial 3 2) 3)
    (hz5 : Matches z₅ z_base 3)
    (hfit5 : Fit c32 w₅ z₅ gFlatJet3D 5) :
    Fit c32 (w₅ + dW3D) (z₅ + dZ3D) gFlatJet3D 5 := by
  have hflux0 (r : Fin 6) (k : Fin 3) : Frame.flux c32 w₅ z₅ r k 0 = U3D r k := by
    have hm := matches_input hw5 hz5 (c32 r) r k k
    have hfl : Frame.flux c32 w₅ z₅ r k 0 = Frame.flux c32 (initial 3 2) z_base r k 0 := by
      simp only [Frame.flux, times_zero, hm.1, hm.2.2.1]
    rw [hfl, flux_initial]
    have h1 := congrFun (congrFun hLevel.first r) k
    simpa [directions, gradient, delta] using h1
  have hflux1 (r : Fin 6) (k i : Fin 3) : Frame.flux c32 w₅ z₅ r k (unitMI i) = B3D (slotOf k i) r := by
    have hm := matches_input hw5 hz5 (c32 r) r i k
    have hfl : Frame.flux c32 w₅ z₅ r k (unitMI i) = Frame.flux c32 (initial 3 2) z_base r k (unitMI i) := by
      simp only [Frame.flux, order_one, times_zero, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    rw [hfl, flux_initial]
    have h2 := hLevel.second (slotOf k i) r
    have hpe := Frame.pair_eq k i
    simp only [directions, delta, second] at h2 ⊢
    rw [← h2, hpe, add_comm]
  have htop_eq : top (Frame.flux c32 w₅ z₅) = U3D := funext fun r => funext fun k => hflux0 r k
  have hmove_500 (k : Fin 3) :
      move (Frame.flux c32 w₅ z₅) dZ3D k (mi3 5 0 0) = if k = 2 then 0 else 720 := by
    unfold move
    have hterm (r : Fin 6) :
        times (Frame.flux c32 w₅ z₅ r k) (dZ3D r) (mi3 5 0 0) =
          U3D r k * dZ3D r (mi3 5 0 0) + 5 * B3D (slotOf k 0) r * dZ3D r (mi3 4 0 0) := by
      rw [times_deg_four_five (fun b hb => low_dZ3D r b hb) (mi3 5 0 0) (by rw [deg_mi3]),
        hflux0 r k, Fin.sum_univ_three]
      have hmi0 : (fun j : Fin 3 => if j = 0 then mi3 5 0 0 j - 1 else mi3 5 0 0 j) = mi3 4 0 0 := by
        funext j; fin_cases j <;> rfl
      rw [hmi0]
      simp only [mi3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, show (0 : Fin 1).succ = 1 by rfl,
        Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero, hflux1 r k 0]
    simp_rw [hterm]
    fin_cases k <;>
      simp [Fin.sum_univ_six, U3D, dZ3D, B3D, square_slot, l3D, v3D, Fin.sum_univ_three, show mi3 5 0 0 ≠ mi3 4 0 0 by decide] <;>
      norm_num
  have hmove_410 (k : Fin 3) : move (Frame.flux c32 w₅ z₅) dZ3D k (mi3 4 1 0) = 0 := by
    unfold move
    have hterm (r : Fin 6) :
        times (Frame.flux c32 w₅ z₅ r k) (dZ3D r) (mi3 4 1 0) =
          U3D r k * dZ3D r (mi3 4 1 0) + B3D (slotOf k 1) r * dZ3D r (mi3 4 0 0) := by
      rw [times_deg_four_five (fun b hb => low_dZ3D r b hb) (mi3 4 1 0) (by rw [deg_mi3]),
        hflux0 r k, Fin.sum_univ_three]
      have hmi0 : (fun j : Fin 3 => if j = 0 then mi3 4 1 0 j - 1 else mi3 4 1 0 j) = mi3 3 1 0 := by
        funext j; fin_cases j <;> rfl
      have hmi1 : (fun j : Fin 3 => if j = 1 then mi3 4 1 0 j - 1 else mi3 4 1 0 j) = mi3 4 0 0 := by
        funext j; fin_cases j <;> rfl
      have hd310 : dZ3D r (mi3 3 1 0) = 0 := by
        simp [dZ3D, mi3, show (![3, 1, 0] : MI 3) ≠ ![4, 0, 0] by decide,
          show (![3, 1, 0] : MI 3) ≠ ![5, 0, 0] by decide,
          show (![3, 1, 0] : MI 3) ≠ ![4, 1, 0] by decide]

      rw [hmi0, hmi1, hd310]
      simp only [mi3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, show (0 : Fin 1).succ = 1 by rfl,
        Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero,
        mul_zero, zero_add, one_mul, hflux1 r k 1]
    simp_rw [hterm]
    fin_cases k <;>
      simp [Fin.sum_univ_six, U3D, dZ3D, B3D, square_slot, l3D, v3D, Fin.sum_univ_three, show mi3 4 1 0 ≠ mi3 4 0 0 by decide, show mi3 4 1 0 ≠ mi3 5 0 0 by decide]

  have hmove_401 (k : Fin 3) : move (Frame.flux c32 w₅ z₅) dZ3D k (mi3 4 0 1) = 0 := by
    unfold move
    have hterm (r : Fin 6) :
        times (Frame.flux c32 w₅ z₅ r k) (dZ3D r) (mi3 4 0 1) = B3D (slotOf k 2) r * dZ3D r (mi3 4 0 0) := by
      rw [times_deg_four_five (fun b hb => low_dZ3D r b hb) (mi3 4 0 1) (by rw [deg_mi3]),
        hflux0 r k, Fin.sum_univ_three]
      have h401 : dZ3D r (mi3 4 0 1) = 0 := by
        have h1 : mi3 4 0 1 ≠ mi3 4 0 0 := fun h => by have := congrFun h 2; simp [mi3] at this
        have h2 : mi3 4 0 1 ≠ mi3 5 0 0 := fun h => by have := congrFun h 0; simp [mi3] at this
        have h3 : mi3 4 0 1 ≠ mi3 4 1 0 := fun h => by have := congrFun h 1; simp [mi3] at this
        simp [dZ3D, h1, h2, h3]
      have hmi0 : (fun j : Fin 3 => if j = 0 then mi3 4 0 1 j - 1 else mi3 4 0 1 j) = mi3 3 0 1 := by
        funext j; fin_cases j <;> rfl
      have hmi2 : (fun j : Fin 3 => if j = 2 then mi3 4 0 1 j - 1 else mi3 4 0 1 j) = mi3 4 0 0 := by
        funext j; fin_cases j <;> rfl
      have hd301 : dZ3D r (mi3 3 0 1) = 0 := by
        simp [dZ3D, mi3, show (![3, 0, 1] : MI 3) ≠ ![4, 0, 0] by decide,
          show (![3, 0, 1] : MI 3) ≠ ![5, 0, 0] by decide,
          show (![3, 0, 1] : MI 3) ≠ ![4, 1, 0] by decide]
      rw [hmi0, hmi2, hd301, h401]
      simp only [mi3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, show (0 : Fin 1).succ = 1 by rfl,
        Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, mul_zero, zero_add, one_mul, hflux1 r k 2]
    simp_rw [hterm]
    fin_cases k <;>
      simp [Fin.sum_univ_six, dZ3D, B3D, square_slot, l3D, v3D, Fin.sum_univ_three]

  have hmove_other (k : Fin 3) (e : MI 3) (he : deg e ≤ 5)
      (h1 : e ≠ mi3 5 0 0) (h2 : e ≠ mi3 4 1 0) (h3 : e ≠ mi3 4 0 1) :
      move (Frame.flux c32 w₅ z₅) dZ3D k e = 0 := by
    by_cases he4 : deg e ≤ 4
    · rw [move_low (Frame.flux c32 w₅ z₅) low_dZ3D k e he4, htop_eq]
      by_cases h400 : e = mi3 4 0 0
      · subst h400
        have hv : (fun r : Fin 6 => dZ3D r (mi3 4 0 0)) = (72 : ℝ) • v3D 0 := by
          funext r; fin_cases r <;> simp [dZ3D, v3D, mi3]; norm_num
        rw [hv, map_smul, project_U3D_v3D 0, smul_zero]; rfl
      · have hz : (fun r : Fin 6 => dZ3D r e) = 0 := by
          funext r
          have h500 : e ≠ mi3 5 0 0 := h1
          have h410 : e ≠ mi3 4 1 0 := h2
          simp [dZ3D, h400, h500, h410]
        rw [hz, map_zero]; rfl
    · have he5 : deg e = 5 := by omega
      unfold move
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [times_deg_four_five (fun b hb => low_dZ3D r b hb) e he5]
      have hge : dZ3D r e = 0 := by
        have h400 : e ≠ mi3 4 0 0 := fun h => by rw [h, deg_mi3] at he5; omega
        simp [dZ3D, h400, h1, h2]
      rw [hge, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hej : e j = 0
      · simp [hej]
      · let b' : MI 3 := fun m => if m = j then e m - 1 else e m
        have hback : b' + unitMI j = e := by
          funext m
          by_cases hm : m = j <;> simp [b', unitMI, hm]
          omega
        have hsub_ne : b' ≠ mi3 4 0 0 := by
          intro heq
          rw [heq] at hback
          fin_cases j
          · exact h1 (hback.symm.trans (by funext m; fin_cases m <;> rfl))
          · exact h2 (hback.symm.trans (by funext m; fin_cases m <;> rfl))
          · exact h3 (hback.symm.trans (by funext m; fin_cases m <;> rfl))
        have hd4 : deg b' = 4 := by
          have := congrArg deg hback
          rw [deg_step] at this
          omega
        have hne5 : b' ≠ mi3 5 0 0 := fun h => by rw [h, deg_mi3] at hd4; omega

        have hne41 : b' ≠ mi3 4 1 0 :=
          fun h => by rw [h, deg_mi3] at hd4; omega
        change _ * dZ3D r b' = _
        simp [dZ3D, hsub_ne, hne5, hne41]
  intro t b hb
  rw [expansion c32 w₅ z₅ low_dW3D low_dZ3D (by omega : 3 ≤ 4) t b (by omega), hfit5 t b hb]
  by_cases hb400 : b = mi3 4 0 0
  · subst hb400
    have hadd0 : mi3 4 0 0 + unitMI (0 : Fin 3) = mi3 5 0 0 := by funext j; fin_cases j <;> rfl
    have hadd1 : mi3 4 0 0 + unitMI (1 : Fin 3) = mi3 4 1 0 := by funext j; fin_cases j <;> rfl
    have hadd2 : mi3 4 0 0 + unitMI (2 : Fin 3) = mi3 4 0 1 := by funext j; fin_cases j <;> rfl
    have hmv (k i : Fin 3) :
        move (Frame.flux c32 w₅ z₅) dZ3D k (mi3 4 0 0 + unitMI i) =
          if i = 0 ∧ k ≠ 2 then 720 else 0 := by
      fin_cases i <;> norm_num
      · rw [hadd0, hmove_500 k]
      · rw [hadd1, hmove_410 k]
      · rw [hadd2, hmove_401 k]
    have hchg : changeForm c32 w₅ z₅ (vectors dW3D (mi3 4 0 0)) t =
        240 * (U3D 0 (repT t 0) * U3D 0 (repT t 1) + U3D 1 (repT t 0) * U3D 1 (repT t 1) +
               U3D 2 (repT t 0) * U3D 2 (repT t 1)) -
        240 * (U3D 3 (repT t 0) * U3D 3 (repT t 1) + U3D 4 (repT t 0) * U3D 4 (repT t 1) +
               U3D 5 (repT t 0) * U3D 5 (repT t 1)) := by
      unfold changeForm
      have hrw (r : Fin 6) : root w₅ (c32 r) 0 = 1 := by
        cases hcr : c32 r with
        | none => rfl
        | some i =>
          change w₅ i 0 = 1
          rw [hw5 i 0 (by simp [deg])]; simp [initial, oneJet]
      have hgr (r : Fin 6) : Frame.gram z₅ r t 0 = U3D r (repT t 0) * U3D r (repT t 1) := by
        simp only [Frame.gram, times_zero, delta, zero_add]
        rw [hz5 r (unitMI (repT t 0)) (by simp [deg, unitMI]),
          hz5 r (unitMI (repT t 1)) (by simp [deg, unitMI])]
        have h0 := congrFun (congrFun hLevel.first r) (repT t 0)
        have h1 := congrFun (congrFun hLevel.first r) (repT t 1)
        simpa [gradient, delta] using congrArg₂ (· * ·) h0 h1
      simp_rw [hrw, hgr]
      simp only [Fin.sum_univ_six, c32, conformalAssignment, coeff]
      norm_num [vectors, dW3D]; ring
    have hshp : shapeForm (Frame.flux c32 w₅ z₅) (vectors dZ3D (mi3 4 0 0)) t =
        720 * (l3D 0 (repT t 0) * l3D 0 (repT t 1)) := by
      unfold shapeForm
      have hdr (r : Fin 6) : drift (Frame.flux c32 w₅ z₅) r t 0 = 2 * B3D (slotOf (repT t 0) (repT t 1)) r := by
        unfold drift
        simp only [Pi.add_apply, delta, zero_add, hflux1, slot_comm (repT t 1) (repT t 0)]
        ring
      simp_rw [hdr]
      simp only [Fin.sum_univ_six, vectors, dZ3D, ↓reduceIte, B3D, square_slot, Fin.sum_univ_three,
        l3D, v3D]
      norm_num; ring

    rw [hchg, hmv, hmv, hshp]
    generalize repT t 0 = i, repT t 1 = j
    fin_cases i <;> fin_cases j <;> simp [U3D, l3D] <;> norm_num; ring
  · have hw0 : vectors dW3D b = 0 := by funext i; simp [vectors, dW3D, hb400]
    have hz0 : vectors dZ3D b = 0 := by
      funext r
      have h500 : b ≠ mi3 5 0 0 := fun h => by rw [h, deg_mi3] at hb; omega
      have h410 : b ≠ mi3 4 1 0 := fun h => by rw [h, deg_mi3] at hb; omega
      simp [vectors, dZ3D, hb400, h500, h410]
    have hchg0 : changeForm c32 w₅ z₅ (vectors dW3D b) t = 0 := by
      rw [hw0]; unfold changeForm; refine Finset.sum_eq_zero fun r _ => ?_; cases c32 r <;> simp [coeff]
    have hshp0 : shapeForm (Frame.flux c32 w₅ z₅) (vectors dZ3D b) t = 0 := by
      rw [hz0]; unfold shapeForm; simp
    have hmv0 (k i : Fin 3) : move (Frame.flux c32 w₅ z₅) dZ3D k (b + unitMI i) = 0 := by
      by_cases h500 : b + unitMI i = mi3 5 0 0
      · exfalso
        apply hb400
        have hi : i = 0 := by
          have hi := congrFun h500 i
          fin_cases i <;> simp [unitMI, mi3] at hi ⊢
        subst i
        funext j
        have hj := congrFun h500 j
        fin_cases j <;> simp [unitMI, mi3] at hj ⊢ <;> omega

      · by_cases h410 : b + unitMI i = mi3 4 1 0
        · rw [h410]; exact hmove_410 k
        · by_cases h401 : b + unitMI i = mi3 4 0 1
          · rw [h401]; exact hmove_401 k
          · exact hmove_other k (b + unitMI i) (by rw [deg_step]; omega) h500 h410 h401
    rw [hchg0, hshp0, hmv0, hmv0]
    ring

lemma extend_from_five {g : MetricJet 3} (a : Approx 0 c32 g 2) (M : ℕ) :
    ∃ (W : Maps 3 2) (V : Maps 3 6),
      Matches W a.w 5 ∧ Matches V a.z 5 ∧ Fit c32 W V g (M + 5) := by
  induction M with
  | zero => exact ⟨a.w, a.z, Matches.refl _ _, Matches.refl _ _, a.fit⟩
  | succ M ih =>
    suffices h : ∀ k : ℕ, ∃ u : Approx 0 c32 g (k + 2), Matches u.w a.w 5 ∧ Matches u.z a.z 5 by
      obtain ⟨u, hw, hz⟩ := h (M + 1)
      exact ⟨u.w, u.z, hw, hz, by simpa [Nat.add_assoc] using u.fit⟩
    intro k
    induction k with
    | zero => exact ⟨a, Matches.refl _ _, Matches.refl _ _⟩
    | succ k ihk =>
      obtain ⟨uk, hwk, hzk⟩ := ihk
      obtain ⟨uk1, hw1, hz1⟩ := extend_one (k + 2) uk
      exact ⟨uk1, (hw1.mono (by omega)).trans hwk, (hz1.mono (by omega)).trans hzk⟩

end ThreeDimWitness

section JetRealizationBridge

lemma smooth_univ_iff {n : ℕ} (f : ↥(Set.univ : Set (Space n)) → ℝ) :
    Smooth (⟨0, Set.mem_univ _⟩ : (Set.univ : Set (Space n))) f ↔
      ContDiff ℝ ∞ (fun u : R n => f ⟨u, Set.mem_univ _⟩) := by
  let p0 : (Set.univ : Set (Space n)) := ⟨0, Set.mem_univ _⟩
  have hret (u : R n) : retract p0 u = ⟨u, Set.mem_univ _⟩ := by simp [retract]
  constructor
  · intro hf
    refine contDiff_iff_contDiffAt.mpr fun u => ?_
    have h1 := hf ⟨u, Set.mem_univ _⟩
    simpa [retract] using h1
  · intro hf y
    simpa [retract] using hf.contDiffAt (x := y.val)

lemma iterD_univ_eq_dList {n : ℕ} (f : ↥(Set.univ : Set (Space n)) → ℝ) (l : List (Fin n)) (u : R n) :
    iterD (⟨0, Set.mem_univ _⟩ : (Set.univ : Set (Space n))) l f ⟨u, Set.mem_univ _⟩ =
      dList l (fun v : R n => f ⟨v, Set.mem_univ _⟩) u := by
  let p0 : (Set.univ : Set (Space n)) := ⟨0, Set.mem_univ _⟩
  have hret (v : R n) : retract p0 v = ⟨v, Set.mem_univ _⟩ := by simp [retract]
  induction l generalizing u with
  | nil => rfl
  | cons i l ih =>
    change partialD p0 i (iterD p0 l f) ⟨u, Set.mem_univ _⟩ =
      d1 i (dList l (fun v => f ⟨v, Set.mem_univ _⟩)) u
    have hfn : (fun v : R n => iterD p0 l f (retract p0 v)) =
        dList l (fun v => f ⟨v, Set.mem_univ _⟩) := funext fun v => by rw [hret, ih v]
    unfold partialD d1
    rw [hfn]
    rfl

lemma iteratedFDeriv_basis_eq_dList {n : ℕ} {f : R n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ (m : ℕ) (idx : Fin m → Fin n) (x : R n),
      iteratedFDeriv ℝ m f x (fun j => basisVector (idx j)) =
        dList (List.ofFn idx) f x := by
  intro m
  induction m with
  | zero =>
    intro idx x
    simp [iteratedFDeriv_zero_apply, dList]
  | succ m ih =>
    intro idx x
    rw [List.ofFn_succ, dList]
    have hstep := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (x := x) (n := m)
      (m := fun j => basisVector (idx j))
    rw [hstep]
    have hd1 : d1 (idx 0) (dList (List.ofFn (fun j : Fin m => idx j.succ)) f) x =
        fderiv ℝ (fun y => iteratedFDeriv ℝ m f y (fun j => basisVector (idx j.succ))) x
          (basisVector (idx 0)) := by
      have hfn : dList (List.ofFn (fun j : Fin m => idx j.succ)) f =
          fun y => iteratedFDeriv ℝ m f y (fun j => basisVector (idx j.succ)) :=
        funext fun y => (ih (fun j => idx j.succ) y).symm
      rw [hfn]; rfl
    rw [hd1]
    let E_ev : ContinuousMultilinearMap ℝ (fun _ : Fin m => R n) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => R n) ℝ (fun j => basisVector (idx j.succ))
    have hcomp : HasFDerivAt (fun y => E_ev (iteratedFDeriv ℝ m f y))
        (E_ev.comp (fderiv ℝ (iteratedFDeriv ℝ m f) x)) x :=
      E_ev.hasFDerivAt.comp x
        ((hf.iteratedFDeriv_right (m := ∞) (i := m) (by simp)).differentiable (by simp) x).hasFDerivAt
    have heq := congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector (idx 0))) hcomp.fderiv
    exact heq.symm

lemma multilinear_eq_zero_of_basis {n m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => R n) ℝ)
    (h : ∀ idx : Fin m → Fin n, M (fun j => basisVector (idx j)) = 0) : M = 0 := by
  ext v
  have hv : v = fun j => ∑ i : Fin n, v j i • basisVector i := by
    funext j k
    simp [Finset.sum_apply, basisVector, Pi.single_apply]
  change M.toMultilinearMap v = 0
  rw [hv, M.toMultilinearMap.map_sum (fun j i => v j i • basisVector i)]
  refine Finset.sum_eq_zero fun idx _ => ?_
  rw [M.toMultilinearMap.map_smul_univ (fun j => v j (idx j)) (fun j => basisVector (idx j))]
  change _ • M (fun j => basisVector (idx j)) = _
  rw [h idx, smul_zero]

lemma realize_maps_flat3D {M : ℕ} {W : Maps 3 2} {V : Maps 3 6}
    (hfit : Fit c32 W V gFlatJet3D (M + 1)) :
    ∃ X : R 3 → R 8, ContDiff ℝ ∞ X ∧
      (∀ i : Fin 2, ∀ b : MI 3, deg b ≤ M + 3 →
        dList (word_exists b).choose (fun u => X u (Fin.castAdd 6 i)) 0 = W i b) ∧
      (∀ r : Fin 6, ∀ b : MI 3, deg b ≤ M + 3 →
        dList (word_exists b).choose (fun u => X u (Fin.natAdd 2 r)) 0 = V r b) ∧
      (∀ l ≤ M, iteratedFDeriv ℝ l (fun y : R 3 => (fun i j => normalMatrix U3D i j) - sqPhi c32 X y) 0 = 0) := by
  let O : Set (Space 3) := Set.univ
  have hO : IsOpen O := isOpen_univ
  let p0 : O := ⟨0, Set.mem_univ _⟩
  choose Wf hWf_sm hWf_jet using fun i : Fin 2 =>
    exists_smooth_taylor_jet hO p0 p0 (M + 4) (fun b => W i (coord b))
  choose Zf hZf_sm hZf_jet using fun r : Fin 6 =>
    exists_smooth_taylor_jet hO p0 p0 (M + 4) (fun b => V r (coord b))
  let X : R 3 → R 8 := fun u =>
    Fin.addCases (m := 2) (n := 6) (motive := fun _ => ℝ) (fun i => Wf i ⟨u, Set.mem_univ _⟩) (fun r => Zf r ⟨u, Set.mem_univ _⟩)
  have hX_sm : ContDiff ℝ ∞ X := by
    refine contDiff_pi.mpr fun idx => ?_
    refine Fin.addCases (m := 2) (n := 6) (motive := fun j => ContDiff ℝ ∞ (fun x => X x j)) (fun i => ?_) (fun r => ?_) idx
    · simpa [X] using (smooth_univ_iff (Wf i)).mp (hWf_sm i)
    · simpa [X] using (smooth_univ_iff (Zf r)).mp (hZf_sm r)
  have hW_match (i : Fin 2) (b : MI 3) (hb : deg b ≤ M + 3) :
      lift p0 (Wf i) p0 b = W i b := by
    have hlt (j : Fin 3) : b j < M + 4 := by
      have : b j ≤ deg b := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    let bx : Box 3 (M + 4) := fun j => ⟨b j, hlt j⟩
    have hcb : coord bx = b := funext fun j => rfl
    rw [← hcb]; exact hWf_jet i bx
  have hV_match (r : Fin 6) (b : MI 3) (hb : deg b ≤ M + 3) :
      lift p0 (Zf r) p0 b = V r b := by
    have hlt (j : Fin 3) : b j < M + 4 := by
      have : b j ≤ deg b := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    let bx : Box 3 (M + 4) := fun j => ⟨b j, hlt j⟩
    have hcb : coord bx = b := funext fun j => rfl
    rw [← hcb]; exact hZf_jet r bx
  have hW_dList (i : Fin 2) (b : MI 3) (hb : deg b ≤ M + 3) :
      dList (word_exists b).choose (fun u => X u (Fin.castAdd 6 i)) 0 = W i b := by
    have h1 := hW_match i b hb
    unfold lift at h1
    rw [iterD_univ_eq_dList] at h1
    simpa [X] using h1
  have hV_dList (r : Fin 6) (b : MI 3) (hb : deg b ≤ M + 3) :
      dList (word_exists b).choose (fun u => X u (Fin.natAdd 2 r)) 0 = V r b := by
    have h1 := hV_match r b hb
    unfold lift at h1
    rw [iterD_univ_eq_dList] at h1
    simpa [X] using h1
  refine ⟨X, hX_sm, hW_dList, hV_dList, ?_⟩
  have herr_sm : ContDiff ℝ ∞ (fun y : R 3 => (fun i j => normalMatrix U3D i j) - sqPhi c32 X y) :=
    contDiff_const.sub (contDiff_iff_contDiffAt.mpr fun y => ((sqOp c32).reg_phi (Reg.of_global hX_sm)).atPt)
  intro l hl
  refine iteratedFDeriv_pi_vanish herr_sm.contDiffAt (fun i =>
    iteratedFDeriv_pi_vanish ((contDiff_apply ℝ _ i).comp herr_sm).contDiffAt (fun j l' hl' => ?_))
    l (Nat.lt_succ_of_le hl)
  have hsm_ij : ContDiff ℝ ∞ (fun y : R 3 => normalMatrix U3D i j - sqPhi c32 X y i j) :=
    ((contDiff_apply ℝ (fun _ => ℝ) j).comp ((contDiff_apply ℝ _ i).comp herr_sm))
  apply multilinear_eq_zero_of_basis
  intro idx
  change iteratedFDeriv ℝ l' (fun y : R 3 => normalMatrix U3D i j - sqPhi c32 X y i j) 0 (fun j => basisVector (idx j)) = 0
  rw [iteratedFDeriv_basis_eq_dList hsm_ij l' idx 0]
  let w_list : List (Fin 3) := List.ofFn idx
  let b : MI 3 := RealChart.order w_list
  have hdeg_b : deg b = l' := by
    have hord_deg : ∀ ls : List (Fin 3), deg (order ls) = ls.length := by
      intro ls; induction ls with
      | nil => simp [RealChart.order, deg]
      | cons a rest ih => rw [order_cons, deg_step, ih]; simp
    simpa [b, w_list] using hord_deg w_list
  let t : SymSlotP 3 2 := slotOf i j
  have hsq_metric : (fun y : R 3 => sqPhi c32 X y i j) =
      fun y => metric c32 p0 (fun a₀ u => Wf a₀ u ^ 2) Zf ⟨y, Set.mem_univ _⟩ t := by
    funext y
    have hsym : sqPhi c32 X y i j = sqPhi c32 X y (repT t 0) (repT t 1) := by
      rcases indices i j with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1]
      · rw [h0, h1, sqPhi_symm c32 X y i j]
    rw [hsym]
    unfold sqPhi Wave3.Pullbacks.metric wVal zDeriv
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpd (k : Fin 3) : partialD p0 k (Zf r) ⟨y, Set.mem_univ _⟩ = d1 k X y (Fin.natAdd 2 r) := by
      have h1 := iterD_univ_eq_dList (Zf r) [k] y
      change partialD p0 k (Zf r) ⟨y, Set.mem_univ _⟩ = d1 k (fun v => Zf r ⟨v, Set.mem_univ _⟩) y at h1
      rw [h1]
      simpa [X] using d1_eval_coord (hX_sm.differentiable (by simp) y) k (Fin.natAdd 2 r)
    rw [hpd (repT t 0), hpd (repT t 1)]
    cases c32 r <;> simp [X, sq]
  have hmetric_sm : Smooth p0 (fun u : O => metric c32 p0 (fun a₀ v => Wf a₀ v ^ 2) Zf u t) := by
    have h1 : ContDiff ℝ ∞ (fun y : R 3 => metric c32 p0 (fun a₀ v => Wf a₀ v ^ 2) Zf ⟨y, Set.mem_univ _⟩ t) := by
      rw [← hsq_metric]
      exact (contDiff_apply ℝ (fun _ => ℝ) j).comp ((contDiff_apply ℝ _ i).comp
        (contDiff_iff_contDiffAt.mpr fun y => ((sqOp c32).reg_phi (Reg.of_global hX_sm)).atPt))
    exact (smooth_univ_iff _).mpr h1
  have hdiff_dList :
      dList w_list (fun y : R 3 => normalMatrix U3D i j - sqPhi c32 X y i j) 0 =
        (if b = 0 then normalMatrix U3D i j else 0) -
          lift p0 (fun u : O => metric c32 p0 (fun a₀ v => Wf a₀ v ^ 2) Zf u t) p0 b := by
    have hsq_sm : ContDiff ℝ ∞ (fun y : R 3 => sqPhi c32 X y i j) :=
      (contDiff_apply ℝ (fun _ => ℝ) j).comp ((contDiff_apply ℝ _ i).comp
        (contDiff_iff_contDiffAt.mpr fun y => ((sqOp c32).reg_phi (Reg.of_global hX_sm)).atPt))
    have hsub := iteratedFDeriv_sub_apply (i := l') (x := (0 : R 3))
      (contDiffAt_const (c := normalMatrix U3D i j)) (hsq_sm.contDiffAt.of_le (by simp))
    rw [← iteratedFDeriv_basis_eq_dList hsm_ij l' idx 0]
    change iteratedFDeriv ℝ l' ((fun _ : R 3 => normalMatrix U3D i j) -
      (fun y => sqPhi c32 X y i j)) 0 (fun j => basisVector (idx j)) = _
    rw [hsub, sub_apply, iteratedFDeriv_basis_eq_dList hsq_sm]
    congr 1
    · by_cases hb0 : b = 0
      · have hl0 : l' = 0 := by rw [← hdeg_b, hb0]; simp [deg]
        rw [ite_eq_left hb0]
        have hzero (l : ℕ) (hl : l = 0) (v : Fin l → R 3) :
            iteratedFDeriv ℝ l (fun _ : R 3 => normalMatrix U3D i j) 0 v = normalMatrix U3D i j := by
          subst l
          simp [iteratedFDeriv_zero_apply]
        exact hzero _ hl0 _
      · have hl0 : l' ≠ 0 := by
          intro h
          apply hb0
          funext j
          have hj : b j ≤ deg b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          change b j = 0
          omega
        rw [ite_eq_right hb0, iteratedFDeriv_const_of_ne hl0]
        rfl
    · rw [hsq_metric]
      exact ((iterD_univ_eq_dList _ w_list 0).symm.trans (lift_word hmetric_sm hO w_list p0).symm)
  rw [hdiff_dList]
  have hlt_b (j' : Fin 3) : b j' < M + 1 := by
    have : b j' ≤ deg b := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j')
    omega
  let bx : Box 3 (M + 1) := fun j' => ⟨b j', hlt_b j'⟩
  have hcb : coord bx = b := funext fun _ => rfl
  have hprol := congrFun (prolongation c32 hO (W := fun a₀ u => Wf a₀ u ^ 2) (fun a₀ u => (hWf_sm a₀ u).pow 2)
    hZf_sm p0 (M + 1)) (t, bx)
  change lift p0 (fun u => metric c32 p0 (fun a₀ v => Wf a₀ v ^ 2) Zf u t) p0 (coord bx) =
    rows c32 (liftAll p0 (fun a₀ u => Wf a₀ u ^ 2) p0) (liftAll p0 Zf p0) t (coord bx) at hprol
  rw [hcb] at hprol
  have hsq_lift : liftAll p0 (fun a₀ u => Wf a₀ u ^ 2) p0 = squaredJet (liftAll p0 Wf p0) :=
    funext fun a₀ => lift_square hO (hWf_sm a₀) p0
  rw [hprol, hsq_lift]
  have hrows_eq : rows c32 (squaredJet (liftAll p0 Wf p0)) (liftAll p0 Zf p0) t b =
      rows c32 (squaredJet W) V t b :=
    Matches.rows_eq (fun a₀ e he => hW_match a₀ e (by omega)) (fun r e he => hV_match r e (by omega))
      c32 t b le_rfl
  rw [hrows_eq, hfit t b (by omega)]
  simp only [gFlatJet3D, Frame.normalMatrix, Matrix.of_apply, t]
  split_ifs <;> ring

end JetRealizationBridge

end ConformalDecomposition
end
