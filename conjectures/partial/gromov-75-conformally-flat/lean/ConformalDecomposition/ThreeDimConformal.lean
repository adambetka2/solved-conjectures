module

public import ConformalDecomposition.ThreeDimMachine
public import ConformalDecomposition.LocalRealization
public import WeightedPullbacks.JetLimit
public import WeightedPullbacks.SquareMap

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set Metric Matrix Module LinearMap
open Gromov Gromov.Jets Gromov.Jets.RealChart Gromov.Targets Gromov.Nash
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.MongeAmpere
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
  fin_cases a <;> fin_cases i <;> simp [project, U3D, v3D, Fin.sum_univ_six] <;> norm_num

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
      · simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      · intro b _ hba
        have h0 : ∑ r : Fin 6, square (l3D a) s₁ * v3D a r * (square (l3D b) s₂ * v3D b r) =
            (square (l3D a) s₁ * square (l3D b) s₂) * (v3D a ⬝ᵥ v3D b) := by
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [h0, v3D_orth a b hba.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hdot, hdot]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [square_slot]
    ring

lemma blockMat_U3D_det (ν : Fin 2) : (blockMat U3D ν).det ≠ 0 := by
  fin_cases ν <;>
    simp [blockMat, U3D, blockIdx, Matrix.det_fin_three] <;> norm_num

lemma rich_U3D_B3D :
    (planes c32 0 U3D).range ⊔ (project U3D).ker.map (traceForm B3D) = ⊤ := by
  refine eq_top_iff.mpr fun g _ => ?_
  have hl0 : ∀ p : Vec 3, leading 0 p ∈ (planes c32 0 U3D).range := fun p =>
    ⟨(p, 0), by simp [planes_apply, coeff]⟩
  have hw0 : (fun t : SymSlotP 3 2 => ∑ r ∈ Finset.univ.filter (fun r : Fin 6 => c32 r = some 0),
      square (U3D r) t) ∈ (planes c32 0 U3D).range := by
    refine ⟨(0, ![1, 0]), ?_⟩
    funext t
    simp [planes_apply, leading, coeff, c32, conformalAssignment, Fin.sum_univ_six]
    norm_num
  have hw1 : (fun t : SymSlotP 3 2 => ∑ r ∈ Finset.univ.filter (fun r : Fin 6 => c32 r = some 1),
      square (U3D r) t) ∈ (planes c32 0 U3D).range := by
    refine ⟨(0, ![0, 1]), ?_⟩
    funext t
    simp [planes_apply, leading, coeff, c32, conformalAssignment, Fin.sum_univ_six]
    norm_num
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
    have ht : t = slotOf (repT t 0) (repT t 1) := (slot t).symm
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
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, square_slot, coeff, c32, conformalAssignment,
        Fin.sum_univ_six]
      rcases indices i j with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> norm_num <;> ring
    change planes c32 0 U3D (p, ![c_w0, c_w1]) (slotOf a b) +
      c12 * traceForm B3D (v3D 1) (slotOf a b) = g (slotOf a b)
    rw [hpl a b, htv a b]
    have hsym (i j : Fin 3) : g (slotOf i j) = g (slotOf j i) := by rw [slot_comm]
    fin_cases a <;> fin_cases b
    · simp only [p, g1, c_w0, c_w1, c12, U3D, l3D, htv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; norm_num; ring
    · simp only [p, g1, c_w0, c_w1, c12, U3D, l3D, htv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; norm_num; ring
    · simp only [p, g1, c_w0, c_w1, c12, U3D, l3D, htv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; norm_num; ring
    · rw [hsym 1 0]; simp only [p, g1, c_w0, c_w1, c12, U3D, l3D, htv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; norm_num; ring
    · simp only [p, g1, c_w0, c_w1, c12, U3D, l3D, htv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; norm_num; ring
    · simp only [p, g1, c_w0, c_w1, c12, U3D, l3D, htv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; norm_num; ring
    · rw [hsym 2 0]; simp only [p, g1, c_w0, c_w1, c12, U3D, l3D, htv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; norm_num; ring
    · rw [hsym 2 1]; simp only [p, g1, c_w0, c_w1, c12, U3D, l3D, htv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; norm_num; ring
    · simp only [p, g1, c_w0, c_w1, c12, U3D, l3D, htv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; norm_num; ring
  rwa [heq] at hmem

def gFlatJet3D : MetricJet 3 :=
  fun t b => if b = 0 then baseMetric U3D t else 0

def mi3 (a b c : ℕ) : MI 3 := ![a, b, c]

def dW3D : Maps 3 2 :=
  fun i b =>
    if b = mi3 4 0 0 then
      match i with | ⟨0, _⟩ => 120 | ⟨1, _⟩ => -120
    else 0

def dZ3D : Maps 3 6 :=
  fun r b =>
    if b = mi3 4 0 0 then
      match r with
      | ⟨0, _⟩ => 144 | ⟨3, _⟩ => -72 | _ => 0
    else if b = mi3 5 0 0 then
      match r with
      | ⟨0, _⟩ => -216 | ⟨1, _⟩ => -432 | ⟨3, _⟩ => -432 | ⟨4, _⟩ => -216 | _ => 0
    else if b = mi3 4 1 0 then
      match r with
      | ⟨0, _⟩ => -72 | ⟨1, _⟩ => -144 | ⟨3, _⟩ => -144 | ⟨4, _⟩ => -72 | _ => 0
    else 0

lemma deg_mi3 (a b c : ℕ) : deg (mi3 a b c) = a + b + c := by
  simp [deg, mi3, Fin.sum_univ_three]; omega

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
  have hstep : ∀ (a : MI 3) (i : Fin 3), deg a = 4 →
      times f g (a + unitMI i) = f 0 * g (a + unitMI i) +
        (a i + 1 : ℕ) * f (unitMI i) * g a +
        ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ i),
          (a j : ℝ) * f (unitMI j) * g (fun k => if k = j then (a + unitMI i) k - 1 else (a + unitMI i) k) := by
    intro a i ha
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
              · simp [hmi1, hcj, unitMI]
              · have hmi2 : (fun k => if k = j then c' k - 1 else c' k) + unitMI j = c' := by
                  funext k; by_cases hk : k = j <;> simp [unitMI, hk]; omega
                simp only [hmi1, hmi2, ↓reduceIte, Pi.add_apply, unitMI, Nat.cast_add, Nat.cast_one]
                ring
            · have hmi : (fun k => if k = j then (c' + unitMI p) k - 1 else (c' + unitMI p) k) =
                  (fun k => if k = j then c' k - 1 else c' k) + unitMI p := by
                funext k
                by_cases hkj : k = j
                · subst hkj; simp [unitMI, hjp]
                · by_cases hkp : k = p <;> simp [unitMI, hkj, hkp]
              simp [hjp, hmi, unitMI]
          simp_rw [hterm, Finset.sum_add_distrib]
          simp [Finset.sum_ite_eq']
          ring
        simpa [delta, zero_add] using hsum_eq
    exact absurd rfl (by intro _; exact True.intro) |> fun _ => by
      have hres := hrec 5 f g (a + unitMI i) (by rw [deg_step, ha]) (fun e he => hg e (by omega))
      rw [hres]
      have hsplit : ∑ j : Fin 3, ((a + unitMI i) j : ℝ) * f (unitMI j) *
            g (fun k => if k = j then (a + unitMI i) k - 1 else (a + unitMI i) k) =
          (a i + 1 : ℕ) * f (unitMI i) * g a +
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ i),
            (a j : ℝ) * f (unitMI j) * g (fun k => if k = j then (a + unitMI i) k - 1 else (a + unitMI i) k) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · have hmi : (fun k => if k = i then (a + unitMI i) k - 1 else (a + unitMI i) k) = a := by
            funext k; by_cases hk : k = i <;> simp [unitMI, hk]
          simp [hmi, unitMI]
        · refine Finset.sum_congr (by ext j; simp) fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [unitMI, hji]
      rw [hsplit]; ring
  have hex : ∃ i : Fin 3, 0 < b i := by
    by_contra hall; push Not at hall
    have hz : deg b = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
    omega
  obtain ⟨i, hi⟩ := hex
  let a : MI 3 := fun k => if k = i then b k - 1 else b k
  have hb_eq : b = a + unitMI i := by
    funext k; by_cases hk : k = i <;> simp [a, unitMI, hk]; omega
  have hda : deg a = 4 := by rw [hb_eq, deg_step] at hb; omega
  have hs := hstep a i hda
  rw [← hb_eq] at hs
  rw [hs]
  have hsplit : ∑ j : Fin 3, (b j : ℝ) * f (unitMI j) * g (fun k => if k = j then b k - 1 else b k) =
      (a i + 1 : ℕ) * f (unitMI i) * g a +
      ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ i),
        (a j : ℝ) * f (unitMI j) * g (fun k => if k = j then b k - 1 else b k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · have hbi : b i = a i + 1 := by simp [a]; omega
      rw [hbi]
    · refine Finset.sum_congr (by ext j; simp) fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [a, hji]
  rw [hsplit]; ring

lemma fit5_perturbed {w₅ : Maps 3 2} {z₅ z_base : Maps 3 6}
    (hLevel : Level U3D B3D z_base)
    (hw5 : Matches w₅ (initial 3 2) 3)
    (hz5 : Matches z₅ z_base 3)
    (hfit5 : Fit c32 w₅ z₅ gFlatJet3D 5) :
    Fit c32 (w₅ + dW3D) (z₅ + dZ3D) gFlatJet3D 5 := by
  have hflux0 (r : Fin 6) (k : Fin 3) : flux c32 w₅ z₅ r k 0 = U3D r k := by
    have hm := matches_input hw5 hz5 (c32 r) r k k
    have hfl : flux c32 w₅ z₅ r k 0 = flux c32 (initial 3 2) z_base r k 0 := by
      simp only [flux, times_zero, hm.1, hm.2.2.1]
    rw [hfl, flux_initial]
    have h1 := congrFun (congrFun hLevel.first r) k
    simpa [directions, gradient, delta] using h1
  have hflux1 (r : Fin 6) (k i : Fin 3) : flux c32 w₅ z₅ r k (unitMI i) = B3D (slotOf k i) r := by
    have hm := matches_input hw5 hz5 (c32 r) r i k
    have hfl : flux c32 w₅ z₅ r k (unitMI i) = flux c32 (initial 3 2) z_base r k (unitMI i) := by
      simp only [flux, order_one, times_zero, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    rw [hfl, flux_initial]
    have h2 := hLevel.second (slotOf k i) r
    have hpe := pair_eq k i
    simp only [directions, delta, second] at h2 ⊢
    rw [← h2, hpe, add_comm]
  have htop_eq : top (flux c32 w₅ z₅) = U3D := funext fun r => funext fun k => hflux0 r k
  have hmove_500 (k : Fin 3) :
      move (flux c32 w₅ z₅) dZ3D k (mi3 5 0 0) = if k = 2 then 0 else 720 := by
    unfold move
    have hterm (r : Fin 6) :
        times (flux c32 w₅ z₅ r k) (dZ3D r) (mi3 5 0 0) =
          U3D r k * dZ3D r (mi3 5 0 0) + 5 * B3D (slotOf k 0) r * dZ3D r (mi3 4 0 0) := by
      rw [times_deg_four_five (fun b hb => low_dZ3D r b hb) (mi3 5 0 0) (by rw [deg_mi3]),
        hflux0 r k, Fin.sum_univ_three]
      have hmi0 : (fun j : Fin 3 => if j = 0 then mi3 5 0 0 j - 1 else mi3 5 0 0 j) = mi3 4 0 0 := by
        funext j; fin_cases j <;> rfl
      simp only [mi3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero, hmi0, hflux1 r k 0]
      ring
    simp_rw [hterm]
    fin_cases k <;>
      simp [Fin.sum_univ_six, U3D, dZ3D, B3D, square_slot, l3D, v3D, Fin.sum_univ_three, mi3] <;>
      norm_num
  have hmove_410 (k : Fin 3) : move (flux c32 w₅ z₅) dZ3D k (mi3 4 1 0) = 0 := by
    unfold move
    have hterm (r : Fin 6) :
        times (flux c32 w₅ z₅ r k) (dZ3D r) (mi3 4 1 0) =
          U3D r k * dZ3D r (mi3 4 1 0) + B3D (slotOf k 1) r * dZ3D r (mi3 4 0 0) := by
      rw [times_deg_four_five (fun b hb => low_dZ3D r b hb) (mi3 4 1 0) (by rw [deg_mi3]),
        hflux0 r k, Fin.sum_univ_three]
      have hmi0 : (fun j : Fin 3 => if j = 0 then mi3 4 1 0 j - 1 else mi3 4 1 0 j) = mi3 3 1 0 := by
        funext j; fin_cases j <;> rfl
      have hmi1 : (fun j : Fin 3 => if j = 1 then mi3 4 1 0 j - 1 else mi3 4 1 0 j) = mi3 4 0 0 := by
        funext j; fin_cases j <;> rfl
      have hd310 : dZ3D r (mi3 3 1 0) = 0 := by
        apply low_dZ3D; rw [deg_mi3]; omega
      simp only [mi3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, hmi0, hmi1, hd310,
        mul_zero, zero_add, one_mul, hflux1 r k 1]
    simp_rw [hterm]
    fin_cases k <;>
      simp [Fin.sum_univ_six, U3D, dZ3D, B3D, square_slot, l3D, v3D, Fin.sum_univ_three, mi3] <;>
      norm_num
  have hmove_401 (k : Fin 3) : move (flux c32 w₅ z₅) dZ3D k (mi3 4 0 1) = 0 := by
    unfold move
    have hterm (r : Fin 6) :
        times (flux c32 w₅ z₅ r k) (dZ3D r) (mi3 4 0 1) = B3D (slotOf k 2) r * dZ3D r (mi3 4 0 0) := by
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
      have hd301 : dZ3D r (mi3 3 0 1) = 0 := by apply low_dZ3D; rw [deg_mi3]; omega
      simp only [mi3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, h401, mul_zero,
        hmi0, hmi2, hd301, zero_add, one_mul, hflux1 r k 2]
    simp_rw [hterm]
    fin_cases k <;>
      simp [Fin.sum_univ_six, U3D, dZ3D, B3D, square_slot, l3D, v3D, Fin.sum_univ_three, mi3] <;>
      norm_num
  have hmove_other (k : Fin 3) (e : MI 3) (he : deg e ≤ 5)
      (h1 : e ≠ mi3 5 0 0) (h2 : e ≠ mi3 4 1 0) (h3 : e ≠ mi3 4 0 1) :
      move (flux c32 w₅ z₅) dZ3D k e = 0 := by
    by_cases he4 : deg e ≤ 4
    · rw [move_low (flux c32 w₅ z₅) low_dZ3D k e he4, htop_eq]
      by_cases h400 : e = mi3 4 0 0
      · subst h400
        have hv : (fun r : Fin 6 => dZ3D r (mi3 4 0 0)) = (72 : ℝ) • v3D 0 := by
          funext r; fin_cases r <;> simp [dZ3D, v3D, mi3] <;> norm_num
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
      have hsub_ne : (fun m : Fin 3 => if m = j then e m - 1 else e m) ≠ mi3 4 0 0 := by
        intro heq
        have he0 := congrFun heq 0
        have he1 := congrFun heq 1
        have he2 := congrFun heq 2
        fin_cases j <;> simp [mi3] at he0 he1 he2
        · apply h1; funext m; fin_cases m <;> simp [mi3] <;> omega
        · apply h2; funext m; fin_cases m <;> simp [mi3] <;> omega
        · apply h3; funext m; fin_cases m <;> simp [mi3] <;> omega
      have hsub_deg : deg (fun m : Fin 3 => if m = j then e m - 1 else e m) ≤ 4 := by
        by_cases hej : e j = 0
        · have heq : (fun m : Fin 3 => if m = j then e m - 1 else e m) = e := by
            funext m; by_cases hm : m = j <;> simp [hm, hej]
          rw [heq]; omega
        · have : deg (fun m : Fin 3 => if m = j then e m - 1 else e m) + 1 = deg e := by
            simp only [deg, Fin.sum_univ_three]; fin_cases j <;> simp <;> omega
          omega
      by_cases hej : e j = 0
      · simp [hej]
      · have hd4 : deg (fun m : Fin 3 => if m = j then e m - 1 else e m) = 4 := by
          simp only [deg, Fin.sum_univ_three] at he5 ⊢; fin_cases j <;> simp at he5 ⊢ <;> omega
        have hne5 : (fun m : Fin 3 => if m = j then e m - 1 else e m) ≠ mi3 5 0 0 :=
          fun h => by rw [h, deg_mi3] at hd4; omega
        have hne41 : (fun m : Fin 3 => if m = j then e m - 1 else e m) ≠ mi3 4 1 0 :=
          fun h => by rw [h, deg_mi3] at hd4; omega
        simp [dZ3D, hsub_ne, hne5, hne41]
  intro t b hb
  rw [expansion c32 w₅ z₅ low_dW3D low_dZ3D (by omega : 3 ≤ 4) t b (by omega), hfit5 t b hb]
  by_cases hb400 : b = mi3 4 0 0
  · subst hb400
    have hadd0 : mi3 4 0 0 + unitMI (0 : Fin 3) = mi3 5 0 0 := by funext j; fin_cases j <;> rfl
    have hadd1 : mi3 4 0 0 + unitMI (1 : Fin 3) = mi3 4 1 0 := by funext j; fin_cases j <;> rfl
    have hadd2 : mi3 4 0 0 + unitMI (2 : Fin 3) = mi3 4 0 1 := by funext j; fin_cases j <;> rfl
    have hmv (k i : Fin 3) :
        move (flux c32 w₅ z₅) dZ3D k (mi3 4 0 0 + unitMI i) =
          if i = 0 ∧ k ≠ 2 then 720 else 0 := by
      fin_cases i
      · rw [hadd0, hmove_500 k]; fin_cases k <;> simp
      · rw [hadd1, hmove_410 k]; simp
      · rw [hadd2, hmove_401 k]; simp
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
      have hgr (r : Fin 6) : gram z₅ r t 0 = U3D r (repT t 0) * U3D r (repT t 1) := by
        simp only [gram, times_zero, delta, zero_add]
        rw [hz5 r (unitMI (repT t 0)) (by simp [deg, unitMI]),
          hz5 r (unitMI (repT t 1)) (by simp [deg, unitMI])]
        have h0 := congrFun (congrFun hLevel.first r) (repT t 0)
        have h1 := congrFun (congrFun hLevel.first r) (repT t 1)
        simpa [gradient, delta] using congrArg₂ (· * ·) h0 h1
      simp_rw [hrw, hgr]
      simp only [Fin.sum_univ_six, vectors, dW3D, ↓reduceIte, c32, conformalAssignment, coeff]
      norm_num; ring
    have hshp : shapeForm (flux c32 w₅ z₅) (vectors dZ3D (mi3 4 0 0)) t =
        720 * (l3D 0 (repT t 0) * l3D 0 (repT t 1)) := by
      unfold shapeForm
      have hdr (r : Fin 6) : drift (flux c32 w₅ z₅) r t 0 = 2 * B3D (slotOf (repT t 0) (repT t 1)) r := by
        unfold drift
        simp only [Pi.add_apply, delta, zero_add, hflux1, slot_comm (repT t 1) (repT t 0)]
        ring
      simp_rw [hdr]
      simp only [Fin.sum_univ_six, vectors, dZ3D, ↓reduceIte, B3D, square_slot, Fin.sum_univ_three,
        l3D, v3D]
      ring
    rw [hchg, hmv, hmv, hshp]
    set a := repT t 0
    set b' := repT t 1
    fin_cases a <;> fin_cases b' <;> simp [U3D, l3D] <;> norm_num
  · have hw0 : vectors dW3D b = 0 := by funext i; simp [vectors, dW3D, hb400]
    have hz0 : vectors dZ3D b = 0 := by
      funext r
      have h500 : b ≠ mi3 5 0 0 := fun h => by rw [h, deg_mi3] at hb; omega
      have h410 : b ≠ mi3 4 1 0 := fun h => by rw [h, deg_mi3] at hb; omega
      simp [vectors, dZ3D, hb400, h500, h410]
    have hchg0 : changeForm c32 w₅ z₅ (vectors dW3D b) t = 0 := by
      rw [hw0]; unfold changeForm; refine Finset.sum_eq_zero fun r _ => ?_; cases c32 r <;> simp [coeff]
    have hshp0 : shapeForm (flux c32 w₅ z₅) (vectors dZ3D b) t = 0 := by
      rw [hz0]; unfold shapeForm; simp
    have hmv0 (k i : Fin 3) : move (flux c32 w₅ z₅) dZ3D k (b + unitMI i) = 0 := by
      by_cases h500 : b + unitMI i = mi3 5 0 0
      · exfalso
        apply hb400
        funext j
        have hj := congrFun h500 j
        fin_cases i <;> fin_cases j <;> simp [unitMI, mi3] at hj ⊢ <;> omega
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

lemma smooth_univ_iff {n : ℕ} (f : (Set.univ : Set (Space n)) → ℝ) :
    Smooth (⟨0, Set.mem_univ _⟩ : (Set.univ : Set (Space n))) f ↔
      ContDiff ℝ ∞ (fun u : R n => f ⟨u, Set.mem_univ _⟩) := by
  let p0 : (Set.univ : Set (Space n)) := ⟨0, Set.mem_univ _⟩
  have hret (u : R n) : retract p0 u = ⟨u, Set.mem_univ _⟩ := by simp [retract]
  constructor
  · intro hf
    refine contDiff_iff_contDiffAt.mpr fun u => ?_
    have h1 := hf ⟨u, Set.mem_univ _⟩
    simpa only [hret] using h1
  · intro hf y
    simpa only [hret] using hf.contDiffAt (x := y.val)

lemma iterD_univ_eq_dList {n : ℕ} (f : (Set.univ : Set (Space n)) → ℝ) (l : List (Fin n)) (u : R n) :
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
    change (iteratedFDeriv ℝ m (fderiv ℝ f) x (fun j => basisVector (idx j.succ))) (basisVector (idx 0)) = _
    have hcomm_fn : (fun y => E_ev (iteratedFDeriv ℝ m f y)) =
        fun y => iteratedFDeriv ℝ m f y (fun j => basisVector (idx j.succ)) := rfl
    rw [hcomm_fn] at heq
    rw [heq, ContinuousLinearMap.comp_apply]
    change (iteratedFDeriv ℝ m (fderiv ℝ f) x (fun j => basisVector (idx j.succ))) (basisVector (idx 0)) =
      (fderiv ℝ (iteratedFDeriv ℝ m f) x (basisVector (idx 0))) (fun j => basisVector (idx j.succ))
    have h2 := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (x := x) (n := m)
      (m := Fin.cons (basisVector (idx 0)) (fun j => basisVector (idx j.succ)))
    have h3 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := f) (x := x) (n := m)
      (m := Fin.cons (basisVector (idx 0)) (fun j => basisVector (idx j.succ)))
    have hsym := iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := f) (x := x) (n := m)
    have hfin : (fun j : Fin (m + 1) => basisVector (idx j)) =
        Fin.cons (basisVector (idx 0)) (fun j => basisVector (idx j.succ)) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    have h4 : (fderiv ℝ (iteratedFDeriv ℝ m f) x (basisVector (idx 0))) (fun j => basisVector (idx j.succ)) =
        iteratedFDeriv ℝ (m + 1) f x (fun j => basisVector (idx j)) := by
      rw [← hstep]
      have h5 : iteratedFDeriv ℝ (m + 1) f x (fun j => basisVector (idx j)) =
          (iteratedFDeriv ℝ 1 (iteratedFDeriv ℝ m f) x ![basisVector (idx 0)])
            (fun j => basisVector (idx j.succ)) := by
        rw [iteratedFDeriv_one_apply]
        have h6 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := f) (x := x) (n := m)
          (m := fun j => basisVector (idx j))
        have h7 : ∀ (g : R n → ℝ), ContDiff ℝ ∞ g →
            ∀ (v : Fin (m + 1) → R n),
              (fderiv ℝ (iteratedFDeriv ℝ m g) x (v 0)) (Fin.tail v) =
                iteratedFDeriv ℝ (m + 1) g x v := by
          intro g hg v
          have h1' := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := g) (n := m)
          have h2' := iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := g) (n := m)
          have heq' := (congrFun h1' x).symm.trans (congrFun h2' x)
          have happ := congrArg (fun M => M v) heq'
          simpa [continuousMultilinearCurryRightEquiv', continuousMultilinearCurryLeftEquiv,
            iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_right] using happ
        exact (h7 f hf (fun j => basisVector (idx j))).symm
      rw [h5, iteratedFDeriv_one_apply]
    rw [h4, hstep]

lemma multilinear_eq_zero_of_basis {n m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => R n) ℝ)
    (h : ∀ idx : Fin m → Fin n, M (fun j => basisVector (idx j)) = 0) : M = 0 := by
  ext v
  have hexp : ∀ k : ℕ, k ≤ m → ∀ (w : Fin m → R n),
      (∀ j : Fin m, k ≤ j.val → ∃ i : Fin n, w j = basisVector i) → M w = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ w hw
      choose idx hidx using fun j => hw j (Nat.zero_le _)
      have hw_eq : w = fun j => basisVector (idx j) := funext hidx
      rw [hw_eq]
      exact h idx
    | succ k ih =>
      intro hk w hw
      let j₀ : Fin m := ⟨k, hk⟩
      have hv_eq : w j₀ = ∑ i : Fin n, (w j₀ i) • basisVector i := by
        funext l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVector]
        rw [Finset.sum_eq_single l]
        · simp
        · intro i _ hil; simp [Pi.single_eq_of_ne (Ne.symm hil)]
        · intro h'; exact absurd (Finset.mem_univ l) h'
      have hupd : w = Function.update w j₀ (∑ i : Fin n, (w j₀ i) • basisVector i) := by
        rw [← hv_eq, Function.update_eq_self]
      rw [hupd, M.map_sum_finset j₀]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [M.map_smul]
      have h0 : M (Function.update w j₀ (basisVector i)) = 0 := by
        apply ih (by omega)
        intro j hj
        by_cases hjj : j = j₀
        · subst hjj; exact ⟨i, by simp⟩
        · have hjgt : k + 1 ≤ j.val := by
            have : j.val ≠ k := fun h' => hjj (Fin.ext h')
            omega
          simpa [Function.update_of_ne hjj] using hw j hjgt
      rw [h0, mul_zero]
  exact hexp m le_rfl v (fun j hj => absurd hj (not_le_of_gt j.isLt))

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
    Fin.addCases (fun i => Wf i ⟨u, Set.mem_univ _⟩) (fun r => Zf r ⟨u, Set.mem_univ _⟩)
  have hX_sm : ContDiff ℝ ∞ X := by
    refine contDiff_pi.mpr fun idx => ?_
    refine Fin.addCases (fun i => ?_) (fun r => ?_) idx
    · exact (smooth_univ_iff (Wf i)).mp (hWf_sm i)
    · exact (smooth_univ_iff (Zf r)).mp (hZf_sm r)
  have hW_match (i : Fin 2) (b : MI 3) (hb : deg b ≤ M + 3) :
      lift p0 (Wf i) p0 b = W i b := by
    have hlt (j : Fin 3) : b j < M + 4 := by
      have := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    let bx : Box 3 (M + 4) := fun j => ⟨b j, hlt j⟩
    have hcb : coord bx = b := funext fun j => rfl
    rw [← hcb]; exact hWf_jet i bx
  have hV_match (r : Fin 6) (b : MI 3) (hb : deg b ≤ M + 3) :
      lift p0 (Zf r) p0 b = V r b := by
    have hlt (j : Fin 3) : b j < M + 4 := by
      have := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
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
    ((contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ _ i).comp herr_sm))
  apply multilinear_eq_zero_of_basis
  intro idx
  rw [iteratedFDeriv_basis_eq_dList hsm_ij l' idx 0]
  let w_list : List (Fin 3) := List.ofFn idx
  let b : MI 3 := order w_list
  have hdeg_b : deg b = l' := by
    have hord_deg : ∀ ls : List (Fin 3), deg (order ls) = ls.length := by
      intro ls; induction ls with
      | nil => simp [order, deg]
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
    unfold sqPhi metric wVal zDeriv
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpd (k : Fin 3) : partialD p0 k (Zf r) ⟨y, Set.mem_univ _⟩ = d1 k X y (Fin.natAdd 2 r) := by
      have h1 := iterD_univ_eq_dList (Zf r) [k] y
      change partialD p0 k (Zf r) ⟨y, Set.mem_univ _⟩ = d1 k (fun v => Zf r ⟨v, Set.mem_univ _⟩) y at h1
      rw [h1]
      exact (d1_eval_coord (hX_sm.differentiable (by simp) y) k (Fin.natAdd 2 r)).symm
    rw [hpd (repT t 0), hpd (repT t 1)]
    cases c32 r <;> simp [X, sq]
  have hmetric_sm : Smooth p0 (fun u : O => metric c32 p0 (fun a₀ v => Wf a₀ v ^ 2) Zf u t) := by
    have h1 : ContDiff ℝ ∞ (fun y : R 3 => metric c32 p0 (fun a₀ v => Wf a₀ v ^ 2) Zf ⟨y, Set.mem_univ _⟩ t) := by
      rw [← hsq_metric]
      exact (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ _ i).comp
        (contDiff_iff_contDiffAt.mpr fun y => ((sqOp c32).reg_phi (Reg.of_global hX_sm)).atPt))
    exact (smooth_univ_iff _).mpr h1
  have hdiff_dList :
      dList w_list (fun y : R 3 => normalMatrix U3D i j - sqPhi c32 X y i j) 0 =
        (if b = 0 then normalMatrix U3D i j else 0) -
          lift p0 (fun u : O => metric c32 p0 (fun a₀ v => Wf a₀ v ^ 2) Zf u t) p0 b := by
    have hsub_sm : Smooth p0 (fun u : O => normalMatrix U3D i j -
        metric c32 p0 (fun a₀ v => Wf a₀ v ^ 2) Zf u t) :=
      (smooth_const p0 (normalMatrix U3D i j)).sub hmetric_sm
    have h1 := iterD_univ_eq_dList (fun u : O => normalMatrix U3D i j -
      metric c32 p0 (fun a₀ v => Wf a₀ v ^ 2) Zf u t) w_list 0
    have hfn : (fun v : R 3 => normalMatrix U3D i j -
        metric c32 p0 (fun a₀ u => Wf a₀ u ^ 2) Zf ⟨v, Set.mem_univ _⟩ t) =
        fun y : R 3 => normalMatrix U3D i j - sqPhi c32 X y i j := by
      funext y; rw [← hsq_metric]
    rw [hfn] at h1
    rw [← h1, ← lift_word hsub_sm hO w_list p0]
    have hlin : ∀ ls : List (Fin 3), ∀ u : O,
        iterD p0 ls (fun u => normalMatrix U3D i j - metric c32 p0 (fun a₀ v => Wf a₀ v ^ 2) Zf u t) u =
          iterD p0 ls (fun _ => normalMatrix U3D i j) u -
            iterD p0 ls (fun u => metric c32 p0 (fun a₀ v => Wf a₀ v ^ 2) Zf u t) u := by
      intro ls
      induction ls with
      | nil => intro u; rfl
      | cons k rest ih_r =>
        intro u
        change partialD p0 k (iterD p0 rest _) u = _
        have hfn' : iterD p0 rest (fun u => normalMatrix U3D i j - metric c32 p0 (fun a₀ v => Wf a₀ v ^ 2) Zf u t) =
            fun u => iterD p0 rest (fun _ => normalMatrix U3D i j) u -
              iterD p0 rest (fun u => metric c32 p0 (fun a₀ v => Wf a₀ v ^ 2) Zf u t) u := funext ih_r
        rw [hfn', partialD_sub hO p0 k ((smooth_const p0 _).iter hO rest) (hmetric_sm.iter hO rest) u]
        rfl
    rw [lift_word hsub_sm hO w_list p0, hlin w_list p0, ← lift_word hmetric_sm hO w_list p0]
    congr 1
    cases w_list with
    | nil => simp [b, order, iterD]
    | cons k rest =>
      have hbne : order (k :: rest) ≠ 0 := by
        intro h0; have := congrFun h0 k; simp [order, unitMI] at this
      simp only [b, hbne, ↓reduceIte]
      have hconst0 : ∀ (r' : List (Fin 3)) (k' : Fin 3) (u : O),
          iterD p0 (k' :: r') (fun _ : O => normalMatrix U3D i j) u = 0 := by
        intro r'
        induction r' with
        | nil => intro k' u; exact partialD_const p0 k' _ u
        | cons a rest' ih' =>
          intro k' u
          change partialD p0 k' (iterD p0 (a :: rest') (fun _ => normalMatrix U3D i j)) u = 0
          have hz : iterD p0 (a :: rest') (fun _ : O => normalMatrix U3D i j) = fun _ => 0 := funext (ih' a)
          rw [hz]; exact partialD_const p0 k' 0 u
      exact hconst0 rest k p0
  rw [hdiff_dList]
  have hlt_b (j' : Fin 3) : b j' < M + 1 := by
    have := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j')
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
  simp only [gFlatJet3D, normalMatrix, Matrix.of_apply, t]
  split_ifs <;> ring

end JetRealizationBridge

section ThreeDimNonvanishing

def L0Const3D : Matrix (Fin 6) (Fin 5) ℝ :=
  ![![1, 4, -20, 0, -16],
    ![0, 0, -20, 0, 0],
    ![0, 0, 0, 0, -16],
    ![4, 1, -20, -80, 0],
    ![0, 0, 0, -80, 0],
    ![1, 1, 0, -80, -16]]

def EConst3D : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-153600, 153600, -307200],
    ![153600, -153600, -307200],
    ![-307200, -307200, 768000]]

lemma base2jet_vals {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X)
    (hw0 : ∀ ν : Fin 2, X 0 (wtIdx3 ν) = 1)
    (hw1 : ∀ ν : Fin 2, ∀ i : Fin 3, d1 i X 0 (wtIdx3 ν) = 0)
    (hz1 : ∀ r : Fin 6, ∀ i : Fin 3, d1 i X 0 (Fin.natAdd 2 r) = U3D r i)
    (hz2 : ∀ r : Fin 6, ∀ i j : Fin 3, d2 i j X 0 (Fin.natAdd 2 r) = B3D (slotOf i j) r) :
    detG1_at2 (jet 2 X 0) = 4 ∧
    L0_3D (jet 2 X 0) = L0Const3D ∧
    e3D 0 (jet 2 X 0) = -76800 ∧
    E3D (jet 2 X 0) = EConst3D ∧
    detE3D (jet 2 X 0) = 57982058496000000 ∧
    Q_om3D (jet 3 X 0) = 231928233984000000 := by
  have hg0 : g3D 0 (jet 1 X 0) = ![![1, 0, 0], ![0, 4, 0], ![0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g3D, jet0_1_apply, jet1_1_apply, hw0, potIdx3, hz1, U3D, Fin.sum_univ_three] <;> norm_num
  have hg1 : g3D 1 (jet 1 X 0) = ![![4, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g3D, jet0_1_apply, jet1_1_apply, hw0, potIdx3, hz1, U3D, Fin.sum_univ_three] <;> norm_num
  have hdg (ν : Fin 2) (m i j : Fin 3) :
      dg3D ν m i j (jet 2 X 0) =
        ∑ k : Fin 3, (B3D (slotOf m i) ⟨ν.val * 3 + k.val, by have := ν.isLt; have := k.isLt; omega⟩ *
            U3D ⟨ν.val * 3 + k.val, by have := ν.isLt; have := k.isLt; omega⟩ j +
          U3D ⟨ν.val * 3 + k.val, by have := ν.isLt; have := k.isLt; omega⟩ i *
            B3D (slotOf m j) ⟨ν.val * 3 + k.val, by have := ν.isLt; have := k.isLt; omega⟩) := by
    unfold dg3D
    rw [← totalDeriv_apply m (contDiff_g3D_entry ν i j) hX.contDiffAt]
    have hfn : (fun y => g3D ν (jet 1 X y) i j) =
        fun y => (X y (wtIdx3 ν) * X y (wtIdx3 ν)) *
          ∑ k : Fin 3, d1 i X y (potIdx3 ν k) * d1 j X y (potIdx3 ν k) := by
      funext y; simp [g3D, jet0_1_apply, jet1_1_apply, sq]
    rw [hfn]
    have hw_d : DifferentiableAt ℝ (fun y => X y (wtIdx3 ν)) 0 :=
      (reg_coord (Reg.of_global hX) (wtIdx3 ν)).atPt.differentiableAt (by simp)
    have hzi_d (k : Fin 3) : DifferentiableAt ℝ (fun y => d1 i X y (potIdx3 ν k)) 0 :=
      (reg_coord (reg_d1 (Reg.of_global hX) i) (potIdx3 ν k)).atPt.differentiableAt (by simp)
    have hzj_d (k : Fin 3) : DifferentiableAt ℝ (fun y => d1 j X y (potIdx3 ν k)) 0 :=
      (reg_coord (reg_d1 (Reg.of_global hX) j) (potIdx3 ν k)).atPt.differentiableAt (by simp)
    rw [d1_fun_mul (hw_d.mul hw_d) (DifferentiableAt.fun_sum fun k _ => (hzi_d k).mul (hzj_d k)) m,
      d1_fun_mul hw_d hw_d m, d1_sum (fun k => (hzi_d k).mul (hzj_d k)) m,
      d1_eval_coord (hX.differentiable (by simp) 0) m (wtIdx3 ν), hw0 ν, hw1 ν m]
    simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [d1_fun_mul (hzi_d k) (hzj_d k) m,
      d1_eval_coord ((reg_d1 (Reg.of_global hX) i).atPt.differentiableAt (by simp)) m (potIdx3 ν k),
      d1_eval_coord ((reg_d1 (Reg.of_global hX) j).atPt.differentiableAt (by simp)) m (potIdx3 ν k)]
    unfold potIdx3
    rw [hz1, hz1, hz2, hz2]
  have hdetg1 : detG1_at2 (jet 2 X 0) = 4 := by
    unfold detG1_at2 g3D_at2; rw [truncate_jet, hg1, Matrix.det_fin_three]; norm_num
  have hadjg1 : adjG1_at2 (jet 2 X 0) = ![![1, 0, 0], ![0, 4, 0], ![0, 0, 4]] := by
    unfold adjG1_at2 g3D_at2; rw [truncate_jet, hg1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three] <;> norm_num
  have hL0 : L0_3D (jet 2 X 0) = L0Const3D := by
    ext s col
    fin_cases s <;> fin_cases col <;>
      simp [L0_3D, L0Const3D, g3D_at2, truncate_jet, hg0, hg1, hdetg1, hadjg1, gam2_3D, hdg,
        pair6, B3D, square_slot, l3D, v3D, U3D, Fin.sum_univ_three] <;> norm_num
  have he_vals :
      e3D 0 (jet 2 X 0) = -76800 ∧ e3D 1 (jet 2 X 0) = 153600 ∧ e3D 2 (jet 2 X 0) = -307200 ∧
      e3D 3 (jet 2 X 0) = -76800 ∧ e3D 4 (jet 2 X 0) = -307200 ∧ e3D 5 (jet 2 X 0) = 384000 := by
    unfold e3D
    rw [hL0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [Matrix.det_succ_row_zero, Matrix.det_fin_three, Matrix.det_fin_two,
        Fin.sum_univ_five, Fin.sum_univ_four, L0Const3D, Fin.succAbove]; norm_num)
  have hE : E3D (jet 2 X 0) = EConst3D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E3D, EConst3D, he_vals] <;> norm_num
  have hdetE : detE3D (jet 2 X 0) = 57982058496000000 := by
    unfold detE3D; rw [hE, Matrix.det_fin_three]; simp [EConst3D]; norm_num
  have hQom : Q_om3D (jet 3 X 0) = 231928233984000000 := by
    unfold Q_om3D; rw [truncate_jet, hdetg1, hdetE]; norm_num
  exact ⟨hdetg1, hL0, he_vals.1, hE, hdetE, hQom⟩

lemma fderiv_const_along {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : E →L[ℝ] F} {f : F → G} {z₀ v : E} (hf : DifferentiableAt ℝ f (T z₀)) (hv : T v = 0) :
    fderiv ℝ (f ∘ T) z₀ v = 0 := by
  have h1 : HasFDerivAt (f ∘ T) ((fderiv ℝ f (T z₀)).comp T) z₀ := hf.hasFDerivAt.comp z₀ T.hasFDerivAt
  rw [h1.fderiv, ContinuousLinearMap.comp_apply, hv, map_zero]

lemma fderiv_totalDeriv_high {k : ℕ} (l : Fin 3) {F : Tower 3 k (R 8) → ℝ} (hF : ContDiff ℝ ∞ F)
    {z₀ v : Tower 3 (k + 1) (R 8)} (hv : truncateTower (Nat.le_succ k) v = 0) :
    fderiv ℝ (totalDeriv l F) z₀ v =
      fderiv ℝ F (truncateTower (Nat.le_succ k) z₀) (rate 3 k (R 8) (basisVector l) v) := by
  let T := truncateTower (n := 3) (F := R 8) (Nat.le_succ k)
  let R := rate 3 k (R 8) (basisVector l)
  have h1 : HasFDerivAt (fun z => fderiv ℝ F (T z))
      ((fderiv ℝ (fderiv ℝ F) (T z₀)).comp T) z₀ :=
    ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (T z₀)).hasFDerivAt.comp z₀ T.hasFDerivAt
  have h2 : HasFDerivAt R R z₀ := R.hasFDerivAt
  have h3 := h1.clm_apply h2
  change fderiv ℝ (fun z => fderiv ℝ F (T z) (R z)) z₀ v = _
  rw [h3.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hv, map_zero, ContinuousLinearMap.zero_apply, add_zero]

lemma rate_jet_diff {k : ℕ} {X₀ X₁ : R 3 → R 8} (hX₀ : ContDiff ℝ ∞ X₀) (hX₁ : ContDiff ℝ ∞ X₁)
    (l : Fin 3) :
    rate 3 k (R 8) (basisVector l) (jet (k + 1) X₁ 0) -
      rate 3 k (R 8) (basisVector l) (jet (k + 1) X₀ 0) =
      rate 3 k (R 8) (basisVector l) (jet (k + 1) (X₁ - X₀) 0) := by
  rw [← map_sub]
  congr 1
  have hsub : jet (k + 1) (X₁ - X₀) 0 = jet (k + 1) X₁ 0 - jet (k + 1) X₀ 0 := by
    funext m
    exact iteratedFDeriv_sub_apply (hX₁.contDiffAt.of_le (by simp)) (hX₀.contDiffAt.of_le (by simp))
  exact hsub.symm

lemma pert_nc_jump {X₀ X₁ : R 3 → R 8} (hX₀ : ContDiff ℝ ∞ X₀) (hX₁ : ContDiff ℝ ∞ X₁)
    (hw0 : ∀ ν : Fin 2, X₀ 0 (wtIdx3 ν) = 1)
    (hw1 : ∀ ν : Fin 2, ∀ i : Fin 3, d1 i X₀ 0 (wtIdx3 ν) = 0)
    (hz1 : ∀ r : Fin 6, ∀ i : Fin 3, d1 i X₀ 0 (Fin.natAdd 2 r) = U3D r i)
    (hz2 : ∀ r : Fin 6, ∀ i j : Fin 3, d2 i j X₀ 0 (Fin.natAdd 2 r) = B3D (slotOf i j) r)
    (hjet3 : jet 3 X₁ 0 = jet 3 X₀ 0)
    (h4 : ∀ idx : Fin 4 → Fin 3, ∀ c : Fin 8,
      iteratedFDeriv ℝ 4 (X₁ - X₀) 0 (fun j => basisVector (idx j)) c =
        if (∀ j : Fin 4, idx j = 0) then
          match c with
          | ⟨0, _⟩ => 120 | ⟨1, _⟩ => -120 | ⟨2, _⟩ => 144 | ⟨5, _⟩ => -72 | _ => 0
        else 0) :
    N_c3D (jet 4 X₁ 0) - N_c3D (jet 4 X₀ 0) = 1089261790808475313373184000000000000 := by
  obtain ⟨hdetg1, hL0, he0, hE, hdetE, hQom⟩ := base2jet_vals hX₀ hw0 hw1 hz1 hz2
  have hjet2 : jet 2 X₁ 0 = jet 2 X₀ 0 := by
    have := congrArg (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 3)) hjet3
    simpa [truncate_jet] using this
  let Δ4 : Tower 3 4 (R 8) := jet 4 (X₁ - X₀) 0
  have hΔ4_3 : truncateTower (by omega : 3 ≤ 4) Δ4 = 0 := by
    rw [truncate_jet]
    funext m
    have h1 := congrFun hjet3 m
    change iteratedFDeriv ℝ m.val (X₁ - X₀) 0 = 0
    rw [iteratedFDeriv_sub_apply (hX₁.contDiffAt.of_le (by simp)) (hX₀.contDiffAt.of_le (by simp))]
    exact sub_eq_zero.mpr h1
  let v3 (l : Fin 3) : Tower 3 3 (R 8) := rate 3 3 (R 8) (basisVector l) Δ4
  have hv3_2 (l : Fin 3) : truncateTower (by omega : 2 ≤ 3) (v3 l) = 0 := by
    funext m
    change (layerRate 3 ⟨m.val, by omega⟩ Δ4 (basisVector l)) = 0
    have hzero : Δ4 ⟨m.val + 1, by omega⟩ = 0 := by
      have := congrFun hΔ4_3 ⟨m.val + 1, by omega⟩
      exact this
    ext w
    simp [layerRate, hzero]
  let u2 (l i : Fin 3) : Tower 3 2 (R 8) := rate 3 2 (R 8) (basisVector i) (v3 l)
  have hu2_1 (l i : Fin 3) : truncateTower (by omega : 1 ≤ 2) (u2 l i) = 0 := by
    funext m
    have hzero : (v3 l) ⟨m.val + 1, by omega⟩ = 0 := by
      have := congrFun (hv3_2 l) ⟨m.val + 1, by omega⟩
      exact this
    ext w
    simp [u2, rate, layerRate, hzero]
  let w1 (l i m : Fin 3) : Tower 3 1 (R 8) := rate 3 1 (R 8) (basisVector m) (u2 l i)
  have hw1_0 (l i m : Fin 3) (idx : Fin 8) : jet0_1 (w1 l i m) idx = 0 := by
    have hzero : (u2 l i) ⟨1, by omega⟩ = 0 := by
      have := congrFun (hu2_1 l i) ⟨1, by omega⟩
      exact this
    simp [jet0_1, w1, rate, layerRate, hzero]
  have hw1_1 (l i m p : Fin 3) (idx : Fin 8) :
      jet1_1 (w1 l i m) p idx =
        if l = 0 ∧ i = 0 ∧ m = 0 ∧ p = 0 then
          match idx with
          | ⟨0, _⟩ => 120 | ⟨1, _⟩ => -120 | ⟨2, _⟩ => 144 | ⟨5, _⟩ => -72 | _ => 0
        else 0 := by
    have hval : jet1_1 (w1 l i m) p idx =
        iteratedFDeriv ℝ 4 (X₁ - X₀) 0 ![basisVector l, basisVector i, basisVector m, basisVector p] idx := by
      rfl
    rw [hval]
    have hcond : (∀ j : Fin 4, (![l, i, m, p] : Fin 4 → Fin 3) j = 0) ↔ l = 0 ∧ i = 0 ∧ m = 0 ∧ p = 0 := by
      simp [Fin.forall_fin_four]
    have hfn : (fun j : Fin 4 => basisVector ((![l, i, m, p] : Fin 4 → Fin 3) j)) =
        ![basisVector l, basisVector i, basisVector m, basisVector p] := by
      funext j; fin_cases j <;> rfl
    rw [← hfn, h4 ![l, i, m, p] idx, hcond]
  have htd_diff {F : Tower 3 3 (R 8) → ℝ} (hF : ContDiff ℝ ∞ F) (l : Fin 3) :
      totalDeriv l F (jet 4 X₁ 0) - totalDeriv l F (jet 4 X₀ 0) =
        fderiv ℝ F (jet 3 X₀ 0) (v3 l) := by
    unfold totalDeriv
    simp only [truncate_jet, hjet3]
    rw [← map_sub, rate_jet_diff hX₀ hX₁ l]
  have hdQ (l : Fin 3) : totalDeriv l Q_om3D (jet 4 X₁ 0) = totalDeriv l Q_om3D (jet 4 X₀ 0) := by
    apply sub_eq_zero.mp
    rw [htd_diff contDiff_Q_om3D l]
    have hcomp : Q_om3D = (fun z2 => detG1_at2 z2 * detE3D z2) ∘
        truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 3) := rfl
    rw [hcomp]
    exact fderiv_const_along ((contDiff_detG1_at2.mul contDiff_detE3D).differentiable (by simp) _) (hv3_2 l)
  have hdg_deriv (ν : Fin 2) (l i m p q : Fin 3) :
      fderiv ℝ (dg3D ν m p q) (jet 2 X₀ 0) (u2 l i) =
        if l = 0 ∧ i = 0 ∧ m = 0 ∧ p = 0 ∧ q = 0 then
          match ν with | ⟨0, _⟩ => 288 | ⟨1, _⟩ => -288
        else 0 := by
    unfold dg3D
    rw [fderiv_totalDeriv_high m (contDiff_g3D_entry ν p q) (hu2_1 l i)]
    change fderiv ℝ (fun z => g3D ν z p q) (jet 1 X₀ 0) (w1 l i m) = _
    have hg_fderiv : HasFDerivAt (fun z : Tower 3 1 (R 8) => g3D ν z p q)
        (∑ k : Fin 3,
          ((X₀ 0 (wtIdx3 ν) ^ 2 * d1 q X₀ 0 (potIdx3 ν k)) •
              fderiv ℝ (fun z : Tower 3 1 (R 8) => jet1_1 z p (potIdx3 ν k)) (jet 1 X₀ 0) +
           (X₀ 0 (wtIdx3 ν) ^ 2 * d1 p X₀ 0 (potIdx3 ν k)) •
              fderiv ℝ (fun z : Tower 3 1 (R 8) => jet1_1 z q (potIdx3 ν k)) (jet 1 X₀ 0)) +
          (2 * X₀ 0 (wtIdx3 ν) * ∑ k : Fin 3, d1 p X₀ 0 (potIdx3 ν k) * d1 q X₀ 0 (potIdx3 ν k)) •
            fderiv ℝ (fun z : Tower 3 1 (R 8) => jet0_1 z (wtIdx3 ν)) (jet 1 X₀ 0))
        (jet 1 X₀ 0) := by
      have h0 : HasFDerivAt (fun z : Tower 3 1 (R 8) => jet0_1 z (wtIdx3 ν))
          (fderiv ℝ (fun z => jet0_1 z (wtIdx3 ν)) (jet 1 X₀ 0)) (jet 1 X₀ 0) :=
        ((contDiff_jet0_1 (wtIdx3 ν)).differentiable (by simp) _).hasFDerivAt
      have hsq : HasFDerivAt (fun z : Tower 3 1 (R 8) => jet0_1 z (wtIdx3 ν) ^ 2)
          ((2 * jet0_1 (jet 1 X₀ 0) (wtIdx3 ν)) • fderiv ℝ (fun z => jet0_1 z (wtIdx3 ν)) (jet 1 X₀ 0))
          (jet 1 X₀ 0) := by
        simpa [pow_one, mul_comm, mul_assoc] using h0.pow 2
      have hsum : HasFDerivAt
          (fun z : Tower 3 1 (R 8) => ∑ k : Fin 3, jet1_1 z p (potIdx3 ν k) * jet1_1 z q (potIdx3 ν k))
          (∑ k : Fin 3,
            (jet1_1 (jet 1 X₀ 0) p (potIdx3 ν k) • fderiv ℝ (fun z => jet1_1 z q (potIdx3 ν k)) (jet 1 X₀ 0) +
             jet1_1 (jet 1 X₀ 0) q (potIdx3 ν k) • fderiv ℝ (fun z => jet1_1 z p (potIdx3 ν k)) (jet 1 X₀ 0)))
          (jet 1 X₀ 0) := by
        refine HasFDerivAt.fun_sum fun k _ => ?_
        have hp' := ((contDiff_jet1_1 p (potIdx3 ν k)).differentiable (by simp) (jet 1 X₀ 0)).hasFDerivAt
        have hq' := ((contDiff_jet1_1 q (potIdx3 ν k)).differentiable (by simp) (jet 1 X₀ 0)).hasFDerivAt
        exact hp'.mul hq'
      have hmul := hsq.mul hsum
      convert hmul using 1
      ext v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply, jet0_1_apply, jet1_1_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_add_distrib]
      ring
    rw [hg_fderiv.fderiv]
    have hl0 : fderiv ℝ (fun z : Tower 3 1 (R 8) => jet0_1 z (wtIdx3 ν)) (jet 1 X₀ 0) (w1 l i m) = 0 := by
      let L0 : Tower 3 1 (R 8) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (wtIdx3 ν)).comp
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => R 3) (R 8) 0).comp
            (ContinuousLinearMap.proj ⟨0, by omega⟩))
      have hfeq : (fun z : Tower 3 1 (R 8) => jet0_1 z (wtIdx3 ν)) = L0 := rfl
      rw [hfeq, L0.fderiv]
      exact hw1_0 l i m (wtIdx3 ν)
    have hl1 (a : Fin 3) (idx : Fin 8) :
        fderiv ℝ (fun z : Tower 3 1 (R 8) => jet1_1 z a idx) (jet 1 X₀ 0) (w1 l i m) =
          jet1_1 (w1 l i m) a idx := by
      let L1 : Tower 3 1 (R 8) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj idx).comp
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => R 3) (R 8) ![basisVector a]).comp
            (ContinuousLinearMap.proj ⟨1, by omega⟩))
      have hfeq : (fun z : Tower 3 1 (R 8) => jet1_1 z a idx) = L1 := rfl
      rw [hfeq, L1.fderiv]; rfl
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, smul_eq_mul, hl0, hl1, mul_zero, add_zero, hw0 ν, one_pow,
      one_mul, potIdx3, hz1]
    fin_cases ν <;> fin_cases l <;> fin_cases i <;> fin_cases m <;> fin_cases p <;> fin_cases q <;>
      simp [Fin.sum_univ_three, U3D, hw1_1] <;> norm_num
  have hgam_deriv (ν : Fin 2) (l i p q m : Fin 3) :
      fderiv ℝ (gam2_3D ν p q m) (jet 2 X₀ 0) (u2 l i) =
        if l = 0 ∧ i = 0 ∧ p = 0 ∧ q = 0 ∧ m = 0 then
          match ν with | ⟨0, _⟩ => 288 | ⟨1, _⟩ => -288
        else 0 := by
    unfold gam2_3D
    have h1 := ((contDiff_dg3D ν p q m).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt
    have h2 := ((contDiff_dg3D ν q p m).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt
    have h3 := ((contDiff_dg3D ν m p q).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt
    rw [((h1.add h2).sub h3).fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, hdg_deriv]
    fin_cases ν <;> fin_cases l <;> fin_cases i <;> fin_cases p <;> fin_cases q <;> fin_cases m <;>
      simp <;> norm_num
  have hL0_deriv (l i : Fin 3) (s : Fin 6) (col : Fin 5) :
      fderiv ℝ (fun z => L0_3D z s col) (jet 2 X₀ 0) (u2 l i) =
        if l = 0 ∧ i = 0 ∧ s = 0 ∧ col = 2 then -1440 else 0 := by
    have hg_zero (ν : Fin 2) (a b : Fin 3) :
        fderiv ℝ (fun z => g3D_at2 ν z a b) (jet 2 X₀ 0) (u2 l i) = 0 :=
      fderiv_const_along ((contDiff_g3D_entry ν a b).differentiable (by simp) _) (hu2_1 l i)
    have hdet_zero : fderiv ℝ detG1_at2 (jet 2 X₀ 0) (u2 l i) = 0 :=
      fderiv_const_along ((contDiff_det_matrix (contDiff_g3D_entry 1)).differentiable (by simp) _) (hu2_1 l i)
    have hadj_zero (a b : Fin 3) : fderiv ℝ (fun z => adjG1_at2 z a b) (jet 2 X₀ 0) (u2 l i) = 0 :=
      fderiv_const_along ((contDiff_adjugate_entry (contDiff_g3D_entry 1) a b).differentiable (by simp) _) (hu2_1 l i)
    have hcol_m (m : Fin 3) :
        fderiv ℝ (fun z =>
          (∑ a : Fin 3, ∑ b : Fin 3, gam2_3D 1 (pair6 s).1 (pair6 s).2 a z * adjG1_at2 z a b *
            g3D_at2 0 z b m) - detG1_at2 z * gam2_3D 0 (pair6 s).1 (pair6 s).2 m z)
          (jet 2 X₀ 0) (u2 l i) =
        (∑ a : Fin 3, ∑ b : Fin 3,
          fderiv ℝ (gam2_3D 1 (pair6 s).1 (pair6 s).2 a) (jet 2 X₀ 0) (u2 l i) *
            adjG1_at2 (jet 2 X₀ 0) a b * g3D_at2 0 (jet 2 X₀ 0) b m) -
          detG1_at2 (jet 2 X₀ 0) * fderiv ℝ (gam2_3D 0 (pair6 s).1 (pair6 s).2 m) (jet 2 X₀ 0) (u2 l i) := by
      have ht1 : HasFDerivAt (fun z => ∑ a : Fin 3, ∑ b : Fin 3,
            gam2_3D 1 (pair6 s).1 (pair6 s).2 a z * adjG1_at2 z a b * g3D_at2 0 z b m)
          (∑ a : Fin 3, ∑ b : Fin 3,
            ((gam2_3D 1 (pair6 s).1 (pair6 s).2 a (jet 2 X₀ 0) * adjG1_at2 (jet 2 X₀ 0) a b) •
                fderiv ℝ (fun z => g3D_at2 0 z b m) (jet 2 X₀ 0) +
              g3D_at2 0 (jet 2 X₀ 0) b m •
                (gam2_3D 1 (pair6 s).1 (pair6 s).2 a (jet 2 X₀ 0) •
                    fderiv ℝ (fun z => adjG1_at2 z a b) (jet 2 X₀ 0) +
                  adjG1_at2 (jet 2 X₀ 0) a b •
                    fderiv ℝ (gam2_3D 1 (pair6 s).1 (pair6 s).2 a) (jet 2 X₀ 0))))
          (jet 2 X₀ 0) := by
        refine HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => ?_
        have ha := ((contDiff_gam2_3D 1 (pair6 s).1 (pair6 s).2 a).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt
        have hb := ((contDiff_adjG1_at2 a b).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt
        have hc := ((contDiff_g3D_at2 0 b m).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt
        exact (ha.mul hb).mul hc
      have ht2 : HasFDerivAt (fun z => detG1_at2 z * gam2_3D 0 (pair6 s).1 (pair6 s).2 m z)
          (detG1_at2 (jet 2 X₀ 0) • fderiv ℝ (gam2_3D 0 (pair6 s).1 (pair6 s).2 m) (jet 2 X₀ 0) +
            gam2_3D 0 (pair6 s).1 (pair6 s).2 m (jet 2 X₀ 0) • fderiv ℝ detG1_at2 (jet 2 X₀ 0))
          (jet 2 X₀ 0) :=
        (contDiff_detG1_at2.differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt.mul
          ((contDiff_gam2_3D 0 (pair6 s).1 (pair6 s).2 m).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt
      rw [(ht1.sub ht2).fderiv]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        hg_zero, hadj_zero, hdet_zero, mul_zero, zero_add, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hg0_0 : g3D_at2 0 (jet 2 X₀ 0) = ![![1, 0, 0], ![0, 4, 0], ![0, 0, 1]] := by
      unfold g3D_at2; rw [truncate_jet]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [g3D, jet0_1_apply, jet1_1_apply, hw0, potIdx3, hz1, U3D, Fin.sum_univ_three] <;> norm_num
    have hadj1_0 : adjG1_at2 (jet 2 X₀ 0) = ![![1, 0, 0], ![0, 4, 0], ![0, 0, 4]] := by
      have hg1 : g3D 1 (jet 1 X₀ 0) = ![![4, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [g3D, jet0_1_apply, jet1_1_apply, hw0, potIdx3, hz1, U3D, Fin.sum_univ_three] <;> norm_num
      unfold adjG1_at2 g3D_at2; rw [truncate_jet, hg1]
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.adjugate_fin_three] <;> norm_num
    fin_cases col
    · exact (hg_zero 0 (pair6 s).1 (pair6 s).2).trans (by simp)
    · exact (hg_zero 1 (pair6 s).1 (pair6 s).2).trans (by simp)
    · change fderiv ℝ (fun z => (∑ a : Fin 3, ∑ b : Fin 3,
          gam2_3D 1 (pair6 s).1 (pair6 s).2 a z * adjG1_at2 z a b * g3D_at2 0 z b 0) -
        detG1_at2 z * gam2_3D 0 (pair6 s).1 (pair6 s).2 0 z) (jet 2 X₀ 0) (u2 l i) = _
      rw [hcol_m 0, hdetg1, hg0_0, hadj1_0]
      simp_rw [hgam_deriv]
      fin_cases l <;> fin_cases i <;> fin_cases s <;> simp [pair6, Fin.sum_univ_three] <;> norm_num
    · change fderiv ℝ (fun z => (∑ a : Fin 3, ∑ b : Fin 3,
          gam2_3D 1 (pair6 s).1 (pair6 s).2 a z * adjG1_at2 z a b * g3D_at2 0 z b 1) -
        detG1_at2 z * gam2_3D 0 (pair6 s).1 (pair6 s).2 1 z) (jet 2 X₀ 0) (u2 l i) = _
      rw [hcol_m 1, hdetg1, hg0_0, hadj1_0]
      simp_rw [hgam_deriv]
      fin_cases l <;> fin_cases i <;> fin_cases s <;> simp [pair6, Fin.sum_univ_three] <;> norm_num
    · change fderiv ℝ (fun z => (∑ a : Fin 3, ∑ b : Fin 3,
          gam2_3D 1 (pair6 s).1 (pair6 s).2 a z * adjG1_at2 z a b * g3D_at2 0 z b 2) -
        detG1_at2 z * gam2_3D 0 (pair6 s).1 (pair6 s).2 2 z) (jet 2 X₀ 0) (u2 l i) = _
      rw [hcol_m 2, hdetg1, hg0_0, hadj1_0]
      simp_rw [hgam_deriv]
      fin_cases l <;> fin_cases i <;> fin_cases s <;> simp [pair6, Fin.sum_univ_three] <;> norm_num
  have hdet_zero_deriv {m : ℕ} {M : Tower 3 2 (R 8) → Matrix (Fin m) (Fin m) ℝ}
      (hM : ∀ a b, ContDiff ℝ ∞ (fun z => M z a b)) {v : Tower 3 2 (R 8)}
      (hz : ∀ a b, fderiv ℝ (fun z => M z a b) (jet 2 X₀ 0) v = 0) :
      fderiv ℝ (fun z => (M z).det) (jet 2 X₀ 0) v = 0 := by
    have heq : (fun z => (M z).det) =
        fun z => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin m, M z (σ j) j := by
      funext z; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    have hsum : HasFDerivAt
        (fun z => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin m, M z (σ j) j)
        (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) •
          ∑ j : Fin m, (∏ k ∈ Finset.univ.erase j, M (jet 2 X₀ 0) (σ k) k) •
            fderiv ℝ (fun z => M z (σ j) j) (jet 2 X₀ 0))
        (jet 2 X₀ 0) := by
      refine HasFDerivAt.fun_sum fun σ _ => HasFDerivAt.const_mul _ ?_
      exact HasFDerivAt.finset_prod fun j _ => ((hM (σ j) j).differentiable (by simp) _).hasFDerivAt
    rw [hsum.fderiv]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hz,
      mul_zero, Finset.sum_const_zero]
  have he3D_deriv (l i : Fin 3) (s : Fin 6) :
      fderiv ℝ (e3D s) (jet 2 X₀ 0) (u2 l i) =
        if l = 0 ∧ i = 0 ∧ s = 1 then 5529600 else 0 := by
    unfold e3D
    have hsc : fderiv ℝ (fun z => (-1 : ℝ) ^ s.val * ((L0_3D z).submatrix s.succAbove id).det)
        (jet 2 X₀ 0) (u2 l i) =
        (-1 : ℝ) ^ s.val * fderiv ℝ (fun z => ((L0_3D z).submatrix s.succAbove id).det)
          (jet 2 X₀ 0) (u2 l i) := by
      have hd := (contDiff_det_matrix fun r c => contDiff_L0_3D (s.succAbove r) c).differentiable (by simp) (jet 2 X₀ 0)
      rw [(hd.hasFDerivAt.const_mul _).fderiv]; simp [smul_eq_mul]
    rw [hsc]
    cases s using Fin.cases with
    | zero =>
      have h0 : fderiv ℝ (fun z => ((L0_3D z).submatrix (0 : Fin 6).succAbove id).det)
          (jet 2 X₀ 0) (u2 l i) = 0 := by
        refine hdet_zero_deriv (fun r c => contDiff_L0_3D _ c) fun r c => ?_
        rw [hL0_deriv]
        have hne : (0 : Fin 6).succAbove r ≠ 0 := by simp [Fin.succAbove_zero]
        simp [hne]
      rw [h0, mul_zero]; simp
    | succ t =>
      have hexp : (fun z => ((L0_3D z).submatrix t.succ.succAbove id).det) =
          fun z => ∑ c : Fin 5, (-1 : ℝ) ^ c.val * L0_3D z 0 c *
            (((L0_3D z).submatrix t.succ.succAbove id).submatrix Fin.succ c.succAbove).det := by
        funext z
        rw [Matrix.det_succ_row_zero]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hrow0 : t.succ.succAbove 0 = 0 := by simp [Fin.succAbove]
        simp [hrow0]
      rw [hexp]
      have hsub_zero (c : Fin 5) :
          fderiv ℝ (fun z => (((L0_3D z).submatrix t.succ.succAbove id).submatrix Fin.succ c.succAbove).det)
            (jet 2 X₀ 0) (u2 l i) = 0 := by
        refine hdet_zero_deriv (fun r k => contDiff_L0_3D _ _) fun r k => ?_
        change fderiv ℝ (fun z => L0_3D z (t.succ.succAbove r.succ) (c.succAbove k)) (jet 2 X₀ 0) (u2 l i) = 0
        rw [hL0_deriv]
        have hne : t.succ.succAbove r.succ ≠ 0 := by
          intro h0
          have hlt : 0 < (t.succ.succAbove r.succ).val := by
            unfold Fin.succAbove; split_ifs <;> simp <;> omega
          rw [h0] at hlt; simp at hlt
        simp [hne]
      have hsum : HasFDerivAt
          (fun z => ∑ c : Fin 5, (-1 : ℝ) ^ c.val * L0_3D z 0 c *
            (((L0_3D z).submatrix t.succ.succAbove id).submatrix Fin.succ c.succAbove).det)
          (∑ c : Fin 5,
            ((-1 : ℝ) ^ c.val * L0_3D (jet 2 X₀ 0) 0 c) •
              fderiv ℝ (fun z => (((L0_3D z).submatrix t.succ.succAbove id).submatrix Fin.succ c.succAbove).det) (jet 2 X₀ 0) +
            (((L0_3D (jet 2 X₀ 0)).submatrix t.succ.succAbove id).submatrix Fin.succ c.succAbove).det •
              ((-1 : ℝ) ^ c.val • fderiv ℝ (fun z => L0_3D z 0 c) (jet 2 X₀ 0)))
          (jet 2 X₀ 0) := by
        refine HasFDerivAt.fun_sum fun c _ => ?_
        have h1 := ((contDiff_L0_3D 0 c).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt.const_mul ((-1 : ℝ) ^ c.val)
        have h2 := (contDiff_det_matrix fun r k => contDiff_L0_3D (t.succ.succAbove r.succ) (c.succAbove k)).differentiable
          (by simp) (jet 2 X₀ 0) |>.hasFDerivAt
        exact h1.mul h2
      rw [hsum.fderiv]
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, hsub_zero, mul_zero, zero_add, hL0_deriv, hL0]
      fin_cases l <;> fin_cases i <;> fin_cases t <;>
        (simp [Fin.sum_univ_five, Fin.sum_univ_four, Matrix.det_succ_row_zero, Matrix.det_fin_three,
          L0Const3D, Fin.succAbove]; norm_num)
  have hdE_deriv (l i a b : Fin 3) :
      fderiv ℝ (dE3D i a b) (jet 3 X₀ 0) (v3 l) =
        if l = 0 ∧ i = 0 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) then 5529600 else 0 := by
    unfold dE3D
    rw [fderiv_totalDeriv_high i (contDiff_E3D_entry a b) (hv3_2 l)]
    fin_cases a <;> fin_cases b <;> simp only [E3D, Matrix.of_apply]
    · have := ((contDiff_e3D 0).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt.const_mul 2
      rw [this.fderiv]; simp [smul_eq_mul, he3D_deriv]
    · rw [he3D_deriv]; fin_cases l <;> fin_cases i <;> simp
    · rw [he3D_deriv]; simp
    · rw [he3D_deriv]; fin_cases l <;> fin_cases i <;> simp
    · have := ((contDiff_e3D 3).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt.const_mul 2
      rw [this.fderiv]; simp [smul_eq_mul, he3D_deriv]
    · rw [he3D_deriv]; simp
    · rw [he3D_deriv]; simp
    · rw [he3D_deriv]; simp
    · have := ((contDiff_e3D 5).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt.const_mul 2
      rw [this.fderiv]; simp [smul_eq_mul, he3D_deriv]
  have hdNom (l k : Fin 3) :
      totalDeriv l (N_om3D k) (jet 4 X₁ 0) - totalDeriv l (N_om3D k) (jet 4 X₀ 0) =
        - ∑ j : Fin 3, adjE3D (jet 2 X₀ 0) j k * detG1_at2 (jet 2 X₀ 0) *
          ∑ i : Fin 3, fderiv ℝ (dE3D i i j) (jet 3 X₀ 0) (v3 l) := by
    rw [htd_diff (contDiff_N_om3D k) l]
    let T2 := truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 3)
    have hconst {g : Tower 3 2 (R 8) → ℝ} (hg : ContDiff ℝ ∞ g) :
        fderiv ℝ (fun z => g (T2 z)) (jet 3 X₀ 0) (v3 l) = 0 :=
      fderiv_const_along (hg.differentiable (by simp) _) (hv3_2 l)
    unfold N_om3D
    have hneg : HasFDerivAt
        (fun z : Tower 3 3 (R 8) => - ∑ j : Fin 3, adjE3D (T2 z) j k *
          (detG1_at2 (T2 z) * (∑ i : Fin 3, dE3D i i j z) +
           (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ∑ m : Fin 3,
             E3D (T2 z) i a * gam2_3D 1 i a m (T2 z) * adjG1_at2 (T2 z) m j))
        (- ∑ j : Fin 3,
          (adjE3D (jet 2 X₀ 0) j k •
            (detG1_at2 (jet 2 X₀ 0) • (∑ i : Fin 3, fderiv ℝ (dE3D i i j) (jet 3 X₀ 0)) +
             (∑ i : Fin 3, dE3D i i j (jet 3 X₀ 0)) • fderiv ℝ (fun z => detG1_at2 (T2 z)) (jet 3 X₀ 0) +
             fderiv ℝ (fun z => (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ∑ m : Fin 3,
               E3D (T2 z) i a * gam2_3D 1 i a m (T2 z) * adjG1_at2 (T2 z) m j) (jet 3 X₀ 0)) +
          (detG1_at2 (jet 2 X₀ 0) * (∑ i : Fin 3, dE3D i i j (jet 3 X₀ 0)) +
           (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ∑ m : Fin 3,
             E3D (jet 2 X₀ 0) i a * gam2_3D 1 i a m (jet 2 X₀ 0) * adjG1_at2 (jet 2 X₀ 0) m j) •
            fderiv ℝ (fun z => adjE3D (T2 z) j k) (jet 3 X₀ 0)))
        (jet 3 X₀ 0) := by
      refine HasFDerivAt.neg (HasFDerivAt.fun_sum fun j _ => ?_)
      have h1 := ((contDiff_adjE3D j k).comp T2.contDiff).differentiable (by simp) (jet 3 X₀ 0) |>.hasFDerivAt
      have h2a := (contDiff_detG1_at2.comp T2.contDiff).differentiable (by simp) (jet 3 X₀ 0) |>.hasFDerivAt
      have h2b : HasFDerivAt (fun z => ∑ i : Fin 3, dE3D i i j z)
          (∑ i : Fin 3, fderiv ℝ (dE3D i i j) (jet 3 X₀ 0)) (jet 3 X₀ 0) :=
        HasFDerivAt.fun_sum fun i _ => ((contDiff_dE3D i i j).differentiable (by simp) (jet 3 X₀ 0)).hasFDerivAt
      have h2c_sm : ContDiff ℝ ∞ (fun z2 : Tower 3 2 (R 8) =>
          (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ∑ m : Fin 3,
            E3D z2 i a * gam2_3D 1 i a m z2 * adjG1_at2 z2 m j) :=
        contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun a _ => ContDiff.sum fun m _ =>
          ((contDiff_E3D_entry i a).mul (contDiff_gam2_3D 1 i a m)).mul (contDiff_adjG1_at2 m j))
      have h2c := (h2c_sm.comp T2.contDiff).differentiable (by simp) (jet 3 X₀ 0) |>.hasFDerivAt
      simpa [T2, truncate_jet] using h1.mul ((h2a.mul h2b).add h2c)
    rw [hneg.fderiv]
    have h2c_zero (j : Fin 3) :
        fderiv ℝ (fun z => (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ∑ m : Fin 3,
          E3D (T2 z) i a * gam2_3D 1 i a m (T2 z) * adjG1_at2 (T2 z) m j) (jet 3 X₀ 0) (v3 l) = 0 :=
      hconst (contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun a _ => ContDiff.sum fun m _ =>
        ((contDiff_E3D_entry i a).mul (contDiff_gam2_3D 1 i a m)).mul (contDiff_adjG1_at2 m j)))
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      hconst contDiff_detG1_at2, hconst (contDiff_adjE3D _ k), h2c_zero, mul_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  have hNc_diff : N_c3D (jet 4 X₁ 0) - N_c3D (jet 4 X₀ 0) =
      ((totalDeriv 0 (N_om3D 1) (jet 4 X₁ 0) - totalDeriv 0 (N_om3D 1) (jet 4 X₀ 0)) -
       (totalDeriv 1 (N_om3D 0) (jet 4 X₁ 0) - totalDeriv 1 (N_om3D 0) (jet 4 X₀ 0))) *
      Q_om3D (jet 3 X₀ 0) := by
    unfold N_c3D
    simp only [truncate_jet, hjet3, hdQ 0, hdQ 1]
    ring
  rw [hNc_diff, hdNom 0 1, hdNom 1 0, hQom, hdetg1]
  have hadjE_0 : adjE3D (jet 2 X₀ 0) = EConst3D.adjugate := by unfold adjE3D; rw [hE]
  rw [hadjE_0]
  simp_rw [hdE_deriv]
  simp only [Fin.sum_univ_three, Matrix.adjugate_fin_three, EConst3D]
  norm_num

end ThreeDimNonvanishing

section ThreeDimMain

theorem three_dim_two_conformally_flat : ThreeDimTwoConformallyFlat := by
  intro g x₀ hg hg_symm hg_pd
  obtain ⟨z_base, hLevel⟩ := level B3D_gauss project_U3D_surj
  have hRich : Rich c32 0 z_base :=
    rich_of_shapes (by rw [hLevel.first]; exact project_U3D_surj) hLevel.second
      (by rw [hLevel.first]; exact rich_U3D_B3D)
  have hReady0 : Ready 0 c32 (initial 3 2) z_base := ready_initial hRich
  have hFit3 : Fit c32 (initial 3 2) z_base gFlatJet3D 3 := fun t b hb => by
    exact hLevel.flat B3D_gauss c32 t b (by omega)
  let a0 : Approx 0 c32 gFlatJet3D 0 := ⟨initial 3 2, z_base, hReady0, hFit3⟩
  let a1 : Approx 0 c32 gFlatJet3D 1 := (extend_one 0 a0).choose
  have ha1_m := (extend_one 0 a0).choose_spec
  let a2 : Approx 0 c32 gFlatJet3D 2 := (extend_one 1 a1).choose
  have ha2_m := (extend_one 1 a1).choose_spec
  have hw5_m : Matches a2.w (initial 3 2) 3 := (ha2_m.1.mono (by omega)).trans ha1_m.1
  have hz5_m : Matches a2.z z_base 3 := (ha2_m.2.mono (by omega)).trans ha1_m.2
  have hReady_pert : Ready 0 c32 (a2.w + dW3D) (a2.z + dZ3D) :=
    a2.ready.matches ((Matches.plus low_dW3D).mono (by omega)) ((Matches.plus low_dZ3D).mono (by omega))
  have hFit_pert : Fit c32 (a2.w + dW3D) (a2.z + dZ3D) gFlatJet3D 5 :=
    fit5_perturbed hLevel hw5_m hz5_m a2.fit
  let a2_pert : Approx 0 c32 gFlatJet3D 2 := ⟨a2.w + dW3D, a2.z + dZ3D, hReady_pert, hFit_pert⟩
  let M_ord : ℕ := rescaledOrder 6 4 32
  obtain ⟨W₀, V₀, hW₀_5, hV₀_5, hFit₀⟩ := extend_from_five a2 M_ord
  obtain ⟨W₁, V₁, hW₁_5, hV₁_5, hFit₁⟩ := extend_from_five a2_pert M_ord
  obtain ⟨X₀, hX₀_sm, hX₀_W, hX₀_V, hX₀_van⟩ := realize_maps_flat3D (M := M_ord)
    (fun t b hb => hFit₀ t b (by omega))
  obtain ⟨X₁, hX₁_sm, hX₁_W, hX₁_V, hX₁_van⟩ := realize_maps_flat3D (M := M_ord)
    (fun t b hb => hFit₁ t b (by omega))
  have hW₀_3 : Matches W₀ (initial 3 2) 3 := (hW₀_5.mono (by omega)).trans hw5_m
  have hV₀_3 : Matches V₀ z_base 3 := (hV₀_5.mono (by omega)).trans hz5_m
  have hW₁_3 : Matches W₁ (initial 3 2) 3 :=
    (hW₁_5.mono (by omega)).trans (((Matches.plus low_dW3D).mono (by omega)).trans hw5_m)
  have hV₁_3 : Matches V₁ z_base 3 :=
    (hV₁_5.mono (by omega)).trans (((Matches.plus low_dZ3D).mono (by omega)).trans hz5_m)
  let X₀_shift : R 3 → R 8 := fun u => X₀ u - Fin.addCases (fun _ => 0) (fun r => X₀ 0 (Fin.natAdd 2 r))
  let X₁_shift : R 3 → R 8 := fun u => X₁ u - Fin.addCases (fun _ => 0) (fun r => X₁ 0 (Fin.natAdd 2 r))
  have hshift_props (X : R 3 → R 8) (W : Maps 3 2) (V : Maps 3 6)
      (hX_sm : ContDiff ℝ ∞ X)
      (hXW : ∀ i : Fin 2, ∀ b : MI 3, deg b ≤ M_ord + 3 →
        dList (word_exists b).choose (fun u => X u (Fin.castAdd 6 i)) 0 = W i b)
      (hXV : ∀ r : Fin 6, ∀ b : MI 3, deg b ≤ M_ord + 3 →
        dList (word_exists b).choose (fun u => X u (Fin.natAdd 2 r)) 0 = V r b)
      (hX_van : ∀ l ≤ M_ord, iteratedFDeriv ℝ l (fun y => (fun i j => normalMatrix U3D i j) - sqPhi c32 X y) 0 = 0)
      (hWm : Matches W (initial 3 2) 3) (hVm : Matches V z_base 3) :
      let Xs : R 3 → R 8 := fun u => X u - Fin.addCases (fun _ => 0) (fun r => X 0 (Fin.natAdd 2 r))
      ContDiff ℝ ∞ Xs ∧
      (∀ r : Fin 6, Xs 0 (Fin.natAdd 2 r) = 0) ∧
      (∀ ν : Fin 2, Xs 0 (wtIdx3 ν) = 1) ∧
      (∀ ν : Fin 2, ∀ i : Fin 3, d1 i Xs 0 (wtIdx3 ν) = 0) ∧
      (∀ r : Fin 6, ∀ i : Fin 3, d1 i Xs 0 (Fin.natAdd 2 r) = U3D r i) ∧
      (∀ r : Fin 6, ∀ i j : Fin 3, d2 i j Xs 0 (Fin.natAdd 2 r) = B3D (slotOf i j) r) ∧
      (∀ l ≤ M_ord, iteratedFDeriv ℝ l (fun y => (fun i j => normalMatrix U3D i j) - sqPhi c32 Xs y) 0 = 0) ∧
      (∀ (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ M_ord + 3) (idx : Fin m → Fin 3) (c : Fin 8),
        iteratedFDeriv ℝ m Xs 0 (fun j => basisVector (idx j)) c =
          Fin.addCases (fun i => W i (order (List.ofFn idx))) (fun r => V r (order (List.ofFn idx))) c) := by
    intro Xs
    have hXs_sm : ContDiff ℝ ∞ Xs := hX_sm.sub contDiff_const
    have hword_eq {f : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (ls : List (Fin 3)) :
        dList ls f 0 = dList (word_exists (order ls)).choose f 0 := by
      let p0 : (Set.univ : Set (Space 3)) := ⟨0, Set.mem_univ _⟩
      let g_o : (Set.univ : Set (Space 3)) → ℝ := fun u => f u.val
      have hg_o : Smooth p0 g_o := (smooth_univ_iff g_o).mpr hf
      have h1 := lift_word hg_o isOpen_univ ls p0
      rw [iterD_univ_eq_dList] at h1
      have h2 : lift p0 g_o p0 (order ls) = dList (word_exists (order ls)).choose f 0 := by
        unfold lift; rw [iterD_univ_eq_dList]
      exact h1.symm.trans h2
    have hsq_eq : sqPhi c32 Xs = sqPhi c32 X := by
      funext y i j
      unfold sqPhi wVal zDeriv
      refine Finset.sum_congr rfl fun r _ => ?_
      have hw_eq : (match c32 r with | none => (1 : ℝ) | some a₀ => Xs y (Fin.castAdd 6 a₀)) =
          (match c32 r with | none => (1 : ℝ) | some a₀ => X y (Fin.castAdd 6 a₀)) := by
        cases c32 r <;> simp [Xs]
      have hd_eq (k : Fin 3) : d1 k Xs y (Fin.natAdd 2 r) = d1 k X y (Fin.natAdd 2 r) := by
        have h1 : fderiv ℝ Xs y = fderiv ℝ X y := fderiv_sub_const _
        simp [d1, h1]
      rw [hw_eq, hd_eq i, hd_eq j]
    have hderiv_ge1 (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ M_ord + 3) (idx : Fin m → Fin 3) (c : Fin 8) :
        iteratedFDeriv ℝ m Xs 0 (fun j => basisVector (idx j)) c =
          Fin.addCases (fun i => W i (order (List.ofFn idx))) (fun r => V r (order (List.ofFn idx))) c := by
      have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) c).iteratedFDeriv_comp_left
        hXs_sm.contDiffAt (i := m) (by simp)
      have hev := congrArg (fun M => M (fun j => basisVector (idx j))) hcomp
      change iteratedFDeriv ℝ m (fun u => Xs u c) 0 (fun j => basisVector (idx j)) =
        iteratedFDeriv ℝ m Xs 0 (fun j => basisVector (idx j)) c at hev
      rw [← hev]
      have hsub_eq : iteratedFDeriv ℝ m (fun u => Xs u c) 0 = iteratedFDeriv ℝ m (fun u => X u c) 0 := by
        have hfn : (fun u : R 3 => Xs u c) = (fun u => X u c) - fun _ =>
            (Fin.addCases (fun _ => (0 : ℝ)) (fun r => X 0 (Fin.natAdd 2 r)) c) := rfl
        rw [hfn, iteratedFDeriv_sub_apply (((contDiff_apply ℝ ℝ c).comp hX_sm).contDiffAt.of_le (by simp))
          (contDiffAt_const.of_le (by simp)), iteratedFDeriv_const_of_ne (by omega : m ≠ 0), sub_zero]
      rw [hsub_eq, iteratedFDeriv_basis_eq_dList ((contDiff_apply ℝ ℝ c).comp hX_sm) m idx 0,
        hword_eq ((contDiff_apply ℝ ℝ c).comp hX_sm) (List.ofFn idx)]
      have hdeg_ord : deg (order (List.ofFn idx)) = m := by
        have hord_deg : ∀ ls : List (Fin 3), deg (order ls) = ls.length := by
          intro ls; induction ls with
          | nil => simp [order, deg]
          | cons a rest ih => rw [order_cons, deg_step, ih]; simp
        rw [hord_deg, List.length_ofFn]
      refine Fin.addCases (fun i => ?_) (fun r => ?_) c
      · simp only [Fin.addCases_left]; exact hXW i _ (by omega)
      · simp only [Fin.addCases_right]; exact hXV r _ (by omega)
    refine ⟨hXs_sm, fun r => by simp [Xs], ?_, ?_, ?_, ?_, by rw [hsq_eq]; exact hX_van, hderiv_ge1⟩
    · intro ν
      have h1 := hXW ν 0 (by simp [deg])
      have h2 := hword_eq ((contDiff_apply ℝ ℝ (wtIdx3 ν)).comp hX_sm) []
      have hord0 : order ([] : List (Fin 3)) = 0 := by funext j; simp [order]
      rw [hord0] at h2
      have h3 : X 0 (wtIdx3 ν) = W ν 0 := h2.trans h1
      simp only [Xs, wtIdx3, Pi.sub_apply, Fin.addCases_left, sub_zero, h3, hWm ν 0 (by simp [deg]),
        initial, oneJet]
      rfl
    · intro ν i
      have h1 := hderiv_ge1 1 le_rfl (by omega) ![i] (wtIdx3 ν)
      have hord1 : order (List.ofFn (![i] : Fin 1 → Fin 3)) = unitMI i := by
        funext j; simp [order, List.ofFn_succ]
      simp only [iteratedFDeriv_one_apply, wtIdx3, Fin.addCases_left, hord1] at h1
      change d1 i Xs 0 (wtIdx3 ν) = 0
      rw [show d1 i Xs 0 (wtIdx3 ν) = iteratedFDeriv ℝ 1 Xs 0 (fun _ => basisVector i) (wtIdx3 ν) by
        simp [d1, iteratedFDeriv_one_apply]]
      have hfin : (fun _ : Fin 1 => basisVector i) = fun j : Fin 1 => basisVector ((![i] : Fin 1 → Fin 3) j) := by
        funext j; fin_cases j; rfl
      rw [hfin, h1, hWm ν (unitMI i) (by simp [deg, unitMI])]
      have hne : unitMI i ≠ 0 := fun h => by have := congrFun h i; simp [unitMI] at this
      simp [initial, oneJet, hne]
    · intro r i
      have h1 := hderiv_ge1 1 le_rfl (by omega) ![i] (Fin.natAdd 2 r)
      have hord1 : order (List.ofFn (![i] : Fin 1 → Fin 3)) = unitMI i := by
        funext j; simp [order, List.ofFn_succ]
      simp only [Fin.addCases_right, hord1] at h1
      have hfin : (fun _ : Fin 1 => basisVector i) = fun j : Fin 1 => basisVector ((![i] : Fin 1 → Fin 3) j) := by
        funext j; fin_cases j; rfl
      rw [show d1 i Xs 0 (Fin.natAdd 2 r) = iteratedFDeriv ℝ 1 Xs 0 (fun _ => basisVector i) (Fin.natAdd 2 r) by
        simp [d1, iteratedFDeriv_one_apply], hfin, h1, hVm r (unitMI i) (by simp [deg, unitMI])]
      exact congrFun (congrFun hLevel.first r) i
    · intro r i j
      have h1 := hderiv_ge1 2 (by omega) (by omega) ![i, j] (Fin.natAdd 2 r)
      have hord2 : order (List.ofFn (![i, j] : Fin 2 → Fin 3)) = unitMI i + unitMI j := by
        funext m; simp [order, List.ofFn_succ, add_comm]
      simp only [Fin.addCases_right, hord2] at h1
      have hd2_eq : d2 i j Xs 0 (Fin.natAdd 2 r) =
          iteratedFDeriv ℝ 2 Xs 0 (fun k : Fin 2 => basisVector ((![i, j] : Fin 2 → Fin 3) k)) (Fin.natAdd 2 r) := by
        rw [d2_eq_fderiv2 hXs_sm.contDiffAt i j]
        have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) (f := Xs) (x := 0) (m := ![basisVector i, basisVector j])
        have hfin : (fun k : Fin 2 => basisVector ((![i, j] : Fin 2 → Fin 3) k)) =
            ![basisVector i, basisVector j] := by funext k; fin_cases k <;> rfl
        rw [hfin]; simpa using h2.symm
      rw [hd2_eq, h1, hVm r (unitMI i + unitMI j) (by rw [deg_step]; simp [deg, unitMI])]
      exact congrFun (hLevel.second_at i j) r
  obtain ⟨hX₀s_sm, hX₀s_z0, hX₀s_w0, hX₀s_w1, hX₀s_z1, hX₀s_z2, hX₀s_van, hX₀s_ge1⟩ :=
    hshift_props X₀ W₀ V₀ hX₀_sm hX₀_W hX₀_V hX₀_van hW₀_3 hV₀_3
  obtain ⟨hX₁s_sm, hX₁s_z0, hX₁s_w0, hX₁s_w1, hX₁s_z1, hX₁s_z2, hX₁s_van, hX₁s_ge1⟩ :=
    hshift_props X₁ W₁ V₁ hX₁_sm hX₁_W hX₁_V hX₁_van hW₁_3 hV₁_3
  have hjet3_eq : jet 3 X₁_shift 0 = jet 3 X₀_shift 0 := by
    funext m
    cases hm : m.val with
    | zero =>
      ext v idx
      simp only [jet, hm, iteratedFDeriv_zero_apply]
      refine Fin.addCases (fun ν => ?_) (fun r => ?_) idx
      · rw [hX₁s_w0 ν, hX₀s_w0 ν]
      · rw [hX₁s_z0 r, hX₀s_z0 r]
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hk3 : k + 1 ≤ 3 := by omega
      ext v c
      have hproj (X : R 3 → R 8) (hX : ContDiff ℝ ∞ X) :
          iteratedFDeriv ℝ (k + 1) X 0 v c = iteratedFDeriv ℝ (k + 1) (fun u => X u c) 0 v := by
        have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) c).iteratedFDeriv_comp_left
          hX.contDiffAt (i := k + 1) (by simp)
        exact (congrArg (fun M => M v) hcomp).symm
      change iteratedFDeriv ℝ m.val X₁_shift 0 v c = iteratedFDeriv ℝ m.val X₀_shift 0 v c
      rw [hm, hproj X₁_shift hX₁s_sm, hproj X₀_shift hX₀s_sm]
      have hsub_zero : iteratedFDeriv ℝ (k + 1) (fun u => (X₁_shift - X₀_shift) u c) 0 = 0 := by
        apply multilinear_eq_zero_of_basis
        intro idx
        have hfn : (fun u => (X₁_shift - X₀_shift) u c) = (fun u => X₁_shift u c) - (fun u => X₀_shift u c) := rfl
        rw [hfn, iteratedFDeriv_sub_apply
          (((contDiff_apply ℝ ℝ c).comp hX₁s_sm).contDiffAt.of_le (by simp))
          (((contDiff_apply ℝ ℝ c).comp hX₀s_sm).contDiffAt.of_le (by simp))]
        simp only [ContinuousMultilinearMap.sub_apply, ← hproj X₁_shift hX₁s_sm, ← hproj X₀_shift hX₀s_sm,
          hX₁s_ge1 (k + 1) hk1 (by omega) idx c, hX₀s_ge1 (k + 1) hk1 (by omega) idx c]
        have hdeg_ord : deg (order (List.ofFn idx)) = k + 1 := by
          have hord_deg : ∀ ls : List (Fin 3), deg (order ls) = ls.length := by
            intro ls; induction ls with
            | nil => simp [order, deg]
            | cons a rest ih => rw [order_cons, deg_step, ih]; simp
          rw [hord_deg, List.length_ofFn]
        refine Fin.addCases (fun i => ?_) (fun r => ?_) c
        · simp only [Fin.addCases_left]
          rw [hW₁_5 i _ (by omega), hW₀_5 i _ (by omega)]
          have h0 := low_dW3D i (order (List.ofFn idx)) (by omega)
          simp [a2_pert, h0]
        · simp only [Fin.addCases_right]
          rw [hV₁_5 r _ (by omega), hV₀_5 r _ (by omega)]
          have h0 := low_dZ3D r (order (List.ofFn idx)) (by omega)
          simp [a2_pert, h0]
      have hfn : (fun u => (X₁_shift - X₀_shift) u c) = (fun u => X₁_shift u c) - (fun u => X₀_shift u c) := rfl
      rw [hfn, iteratedFDeriv_sub_apply
        (((contDiff_apply ℝ ℝ c).comp hX₁s_sm).contDiffAt.of_le (by simp))
        (((contDiff_apply ℝ ℝ c).comp hX₀s_sm).contDiffAt.of_le (by simp))] at hsub_zero
      exact sub_eq_zero.mp (congrArg (fun M => M v) hsub_zero)
  have h4_diff (idx : Fin 4 → Fin 3) (c : Fin 8) :
      iteratedFDeriv ℝ 4 (X₁_shift - X₀_shift) 0 (fun j => basisVector (idx j)) c =
        if (∀ j : Fin 4, idx j = 0) then
          match c with
          | ⟨0, _⟩ => 120 | ⟨1, _⟩ => -120 | ⟨2, _⟩ => 144 | ⟨5, _⟩ => -72 | _ => 0
        else 0 := by
    rw [iteratedFDeriv_sub_apply (hX₁s_sm.contDiffAt.of_le (by simp)) (hX₀s_sm.contDiffAt.of_le (by simp))]
    simp only [ContinuousMultilinearMap.sub_apply, Pi.sub_apply,
      hX₁s_ge1 4 (by omega) (by omega) idx c, hX₀s_ge1 4 (by omega) (by omega) idx c]
    have hdeg_ord : deg (order (List.ofFn idx)) = 4 := by
      have hord_deg : ∀ ls : List (Fin 3), deg (order ls) = ls.length := by
        intro ls; induction ls with
        | nil => simp [order, deg]
        | cons a rest ih => rw [order_cons, deg_step, ih]; simp
      rw [hord_deg, List.length_ofFn]
    have hiff : order (List.ofFn idx) = mi3 4 0 0 ↔ ∀ j : Fin 4, idx j = 0 := by
      constructor
      · intro heq j
        have h0 : order (List.ofFn idx) 0 = 4 := by rw [heq]; rfl
        have h1 : order (List.ofFn idx) 1 = 0 := by rw [heq]; rfl
        have h2 : order (List.ofFn idx) 2 = 0 := by rw [heq]; rfl
        have hj : idx j = 0 ∨ idx j = 1 ∨ idx j = 2 := by fin_cases idx j <;> simp
        have hcount (a : Fin 3) : order (List.ofFn idx) a = (List.ofFn idx).count a := by
          have hc : ∀ ls : List (Fin 3), order ls a = ls.count a := by
            intro ls; induction ls with
            | nil => simp [order]
            | cons x rest ih =>
              rw [order_cons, Pi.add_apply, ih, List.count_cons]
              by_cases hxa : x = a <;> simp [unitMI, hxa]
          exact hc (List.ofFn idx)
        rcases hj with h | h | h
        · exact h
        · rw [hcount 1] at h1
          have hmem : (1 : Fin 3) ∈ List.ofFn idx := List.mem_ofFn.mpr ⟨j, h⟩
          have hpos : 0 < (List.ofFn idx).count 1 := List.count_pos_iff.mpr hmem
          omega
        · rw [hcount 2] at h2
          have hmem : (2 : Fin 3) ∈ List.ofFn idx := List.mem_ofFn.mpr ⟨j, h⟩
          have hpos : 0 < (List.ofFn idx).count 2 := List.count_pos_iff.mpr hmem
          omega
      · intro hall
        have hls : List.ofFn idx = [0, 0, 0, 0] := by
          simp [List.ofFn_succ, hall]
        rw [hls]
        funext a; fin_cases a <;> simp [order, unitMI, mi3]
    refine Fin.addCases (fun i => ?_) (fun r => ?_) c
    · simp only [Fin.addCases_left]
      rw [hW₁_5 i _ (by omega), hW₀_5 i _ (by omega)]
      simp only [a2_pert, Pi.add_apply, add_sub_cancel_left, dW3D, hiff]
      fin_cases i <;> split_ifs <;> rfl
    · simp only [Fin.addCases_right]
      rw [hV₁_5 r _ (by omega), hV₀_5 r _ (by omega)]
      simp only [a2_pert, Pi.add_apply, add_sub_cancel_left, dZ3D, hiff]
      have hne5 : order (List.ofFn idx) ≠ mi3 5 0 0 := fun h => by rw [h, deg_mi3] at hdeg_ord; omega
      have hne41 : order (List.ofFn idx) ≠ mi3 4 1 0 := fun h => by rw [h, deg_mi3] at hdeg_ord; omega
      simp only [hne5, hne41, ↓reduceIte]
      fin_cases r <;> split_ifs <;> rfl
  have hjump := pert_nc_jump hX₀s_sm hX₁s_sm hX₀s_w0 hX₀s_w1 hX₀s_z1 hX₀s_z2 hjet3_eq h4_diff
  have hex_good : ∃ X' : R 3 → R 8, ContDiff ℝ ∞ X' ∧
      (∀ r : Fin 6, X' 0 (Fin.natAdd 2 r) = 0) ∧
      (∀ ν : Fin 2, X' 0 (wtIdx3 ν) = 1) ∧
      (∀ r : Fin 6, ∀ i : Fin 3, zDeriv X' r i 0 = U3D r i) ∧
      D_3D (jet 6 X' 0) ≠ 0 ∧
      ∀ l ≤ M_ord, iteratedFDeriv ℝ l (fun y => (fun i j => normalMatrix U3D i j) - sqPhi c32 X' y) 0 = 0 := by
    obtain ⟨hdetg1, _, he0, _, hdetE, _⟩ := base2jet_vals hX₀s_sm hX₀s_w0 hX₀s_w1 hX₀s_z1 hX₀s_z2
    by_cases hnc0 : N_c3D (jet 4 X₀_shift 0) ≠ 0
    · refine ⟨X₀_shift, hX₀s_sm, hX₀s_z0, hX₀s_w0, hX₀s_z1, ?_, hX₀s_van⟩
      unfold D_3D D_3D4
      simp only [truncate_jet, hdetg1, he0, hdetE]
      exact mul_ne_zero (by norm_num) hnc0
    · push Not at hnc0
      have hnc1 : N_c3D (jet 4 X₁_shift 0) ≠ 0 := by
        rw [hnc0, sub_zero] at hjump
        rw [hjump]; norm_num
      have hjet2_eq : jet 2 X₁_shift 0 = jet 2 X₀_shift 0 := by
        have := congrArg (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 3)) hjet3_eq
        simpa [truncate_jet] using this
      refine ⟨X₁_shift, hX₁s_sm, hX₁s_z0, hX₁s_w0, hX₁s_z1, ?_, hX₁s_van⟩
      unfold D_3D D_3D4
      simp only [truncate_jet, hjet2_eq, hdetg1, he0, hdetE]
      exact mul_ne_zero (by norm_num) hnc1
  obtain ⟨X', hX'_sm, hX'_z0, hX'_w0, hX'_z1, hD_ne, hvanM⟩ := hex_good
  have hdet_nbhd (ν : Fin 2) : ∃ δν : ℝ, 0 < δν ∧
      ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ k i, |M k i - blockMat U3D ν k i| ≤ δν) → M.det ≠ 0 := by
    have hopen : IsOpen {M : Matrix (Fin 3) (Fin 3) ℝ | M.det ≠ 0} :=
      isOpen_ne_fun continuous_id.matrix_det continuous_const
    obtain ⟨δν, hδν, hball⟩ := Metric.isOpen_iff.mp hopen (blockMat U3D ν) (blockMat_U3D_det ν)
    refine ⟨δν / 2, half_pos hδν, fun M hM => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hle : ‖M - blockMat U3D ν‖ ≤ δν / 2 := by
      refine (pi_norm_le_iff_of_nonneg (half_pos hδν).le).mpr fun k =>
        (pi_norm_le_iff_of_nonneg (half_pos hδν).le).mpr fun i => ?_
      simpa [Real.norm_eq_abs] using hM k i
    linarith
  choose δν hδν_pos hδν using hdet_nbhd
  let δ_det : ℝ := min (δν 0) (δν 1)
  have hδ_det_pos : 0 < δ_det := lt_min (hδν_pos 0) (hδν_pos 1)
  have hδ_det_le (ν : Fin 2) : δ_det ≤ δν ν := by
    fin_cases ν; exact min_le_left _ _; exact min_le_right _ _
  have hnbhd_z : ∀ᶠ y in 𝓝 (0 : R 3), ∀ (k : Fin 6) (i : Fin 3), |zDeriv X' k i y - U3D k i| ≤ δ_det / 2 := by
    refine Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr fun i => ?_
    have hc_z : ContinuousAt (fun y => |zDeriv X' k i y - U3D k i|) 0 :=
      (continuous_abs.comp (((reg_zDeriv (Reg.of_global hX'_sm) k i).atPt.continuousAt).sub
        continuousAt_const)).continuousAt
    have h0 : |zDeriv X' k i 0 - U3D k i| = 0 := by rw [hX'_z1, sub_self, abs_zero]
    exact hc_z.eventually (le_mem_nhds (by rw [h0]; positivity))
  obtain ⟨ρ_z, hρ_z_pos, hρ_z⟩ := Metric.eventually_nhds_iff.mp hnbhd_z
  let c₀ : ℝ := |D_3D (jet 6 X' 0)| / 2
  have hc₀_pos : 0 < c₀ := half_pos (abs_pos.mpr hD_ne)
  have hcont_d : ContinuousAt (fun y : R 3 => |D_3D (jet 6 X' y)|) 0 :=
    (continuous_abs.comp contDiff_D_3D.continuous).continuousAt.comp
      (jet_smooth hX'_sm.contDiffAt 6).continuousAt
  obtain ⟨ρ_d, hρ_d_pos, hρ_d⟩ := Metric.eventually_nhds_iff.mp
    (hcont_d.eventually (ge_mem_nhds (by dsimp only [c₀]; linarith [abs_pos.mpr hD_ne])))
  have hnbhd_w : ∀ᶠ y in 𝓝 (0 : R 3), ∀ i : Fin 2, (1 / 2 : ℝ) ≤ X' y (Fin.castAdd 6 i) :=
    Filter.eventually_all.mpr fun i =>
      (((continuous_apply (Fin.castAdd 6 i)).comp hX'_sm.continuous).continuousAt).eventually
        (ge_mem_nhds (by rw [hX'_w0 i]; norm_num))
  obtain ⟨ρ_w, hρ_w_pos, hρ_w⟩ := Metric.eventually_nhds_iff.mp hnbhd_w
  let r₀ : ℝ := min 1 (min (ρ_z / 4) (min (ρ_d / 4) (ρ_w / 4)))
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
  have hlower : ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ x ∈ Metric.closedBall (0 : R 3) 2,
      c₀ * r ^ 32 ≤ |D_3D (jet 6 (rescaleMap 2 6 r X') x)| := by
    intro r hr0 hr1 x hx
    rw [D_3D_rescaleMap hr0.ne' hX'_sm x, abs_mul, abs_pow, abs_of_pos hr0]
    have hrx_dist : dist (r • x) 0 < ρ_d := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hrd : r ≤ ρ_d / 4 := hr1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      nlinarith
    have hlo : c₀ ≤ |D_3D (jet 6 X' (r • x))| := hρ_d hrx_dist
    calc
      c₀ * r ^ 32 = r ^ 32 * c₀ := by ring
      _ ≤ r ^ 32 * |D_3D (jet 6 X' (r • x))| := mul_le_mul_of_nonneg_left hlo (pow_nonneg hr0.le _)
  have hg₀_pd : (normalMatrix U3D).PosDef := positive_normal project_U3D_surj
  have hg₀_symm : IsSymMat (fun i j => normalMatrix U3D i j) := fun i j =>
    (congrFun (congrFun hg₀_pd.isHermitian.isSymm.eq j) i).symm
  let ε_use : ℝ := min (1 / 4 : ℝ) (δ_det / 4)
  have hε_use : 0 < ε_use := lt_min (by norm_num) (by positivity)
  obtain ⟨r, u_flat, hr_pos, hr_le_r0, hu_flat_sm, hu_flat_small, hflat, hdom⟩ :=
    exact_flat_of_high_order_jet machine3D contDiff_D_3D contDiff_N_3D
      4 rfl (fun _ _ => rfl) 32 hX'_sm hX'_z0 hg₀_symm hvanM hc₀_pos hr₀_pos hr₀_le1 hlower hε_use
  let X_flat := rescaleMap 2 6 r X' + u_flat
  have hXf_sm : ContDiff ℝ ∞ X_flat := (contDiff_rescaleMap hX'_sm).add hu_flat_sm
  have hw_pos : ∀ x ∈ Metric.closedBall (0 : R 3) 1, ∀ i : Fin 2, 0 < X_flat x (Fin.castAdd 6 i) := by
    intro x hx i
    have hrx_dist : dist (r • x) 0 < ρ_w := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hrw : r ≤ ρ_w / 4 := hr_le_r0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      nlinarith
    have hw1 : (1 / 2 : ℝ) ≤ X' (r • x) (Fin.castAdd 6 i) := hρ_w hrx_dist i
    have hu1 : ‖u_flat x (Fin.castAdd 6 i)‖ ≤ 1 / 4 := by
      have h0 := hu_flat_small x 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero] at h0
      exact ((norm_le_pi_norm (u_flat x) (Fin.castAdd 6 i)).trans h0).trans (min_le_left _ _)
    rw [Real.norm_eq_abs] at hu1
    have hab := neg_abs_le (u_flat x (Fin.castAdd 6 i))
    simp only [X_flat, Pi.add_apply, rescaleMap_weight]
    linarith
  obtain ⟨O, A, lam, u, hO_open, hx₀_O, hlam_pos, hu_sm, hu_small, hO_ball, hw_pos_O, hreal⟩ :=
    local_realization_of_flat_base machine3D hXf_sm hg₀_pd
      hflat hdom hw_pos (show 0 < δ_det / 4 by positivity) hg hg_symm hg_pd
  let invAff : R 3 → R 3 := fun z => lam⁻¹ • (A⁻¹.val).mulVec (z - x₀)
  have hinv_sm : ContDiff ℝ ∞ invAff :=
    contDiff_const.smul ((Matrix.mulVecLin A⁻¹.val).toContinuousLinearMap.contDiff.comp
      (contDiff_id.sub contDiff_const))
  let ψ : Fin 2 → R 3 → ℝ := fun ν z => (X_flat + u) (invAff z) (Fin.castAdd 6 ν)
  let f : Fin 2 → R 3 → R 3 := fun ν z k => lam * (X_flat + u) (invAff z) (Fin.natAdd 2 (blockIdx 3 2 ν k))
  let gs : Fin 2 → R 3 → Matrix (Fin 3) (Fin 3) ℝ := fun ν z => (ψ ν z) ^ 2 • pullbackMat (f ν) z
  have hcf (ν : Fin 2) : IsConformallyFlatOn O (gs ν) := by
    refine ⟨ψ ν, f ν, ?_, ?_, fun x hx => hw_pos_O x hx ν, ?_, fun _ _ => rfl⟩
    · exact ((contDiff_apply ℝ ℝ (Fin.castAdd 6 ν)).comp (hXf_sm.add hu_sm)).comp hinv_sm
    · exact contDiff_pi.mpr fun k => contDiff_const.mul
        (((contDiff_apply ℝ ℝ (Fin.natAdd 2 (blockIdx 3 2 ν k))).comp (hXf_sm.add hu_sm)).comp hinv_sm)
    · intro x hx
      let y := invAff x
      have hy_half : y ∈ Metric.closedBall (0 : R 3) (1 / 2 : ℝ) := hO_ball x hx
      have hy1 : y ∈ Metric.closedBall (0 : R 3) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hy_half ⊢; linarith
      let M_loc : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k i =>
        zDeriv (X_flat + u) (blockIdx 3 2 ν k) i y
      have hjac_eq : jacobianMat (f ν) x = M_loc * A⁻¹.val := by
        ext k i
        unfold jacobianMat M_loc
        simp only [Matrix.of_apply, Matrix.mul_apply, f]
        have hdiff : Differentiable ℝ (fun z => (X_flat + u) z (Fin.natAdd 2 (blockIdx 3 2 ν k))) :=
          ((contDiff_apply ℝ ℝ (Fin.natAdd 2 (blockIdx 3 2 ν k))).comp (hXf_sm.add hu_sm)).differentiable (by simp)
        rw [partialDeriv_affine_pullback hdiff x₀ A⁻¹.val lam x i, if_neg hlam_pos.ne']
        refine Finset.sum_congr rfl fun l _ => ?_
        have hd := (hXf_sm.add hu_sm).differentiable (by simp) y
        have hpd : partialDeriv (fun z => (X_flat + u) z (Fin.natAdd 2 (blockIdx 3 2 ν k))) l y =
            zDeriv (X_flat + u) (blockIdx 3 2 ν k) l y := by
          simpa [partialDeriv, zDeriv, d1] using d1_eval_coord hd l (Fin.natAdd 2 (blockIdx 3 2 ν k))
        rw [hpd, mul_comm]
      rw [hjac_eq, Matrix.det_mul]
      have hAinv_det : (A⁻¹.val).det ≠ 0 := by
        have h1 : A.val.det * (A⁻¹.val).det = 1 := by
          rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
        exact right_ne_zero_of_mul_eq_one h1
      have hM_det : M_loc.det ≠ 0 := by
        apply hδν ν M_loc
        intro k i
        have hXr_sm := contDiff_rescaleMap (a := 2) (d := 6) (r := r) hX'_sm
        have hzd : zDeriv (X_flat + u) (blockIdx 3 2 ν k) i y =
            zDeriv X' (blockIdx 3 2 ν k) i (r • y) +
            d1 i u_flat y (Fin.natAdd 2 (blockIdx 3 2 ν k)) +
            d1 i u y (Fin.natAdd 2 (blockIdx 3 2 ν k)) := by
          have hd1 := hXr_sm.differentiable (by simp) y
          have hd2 := hu_flat_sm.differentiable (by simp) y
          have hd3 := hu_sm.differentiable (by simp) y
          change zDeriv (rescaleMap 2 6 r X' + u_flat + u) (blockIdx 3 2 ν k) i y = _
          rw [zDeriv_add (hd1.add hd2) hd3, zDeriv_add hd1 hd2,
            zDeriv_rescaleMap hr_pos.ne' hX'_sm.contDiffAt]
          rfl
        have hrx_dist : dist (r • y) 0 < ρ_z := by
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
          rw [Metric.mem_closedBall, dist_zero_right] at hy1
          have hrz : r ≤ ρ_z / 4 := hr_le_r0.trans ((min_le_right _ _).trans (min_le_left _ _))
          nlinarith
        have h1 : |zDeriv X' (blockIdx 3 2 ν k) i (r • y) - U3D (blockIdx 3 2 ν k) i| ≤ δ_det / 2 :=
          hρ_z hrx_dist (blockIdx 3 2 ν k) i
        have h2 : |d1 i u_flat y (Fin.natAdd 2 (blockIdx 3 2 ν k))| ≤ δ_det / 4 :=
          (norm_zDeriv_le_control1 ((hu_flat_small y).mono (by omega) le_rfl) _ i).trans (min_le_right _ _)
        have h3 : |d1 i u y (Fin.natAdd 2 (blockIdx 3 2 ν k))| ≤ δ_det / 4 :=
          norm_zDeriv_le_control1 ((hu_small y).mono (by omega) le_rfl) _ i
        change |zDeriv (X_flat + u) (blockIdx 3 2 ν k) i y - U3D (blockIdx 3 2 ν k) i| ≤ δν ν
        rw [hzd]
        have htri : |zDeriv X' (blockIdx 3 2 ν k) i (r • y) +
            d1 i u_flat y (Fin.natAdd 2 (blockIdx 3 2 ν k)) +
            d1 i u y (Fin.natAdd 2 (blockIdx 3 2 ν k)) - U3D (blockIdx 3 2 ν k) i| ≤
            |zDeriv X' (blockIdx 3 2 ν k) i (r • y) - U3D (blockIdx 3 2 ν k) i| +
            |d1 i u_flat y (Fin.natAdd 2 (blockIdx 3 2 ν k))| +
            |d1 i u y (Fin.natAdd 2 (blockIdx 3 2 ν k))| := by
          have heq : zDeriv X' (blockIdx 3 2 ν k) i (r • y) +
              d1 i u_flat y (Fin.natAdd 2 (blockIdx 3 2 ν k)) +
              d1 i u y (Fin.natAdd 2 (blockIdx 3 2 ν k)) - U3D (blockIdx 3 2 ν k) i =
              (zDeriv X' (blockIdx 3 2 ν k) i (r • y) - U3D (blockIdx 3 2 ν k) i) +
              d1 i u_flat y (Fin.natAdd 2 (blockIdx 3 2 ν k)) +
              d1 i u y (Fin.natAdd 2 (blockIdx 3 2 ν k)) := by ring
          rw [heq]
          exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
        have hle := hδ_det_le ν
        linarith
      exact mul_ne_zero hM_det hAinv_det
  refine ⟨O, hO_open, hx₀_O, gs 0, gs 1, hcf 0, hcf 1, ?_⟩
  intro x hx
  rw [hreal x hx]
  ext i j
  unfold weightedPullbackMat gs pullbackMat
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Equiv.sum_comp (blockEquiv 3 2 (by norm_num)), Fintype.sum_prod_type, Fin.sum_univ_two]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;>
    simp only [blockEquiv, Equiv.coe_fn_mk, c32, conformalAssignment_blockIdx, ψ, f]

end ThreeDimMain

end ConformalDecomposition
end
