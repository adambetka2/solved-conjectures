module

public import SquareGap.Range.SmallCoupling

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Sheet
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {p : Plaq L T} {X : Finset (Plaq L T)}

lemma tail_step {k a q : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hs : 257/256 * (101/100) * a ≤ q)
    (base : k * a ^ 254 * (101/100)^256 * 256 ≤ 1/200 * q^255)
    {n : ℕ} (hn : 256 ≤ n) :
    k * a ^ (n-2) * (101/100)^n * (n : ℝ) ≤ 1/200 * q^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => exact_mod_cast base
  | succ n hn ih =>
    have hp : (256 : ℝ) ≤ n := by exact_mod_cast hn
    have hu : (n : ℝ) + 1 ≤ n * (257/256 : ℝ) := by linarith
    have hq : 0 ≤ q := (show 0 ≤ 257/256 * (101/100) * a by positivity).trans hs
    rw [show n+1-2 = n-2+1 by omega, show n+1-1 = n-1+1 by omega,
      pow_succ, pow_succ, pow_succ, Nat.cast_succ]
    calc
      _ ≤ k * (a^(n-2) * a) * ((101/100)^n * (101/100)) * (n * (257/256 : ℝ)) := by gcongr
      _ = (k * a^(n-2) * (101/100)^n * n) * (257/256 * (101/100) * a) := by ring
      _ ≤ (1/200 * q^(n-1)) * q := mul_le_mul ih hs (by positivity) (by positivity)
      _ = _ := by ring

lemma response_value (hL : 3 ≤ L) (hT : 3 ≤ T) (b : ℝ)
    (hx : X ∈ Count.supportedSheets p) :
    response p b X = |weight b X| * (101/100)^X.card * ((X.card-1:ℕ) : ℝ) := by
  classical
  obtain ⟨hs,hp,hc,_⟩ := mem_filter.mp hx
  have he := insert_erase hp
  unfold response
  rw [Activity.tree_value (by omega) (by omega) b p (X.erase p) (notMem_erase _ _)
    (he.symm ▸ mem_powerset.mp hs) (he.symm ▸ hc), he]

lemma response_le (hL : 3 ≤ L) (hT : 3 ≤ T) {b k a q : ℝ}
    (hx : X ∈ Count.supportedSheets p) (hn : 256 ≤ X.card)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hs : 257/256 * (101/100) * a ≤ q)
    (base : k * a ^ 254 * (101/100)^256 * 256 ≤ 1/200 * q^255)
    (hw : |weight b X| ≤ k * a ^ (X.card-2)) :
    response p b X ≤ 1/200 * q^(X.card-1) := by
  rw [response_value hL hT b hx]
  apply le_trans _ (tail_step hk ha hs base hn)
  gcongr
  exact Nat.sub_le _ _

lemma even_tail (hL : 3 ≤ L) (hT : 3 ≤ T) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 9/10)
    (hx : X ∈ Count.supportedSheets p) (hn : 256 ≤ X.card) :
    response p b X ≤ 1/200 * Count.rate^(X.card-1) := by
  classical
  refine response_le (k := 1/4) (a := 109/500) hL hT hx hn (by norm_num)
    (by norm_num) (by norm_num [Count.rate]) (by norm_num [Count.rate]) ?_
  obtain ⟨hs,_,hc,_⟩ := mem_filter.mp hx
  refine (surface_estimate (by omega) (by omega) hb (mem_powerset.mp hs) (by omega) hc).trans ?_
  have hm := small_mean hb hu
  exact mul_le_mul (small_variance hb hu).1 (pow_le_pow_left₀ hm.1 hm.2 _)
    (pow_nonneg hm.1 _) (by norm_num)

lemma odd_tail (hL : 3 ≤ L) (hT : 3 ≤ T) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 9/10)
    (hx : X ∈ Count.supportedSheets p) (hn : 256 ≤ X.card) (he : ¬ Count.EvenFaces X) :
    response p b X ≤ 1/200 * (1/5:ℝ)^(X.card-1) := by
  classical
  refine response_le (k := (19/100)^2) (a := 19/100) hL hT hx hn (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  obtain ⟨hs,_,hc,_⟩ := mem_filter.mp hx
  rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ X.card)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, ← pow_mul, Nat.mul_comm, pow_mul]
  exact (odd_bound (by omega) (by omega) (mem_powerset.mp hs) (by omega) hc he b).trans
    (pow_le_pow_left₀ (symVar_nonneg b) (small_variance hb hu).2 _)

theorem response_tail : ResponseTail := by
  classical
  intro L T _ _ hL hT p hp b hb hu
  let A := (Count.supportedSheets p).filter (fun X => 256 ≤ X.card)
  have he : A.filter Count.EvenFaces ⊆ Count.cycles p := by
    intro X hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hs,hp,hc,_⟩ := mem_filter.mp (mem_filter.mp hx).1
    exact mem_filter.mpr ⟨hs,hp,Count.minimal_of_connected hc he⟩
  have he' : (∑ X ∈ A with Count.EvenFaces X, response p b X) ≤ 1/200 := by
    calc
      _ ≤ ∑ X ∈ A with Count.EvenFaces X, 1/200 * Count.rate ^ (X.card-1) := by
        refine sum_le_sum fun X hx => ?_
        obtain ⟨hx,hn⟩ := mem_filter.mp (mem_filter.mp hx).1
        exact even_tail hL hT hb hu hx hn
      _ ≤ ∑ X ∈ Count.cycles p, 1/200 * Count.rate ^ (X.card-1) :=
        sum_le_sum_of_subset_of_nonneg he fun _ _ _ =>
          mul_nonneg (by norm_num) (pow_nonneg Count.rate_pos.le _)
      _ ≤ 1/200 := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (by norm_num) (Count.cycle_count hL hT p hp)
  have ho : (∑ X ∈ A with ¬ Count.EvenFaces X, response p b X) ≤ 1/200 := by
    calc
      _ ≤ ∑ X ∈ A with ¬ Count.EvenFaces X, 1/200 * (1/5:ℝ) ^ (X.card-1) := by
        refine sum_le_sum fun X hx => ?_
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        obtain ⟨hx,hn⟩ := mem_filter.mp hx
        exact odd_tail hL hT hb hu hx hn he
      _ ≤ ∑ X ∈ Count.supportedSheets p, 1/200 * (1/5:ℝ) ^ (X.card-1) :=
        sum_le_sum_of_subset_of_nonneg ((filter_subset _ A).trans (filter_subset _ _))
          fun _ _ _ => by positivity
      _ ≤ 1/200 := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (by norm_num) (Count.supported_count hL hT p hp)
  rw [← sum_filter_add_sum_filter_not A Count.EvenFaces]
  linarith

end Results.YMSquareBound.Range.Sheet
