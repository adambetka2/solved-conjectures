module

public import MassGap.QuantumRigidity.GramTrace
public import MassGap.ScaleAnomaly.ContinuumLogTwo
public import MassGap.Torus.Spectrum
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

open MeasureTheory Real Filter Set Gromov.Quantum.ThermalScale YMMassGap.Torus
open YMMassGap.ScaleAnomaly.ContinuumLog2Wiring

namespace YMMassGap.GramTrace

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {K : X → X → ℝ}

def certificate (μ : Measure X) (K : X → X → ℝ) (s : ℕ) (u : ℝ) :=
  ∃ (n : ℕ) (F : Fin n → X → ℝ) (q : ℝ), 0 < q ∧ (∀ i, Continuous (F i)) ∧
    (∀ x y, q * iter μ K 1 x y ≤ kernel F x y ∧ kernel F x y ≤ iter μ K 1 x y) ∧
    upper μ F q s < u

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem sampling_cover
    (hc : Continuous (fun p : X × X => K p.1 p.2)) (hp : ∀ x y, 0 < K x y)
    {q r : ℝ} (hqr : q < r) (hr : r < 1) (u : X) :
    ∃ U : Set X, IsOpen U ∧ u ∈ U ∧ ∀ z ∈ U, ∀ x y,
      q * (K x z * K y z) ≤ r * (K x u * K y u) ∧ r * (K x u * K y u) ≤ K x z * K y z := by
  let f := fun p : (X × X) × X => K p.1.1 p.2 * K p.1.2 p.2
  let g := fun p : (X × X) × X => r * (K p.1.1 u * K p.1.2 u)
  have cf : Continuous f :=
    (hc.comp (continuous_fst.fst.prodMk continuous_snd)).mul
      (hc.comp (continuous_fst.snd.prodMk continuous_snd))
  have cg : Continuous g := continuous_const.mul
    ((hc.comp (continuous_fst.fst.prodMk continuous_const)).mul
      (hc.comp (continuous_fst.snd.prodMk continuous_const)))
  have o : IsOpen {p | q * f p < g p ∧ g p < f p} :=
    (isOpen_lt (continuous_const.mul cf) cg).inter (isOpen_lt cg cf)
  have sub : (univ : Set (X × X)) ×ˢ ({u} : Set X) ⊆ {p | q * f p < g p ∧ g p < f p} := by
    rintro ⟨⟨x,y⟩,z⟩ ⟨_,hz⟩
    obtain rfl : z = u := hz
    have h := mul_pos (hp x z) (hp y z)
    exact ⟨mul_lt_mul_of_pos_right hqr h, mul_lt_of_lt_one_left h hr⟩
  obtain ⟨V,U,_,ho,hv,hu,inc⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton o sub
  refine ⟨U,ho,hu (mem_singleton u),fun z hz x y => ?_⟩
  have b := inc (show ((x,y),z) ∈ V ×ˢ U from ⟨hv (mem_univ _),hz⟩)
  exact ⟨b.1.le,b.2.le⟩

omit [SecondCountableTopology X] in
theorem squared_approximation (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : Continuous (fun p : X × X => K p.1 p.2)) (hp : ∀ x y, 0 < K x y)
    (sym : ∀ x y, K x y = K y x) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∃ (n : ℕ) (u : Fin n → X) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) ∧
      ∀ x y, q * iter μ K 1 x y ≤ kernel (fun i z => w i * K z (u i)) x y ∧
        kernel (fun i z => w i * K z (u i)) x y ≤ iter μ K 1 x y := by
  obtain ⟨r,hqr,hr⟩ := exists_between hq1
  have rp := hq.trans hqr
  choose U ho hu hb using sampling_cover hc hp hqr hr
  obtain ⟨S,cover⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun z _ => mem_iUnion.mpr ⟨z,hu z⟩)
  let e := (Fintype.equivFin (↥S)).symm
  let u := fun i => (e i).val
  have cov : univ ⊆ ⋃ i, U (u i) := by
    intro z hz
    obtain ⟨v,hv⟩ := mem_iUnion.mp (cover hz)
    obtain ⟨h,hs⟩ := mem_iUnion.mp hv
    refine mem_iUnion.mpr ⟨e.symm ⟨v,h⟩,?_⟩
    simpa only [u, Equiv.apply_symm_apply] using hs
  obtain ⟨f,supp,total,pos,_⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun i => ho (u i)) isCompact_univ cov
  let w := fun i => Real.sqrt ((∫ z, f i z ∂μ) * r)
  refine ⟨_,u,w,fun i => Real.sqrt_nonneg _,fun x y => ?_⟩
  let J := fun z => K x z * K y z
  let P := fun z => ∑ i, f i z * (r * J (u i))
  have cp : Continuous P := continuous_finsetSum _ fun i _ => (f i).continuous.mul continuous_const
  have cj : Continuous J := (hc.comp (continuous_const.prodMk continuous_id)).mul
    (hc.comp (continuous_const.prodMk continuous_id))
  have pk : (∫ z, P z ∂μ) = kernel (fun i z => w i * K z (u i)) x y := by
    unfold P kernel
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hn : 0 ≤ ∫ z, f i z ∂μ := integral_nonneg fun z => (pos i z).1
      unfold w J
      rw [integral_mul_const,mul_mul_mul_comm (Real.sqrt _) (K x _),
        Real.mul_self_sqrt (mul_nonneg hn rp.le)]
      ring
    · exact fun i _ => (ci (f i).continuous).mul_const _
  have est (z : X) : q * J z ≤ P z ∧ P z ≤ J z := by
    have hsum : ∑ i, f i z = 1 := by
      have hh := total (mem_univ z)
      simpa only [Finset.sum_apply,Pi.one_apply] using hh
    have eq (b : ℝ) : ∑ i, f i z * b = b := by rw [← Finset.sum_mul,hsum,one_mul]
    have h i : f i z * (q * J z) ≤ f i z * (r * J (u i)) ∧ f i z * (r * J (u i)) ≤ f i z * J z := by
      by_cases hz : f i z = 0
      · simp [hz]
      have h := hb (u i) z (supp i (subset_tsupport (f i) hz)) x y
      exact ⟨mul_le_mul_of_nonneg_left h.1 (pos i z).1, mul_le_mul_of_nonneg_left h.2 (pos i z).1⟩
    exact ⟨(eq _).symm.le.trans (Finset.sum_le_sum fun i _ => (h i).1),
      (Finset.sum_le_sum fun i _ => (h i).2).trans_eq (eq _)⟩
  have jk : iter μ K 1 x y = ∫ z, J z ∂μ := by
    simp only [iter,J]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp; rw [sym z y])
  rw [← pk,jk,← integral_const_mul]
  exact ⟨integral_mono ((ci cj).const_mul _) (ci cp) (fun z => (est z).1),
    integral_mono (ci cp) (ci cj) (fun z => (est z).2)⟩

omit [T2Space X] in
theorem double_cycle (hc : Continuous (fun p : X × X => K p.1 p.2)) {s : ℕ} (hs : 0 < s) :
    circle μ (iter μ K 1) s = circle μ K (2*s) := by
  have eq (n : ℕ) (x y : X) :
      iter μ (iter μ K 1) n x y = iter μ K (2*n+1) x y := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [show 2*(n+1)+1 = 1+(2*n+1)+1 by omega,iter_add hc]
      rw [iter]
      simp_rw [ih]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [circle_eq (iter_cont hc 1), show 2*(n+1) = 2*n+1+1 by omega, circle_eq hc]
  simp_rw [eq]

omit [T2Space X] in
theorem cycle_pos [μ.IsOpenPosMeasure]
    (hc : Continuous (fun p : X × X => K p.1 p.2)) (hp : ∀ x y, 0 < K x y)
    {s : ℕ} (hs : 0 < s) : 0 < circle μ K s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [circle_eq hc]
  obtain ⟨x,_⟩ := nonempty_of_measure_ne_zero (show μ univ ≠ 0 by simp)
  exact cp_pos ((iter_cont hc n).comp (continuous_id.prodMk continuous_id))
    (fun z => (iter_pos hc hp n z z).le) (iter_pos hc hp n x x)

theorem squared_strict_iff (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hc : Continuous (fun p : X × X => K p.1 p.2)) (hp : ∀ x y, 0 < K x y)
    (sym : ∀ x y, K x y = K y x) {s : ℕ} (hs : 0 < s) (u : ℝ) :
    defect (fun j => circle μ K (2*j)) s < u ↔ certificate μ K s u := by
  let Z := fun j => circle μ K (2*j)
  have hz (j : ℕ) (hj : 0 < j) : 0 < Z j := cycle_pos hc hp (by omega : 0 < 2*j)
  have cmp {n : ℕ} {F : Fin n → X → ℝ} {q : ℝ} (hq : 0 < q)
      (hf : ∀ i, Continuous (F i))
      (hb : ∀ x y, q * iter μ K 1 x y ≤ kernel F x y ∧ kernel F x y ≤ iter μ K 1 x y) :
      defect Z s ≤ upper μ F q s ∧ upper μ F q s ≤ defect Z s - 4*s*log q := by
    refine defect_bounds (R := moment μ F) hq hz (fun j hj => ?_) hs
    unfold Z
    rw [← double_cycle hc hj]
    exact trace_bounds μ (iter_cont hc 1) (fun x y => (iter_pos hc hp 1 x y).le) hf hq hb hj
  constructor
  · intro test
    let δ := (u - defect Z s) / (8 * (s : ℝ))
    have hd : 0 < δ := div_pos (sub_pos.mpr test) (by positivity)
    have hq := exp_pos (-δ)
    obtain ⟨n,v,w,_,hb⟩ := squared_approximation μ hc hp sym hq
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
    have hf (i : Fin n) : Continuous (fun z => w i * K z (v i)) :=
      continuous_const.mul (hc.comp (continuous_id.prodMk continuous_const))
    refine ⟨n,_,_,hq,hf,hb,(cmp hq hf hb).2.trans_lt ?_⟩
    rw [log_exp]
    have he : 8*(s:ℝ)*δ = u - defect Z s := by unfold δ; field_simp
    change defect Z s < u at test
    linarith
  · rintro ⟨n,F,q,hq,hf,hb,h⟩
    exact (cmp hq hf hb).1.trans_lt h

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

def box (A : Action G) (ν : Measure G) [IsProbabilityMeasure ν] (t : ℕ) (u : ℝ) :=
  certificate (links ν (Cube (2*(4*t)) (2*(4*t)) (2*(4*t)) × Fin 3))
    (kern A (shift₃ (2*(4*t)) (2*(4*t)) (2*(4*t))) ν) t u

theorem box_strict_iff (A : Action G) (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsInvInvariant] [ν.IsOpenPosMeasure] {t : ℕ} (ht : 0 < t) (u : ℝ) :
    2 * table A ν (4*t) (4*t) (4*t) t - table A ν (4*t) (4*t) (4*t) (2*t) < u ↔
      box A ν t u := by
  have e (j : ℕ) : table A ν (4*t) (4*t) (4*t) j =
      log (circle (links ν (Cube (2*(4*t)) (2*(4*t)) (2*(4*t)) × Fin 3))
        (kern A (shift₃ (2*(4*t)) (2*(4*t)) (2*(4*t))) ν) (2*j)) := by
    unfold table
    rw [torus_cyl,part_circle]
  rw [e,e]
  exact squared_strict_iff _ (kern_cont A _) (kern_pos A _) (kern_sym A _) ht u

theorem box_pressure (A : Action G) {t : ℕ} (ht : 3 ≤ t) (test : box A ν t (1/10)) :
    ThermalBridge.pressure (table A ν) (192*t) ≤ 1/2000 := by
  obtain ⟨H⟩ := exists_tori (ν := ν) A
  exact (defect_and_pressure_of_4corner_tenth H ht
    ((box_strict_iff A ν (by omega : 0 < t) _).mpr test).le).2

theorem box_pass {L : ℕ} (hl : 0 < L) (D : ℕ → ℕ) (b : Shift.Run G)
    (test : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      ∃ t : ℕ, 11 ≤ t ∧ 192*t ≤ L*D N ∧ 3*(L*D N) ≤ b.t p N ∧
        2*(b.t p N : ℝ) = b.R p * D N ∧ box (b.action p N) ν t (1/10)) :
    Shift.Pass b.R (b.cost ν) (log (1900/96)/(2*L)) := by
  refine shift_pass_of_4corner_tenth hl D b (test.mono fun p hp => hp.mono ?_)
  rintro N ⟨t,ht,hs,hb,he,h⟩
  exact ⟨t,ht,hs,hb,he,((box_strict_iff _ _ (by omega : 0 < t) _).mpr h).le⟩

end YMMassGap.GramTrace
