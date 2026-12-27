module

public import Gromov.CurvedNonlinear.Tools.GradedRank
public import Gromov.CurvedNonlinear.Tools.ShiftRank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Differential.Relations

open MvPolynomial

variable {ι κ R K F σ : Type} [Fintype ι] [CommRing R] [Field K] [Field F]
variable {p : R →+* K} {r : R →+* F}
variable {w : ι → ℕ} {A : ι → κ → MvPolynomial σ R}

def weighted (w : ι → ℕ) (d : ℕ) (z : ι → MvPolynomial σ K) :=
  ∀ i m, m ∈ (z i).support → m.degree + w i = d

def gradedRows (w : ι → ℕ) (A : ι → κ → MvPolynomial σ R) :=
  ∀ i j, (A i j).IsHomogeneous (w i)

def fullThrough (T : Finset (σ →₀ ℕ)) (d : ℕ) :=
  ∀ m : σ →₀ ℕ, m.degree ≤ d → m ∈ T

def output (j : κ × (σ →₀ ℕ)) := j.2.degree

def inputs (w : ι → ℕ) (T : Finset (σ →₀ ℕ)) (i : ι × ↥T) := i.2.val.degree + w i.1

omit [Fintype ι] in
lemma shifts_respect (h : gradedRows w A) (T : Finset (σ →₀ ℕ)) :
    respects output (inputs w T) (shifts A T) := by
  intro j i hi
  exact ((isHomogeneous_monomial (d := i.2.val) (1 : R) rfl).mul
    (h i.1 j.1)).coeff_eq_zero hi

omit [Fintype ι] in
lemma clipped (w : ι → ℕ) (d : ℕ) (T : Finset (σ →₀ ℕ)) (x : ι × ↥T → K) :
    weighted w d (assemble T (clip (inputs w T) d x)) := by
  classical
  intro i m hm
  rw [assemble_apply] at hm
  obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp (support_sum hm)
  have he := Finset.mem_singleton.mp (support_monomial_subset ha)
  subst m
  by_contra hb
  have hh : inputs w T (i,a) ≠ d := hb
  simp [clip,hh] at ha

omit [Fintype ι] in
lemma weighted_shift {d : ℕ} {z : ι → MvPolynomial σ K} (hz : weighted w d z)
    (s : σ) (k : ℕ) : weighted w (k+d) ((X s ^ k : MvPolynomial σ K) • z) := by
  classical
  intro i m hm
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul (X s ^ k) (z i) hm)
  rw [support_X_pow,Finset.mem_singleton] at ha
  rw [ha,map_add,Finsupp.degree_single,add_assoc,hz i b hb]

def coefficients (T : Finset (σ →₀ ℕ)) (z : ι → MvPolynomial σ K) (i : ι × ↥T) :=
  (z i.1).coeff i.2.val

lemma coefficient_kernel (T : Finset (σ →₀ ℕ)) {z : ι → MvPolynomial σ K}
    (hz : z ∈ kernel (change (MvPolynomial.map p) A)) (ht : ∀ i, (z i).support ⊆ T) :
    annihilates (change p (shifts A T)) (coefficients T z) := by
  rw [shifts_change,← assembled_kernel]
  exact (recover_coeffs T z ht).symm ▸ hz

variable (W : Submodule (MvPolynomial σ K) (ι → MvPolynomial σ K))

theorem weighted_gap (h : gradedRows w A)
    (hg : ∃ z ∈ kernel (change (MvPolynomial.map p) A), z ∉ W) :
    ∃ (d : ℕ) (z : ι → MvPolynomial σ K), weighted w d z ∧
      z ∈ kernel (change (MvPolynomial.map p) A) ∧ z ∉ W := by
  classical
  obtain ⟨z,hz,he⟩ := hg
  let T := Finset.univ.biUnion fun i => (z i).support
  have ht : ∀ i, (z i).support ⊆ T := fun i m hm =>
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hm⟩
  let V := (W.restrictScalars K).comap (assemble T)
  have hx : coefficients T z ∉ V := by
    change assemble T (coefficients T z) ∉ W
    unfold coefficients
    rwa [recover_coeffs T z ht]
  obtain ⟨d,hd,hh⟩ := clip_choose (respects_change p (shifts_respect h T)) V
    (coefficient_kernel T hz ht) hx
  rw [shifts_change,← assembled_kernel] at hd
  exact ⟨d,_,clipped w d T _,hd,hh⟩

theorem degree_drop (hr : Function.Injective r) (h : gradedRows w A)
    (hw : ∀ x ∈ kernel A, MvPolynomial.map p ∘ x ∈ W)
    {d : ℕ} {z : ι → MvPolynomial σ K} (hd : weighted w d z)
    (hz : z ∈ kernel (change (MvPolynomial.map p) A)) (he : z ∉ W)
    {T : Finset (σ →₀ ℕ)} (ht : fullThrough T d) :
    rowRank p (part output d (shifts A T)) < rowRank r (part output d (shifts A T)) := by
  have hs : ∀ i, (z i).support ⊆ T := fun i m hm =>
    ht _ (by have := hd i m hm; omega)
  let V := (W.restrictScalars K).comap (assemble T)
  refine part_drop hr (shifts_respect h T) d V ?_ (coefficient_kernel T hz hs) ?_
  · intro x hx
    change assemble T (p ∘ x) ∈ W
    rw [assemble_change]
    exact hw _ ((assembled_kernel _ _ _).mpr hx)
  have hc : clip (inputs w T) d (coefficients T z) = coefficients T z := by
    funext i
    by_cases hi : inputs w T i = d
    · simp [clip,hi]
    have hn : i.2.val ∉ (z i.1).support := fun hm => hi (hd _ _ hm)
    simp [clip,hi,coefficients,notMem_support_iff.mp hn]
  rw [hc]
  change assemble T (coefficients T z) ∉ W
  unfold coefficients
  rwa [recover_coeffs T z hs]

theorem graded_growth (hr : Function.Injective r) (h : gradedRows w A)
    (hw : ∀ x ∈ kernel A, MvPolynomial.map p ∘ x ∈ W)
    (hs : ∃ s : σ, ∀ z : ι → MvPolynomial σ K, (X s : MvPolynomial σ K) • z ∈ W → z ∈ W)
    (hg : ∃ z ∈ kernel (change (MvPolynomial.map p) A), z ∉ W) :
    ∃ c : ℕ, ∀ d : ℕ, ∀ T : Finset (σ →₀ ℕ), fullThrough T d →
      rowRank p (shifts A T) + (d+1-c) ≤ rowRank r (shifts A T) := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨c,z,hc,hz,he⟩ := weighted_gap W h hg
  have hn (k : ℕ) : (X s ^ k : MvPolynomial σ K) • z ∉ W := by
    induction k with
    | zero => simpa using he
    | succ k ih => rw [pow_succ',mul_smul]; exact fun hh => ih (hs _ hh)
  refine ⟨c,fun d T ht => ?_⟩
  rw [← Nat.card_Icc c d]
  refine accumulate hr (shifts_respect h T) _ ?_
  intro m hm
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hm
  have hh := weighted_shift hc s (m-c)
  rw [Nat.sub_add_cancel hl] at hh
  exact degree_drop W hr h hw hh (Submodule.smul_mem _ _ hz) (hn _)
    (fun a ha => ht _ (ha.trans hu))

end Gromov.Differential.Relations
end
