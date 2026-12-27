module

public import Gromov.CurvedNonlinear.Tools.AxisRestriction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
    {ξ : Fin n → K} {F : Symb n q}

variable {L : Type} [Field L] [CharZero L] (j : K →+* L)
    (η : Fin n → L) (i : Fin n)

open Gromov.CurvedNonlinear.Characteristic.Frame Relations Matrix

variable {ι : Type} [Fintype ι] (p : Pol n q →+* K) (E : ι → equation n q)

def captures (T : Finset (Probe n q)) :=
  ∀ a ∈ T, ∀ s, a.scalar • basic q s ∈ Submodule.span (Symb n q) (Set.range (principal E))

lemma finite_pieces {β : Type} [Fintype β] (u : β → Vec n q) :
    ∃ D : ℕ, ∀ b : β, ∑ k ∈ Finset.range (D+1), piece k (u b) = u b := by
  let m := fun a : β × SymSlot n => (u a.1 a.2).totalDegree
  refine ⟨Finset.univ.sup m,fun b => pieces_sum _ _ (fun t => ?_)⟩
  exact Finset.le_sup (f := m) (Finset.mem_univ (b,t))

theorem with_probes (T : Finset (Probe n q)) :
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q) (w : ι → ℕ),
      gradedRows w (principal E) ∧ generates p (Frame.rows p E) ∧ captures E T := by
  classical
  obtain ⟨α,hα,e,w,hw,he⟩ := graded_generators p
  let β := ↥T × SymSlot n
  let u := fun a : β => a.1.val.scalar • basic q a.2
  have hh (a : β) : Lead (u a) := Graded.minor_mem _ _ a.1.val.normal _
  choose v hv using hh
  let y (a : β) : equation n q := ⟨(u a,v a),hv a⟩
  obtain ⟨D,hD⟩ := finite_pieces u
  let J := Finset.range (D+1)
  let γ := α ⊕ (β × ↥J)
  let U : γ → equation n q := Sum.elim e (fun b => gradedPiece (y b.1) b.2.val)
  refine ⟨γ,inferInstance,U,Sum.elim w (fun b => b.2.val),?_,?_,?_⟩
  · rintro (a|b) s
    · exact hw _ _
    exact homogeneousComponent_isHomogeneous _ _
  · refine le_antisymm (Frame.contained p U) ?_
    rw [← show LinearMap.range (synth (Frame.rows p e)) = mapped p from he]
    unfold synth
    rw [Fintype.range_linearCombination,Fintype.range_linearCombination]
    apply Submodule.span_mono
    rintro _ ⟨a,rfl⟩
    exact ⟨Sum.inl a,rfl⟩
  · intro a ha s
    let b : β := (⟨a,ha⟩,s)
    change u b ∈ _
    rw [← hD b]
    exact Submodule.sum_mem _ (fun d hd => Submodule.subset_span
      ⟨Sum.inr (b,⟨d,hd⟩),rfl⟩)

theorem scalar_lift {T : Finset (Probe n q)} (hc : captures E T)
    {a : Probe n q} (ha : a ∈ T) :
    ∃ B : Matrix (SymSlot n) ι (Symb n q), B * Matrix.of (principal E) =
      a.scalar • (1 : Matrix (SymSlot n) (SymSlot n) (Symb n q)) := by
  classical
  choose z hz using fun s => (Submodule.mem_span_range_iff_exists_fun _).mp (hc a ha s)
  refine ⟨Matrix.of z,?_⟩
  ext s t : 1
  have hh := congrFun (hz s) t
  simpa only [Matrix.mul_apply,Matrix.of_apply,Matrix.smul_apply,Matrix.one_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,basic,Pi.single_apply,eq_comm (a := t)] using hh

def inheritedAxis (d : ℕ) :=
  fromRing (Matrix.of (principal E)) (expandAxis (j.comp p) η i) d

def axisLoss (d : ℕ) :=
  Module.finrank L (approximate (frameMatrix j η i p E) d) -
    Module.finrank L (inheritedAxis j η i p E d)

omit [CharZero K] in
theorem inherited_bound {T : Finset (Probe n q)} (hT : detects T)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : η ≠ 0)
    (hc : captures E T) (d : ℕ) :
    axisLoss j η i p E d ≤ Fintype.card ι * T.sup Probe.order := by
  obtain ⟨a,ha,hv⟩ := hT L (j.comp p) η
    (by rwa [RingHom.ker_comp_of_injective p j.injective]) hz i
  obtain ⟨B,hB⟩ := scalar_lift E hc ha
  have hk : PowerSeries.coeff a.order (expandAxis (j.comp p) η i a.scalar) ≠ 0 := by
    rw [axis_coeff]
    exact div_ne_zero hv (by exact_mod_cast Nat.factorial_ne_zero _)
  have hd := (power_divisor _ _ hk).trans (pow_dvd_pow _ (Finset.le_sup (f := Probe.order) ha))
  have hh := restriction_bound _ _ hB hd d
  exact Nat.sub_le_iff_le_add'.mpr hh

theorem inherited_uniform (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) :
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q) (w : ι → ℕ) (b : ℕ),
      gradedRows w (principal E) ∧ generates p (Frame.rows p E) ∧
      ∀ (L : Type) [Field L] [CharZero L] (j : K →+* L) (η : Fin n → L), η ≠ 0 →
        ∀ (i : Fin n) (d : ℕ), axisLoss j η i p E d ≤ b := by
  obtain ⟨T,hT⟩ := detect_axis hn hq
  obtain ⟨α,hα,Y,w,hw,he,hc⟩ := with_probes p T
  exact ⟨α,hα,Y,w,Fintype.card α * T.sup Probe.order,hw,he,fun _ _ _ j η hz i =>
    inherited_bound j η i p Y hT ht hz hc⟩

end Gromov.CurvedNonlinear.Characteristic.Flow
end
