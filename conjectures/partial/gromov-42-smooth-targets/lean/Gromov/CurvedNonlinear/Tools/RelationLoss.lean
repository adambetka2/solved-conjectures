module

public import Gromov.CurvedNonlinear.Tools.FrameGrowth

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Frame

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}
variable {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
variable {ι : Type} [Fintype ι] {U V : ι → FV n K}

variable (p : Pol n q →+* K) (E : ι → equation n q)

def principal (E : ι → equation n q) (i : ι) := (E i).val.1

def rows (i : ι) := transfer p ∘ principal E i

def tails (i : ι) := transfer p ∘ (E i).val.2

abbrev universal (E : ι → equation n q) :=
  LinearMap.ker (Fintype.linearCombination (Symb n q) (principal E))

def inherited : Submodule (symbols n K) (ι → symbols n K) :=
  Submodule.span _ {z | ∃ w ∈ universal E, z = transfer p ∘ w}

theorem finite_rows (p : Pol n q →+* K) :
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q), generates p (rows p E) := by
  classical
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  have hf : (mapped p).FG := IsNoetherian.noetherian _
  unfold mapped at hf
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hf
  have hh (i : ↥t) : ∃ e : equation n q, transfer p ∘ e.val.1 = i.val := by
    obtain ⟨u,⟨v,hv⟩,hi⟩ := ht i.property
    exact ⟨⟨(u,v),hv⟩,hi.symm⟩
  choose e he' using hh
  refine ⟨↥t,inferInstance,e,?_⟩
  have hg : Set.range (rows p e) = (t : Set (FV n K)) := by
    rw [show rows p e = (fun i : ↥t => i.val) from funext he']
    exact Subtype.range_coe
  unfold generates synth mapped
  rw [Fintype.range_linearCombination,hg,he]

lemma relation_transfer {z : ι → Symb n q} (hz : z ∈ universal E) :
    transfer p ∘ z ∈ relations (rows p E) := by
  rw [LinearMap.mem_ker,synth_apply]
  rw [LinearMap.mem_ker,Fintype.linearCombination_apply] at hz
  funext s
  have he := congrArg (transfer p) (congrFun hz s)
  simpa only [rows,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
    Pi.zero_apply,map_sum,map_mul,map_zero] using he

theorem inherited_le : inherited p E ≤ relations (rows p E) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  exact relation_transfer p E hw

def nextRow (E : ι → equation n q) (z : ι → Symb n q) :=
  ∑ i, (z i • (E i).val.2 + Graded.cross (z i) (principal E i))

lemma next_leading {z : ι → Symb n q} (hz : z ∈ universal E) :
    nextRow E z ∈ Graded.leading n q := by
  have he (t : Finset ι) : Graded.Pair (∑ i ∈ t, z i • principal E i)
      (∑ i ∈ t, (z i • (E i).val.2 + Graded.cross (z i) (principal E i))) := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using (Graded.Pair.zero (n := n) (q := q))
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact ((E i).property.apply (z i)).add ih
  rw [LinearMap.mem_ker,Fintype.linearCombination_apply] at hz
  have hh := he Finset.univ
  rw [hz] at hh
  exact hh.drop

lemma response_transfer (z : ι → Symb n q) :
    response (rows p E) (tails p E) (transfer p ∘ z) = transfer p ∘ nextRow E z := by
  funext s
  simp only [response,AddMonoidHom.coe_mk,ZeroHom.coe_mk,rows,tails,nextRow,Graded.cross,
    crossS,Graded.rate,rateS,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Pi.add_apply,map_sum,map_add,map_mul,transfer_dx]
  simp only [transfer,pderiv_map]

lemma contained : LinearMap.range (synth (rows p E)) ≤ mapped p := by
  rw [synth,Fintype.range_linearCombination]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨_,⟨_,(E i).property⟩,rfl⟩

theorem inherited_drop :
    ∀ z ∈ inherited p E, response (rows p E) (tails p E) z ∈ mapped p := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w,hw,rfl⟩ := hz
    rw [response_transfer]
    exact Submodule.subset_span ⟨_,next_leading E hw,rfl⟩
  | zero => simp
  | add z w _ _ hz hw => rw [map_add]; exact (mapped p).add_mem hz hw
  | smul a z hz ih =>
    have he := response_smul (rows p E) (tails p E) a z
    rw [show synth (rows p E) z = 0 from inherited_le p E hz,crossS_zero_right,add_zero] at he
    rw [eq_sub_of_add_eq he.symm]
    exact (mapped p).sub_mem ((mapped p).smul_mem _ ih) (inside (contained p E) _)

def loss (d : ℕ) := relationRank (rows p E) (inherited p E) d

theorem rank_bound (h : generates p (rows p E)) (d : ℕ) :
    depthRank (tails p E) h d ≤ loss p E (d+1) :=
  upper _ h d (inherited_drop p E)

theorem loss_growth (h : generates p (rows p E))
    (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hi : I n q ≤ RingHom.ker p) :
    ∃ c : ℕ, ∀ d : ℕ, d ≤ loss p E d + c := by
  obtain ⟨c,hc⟩ := growth (tails p E) h hn hq ht hi
  refine ⟨c+1,?_⟩
  rintro (_|d)
  · omega
  have he := rank_bound p E h d
  have hh := hc d
  omega

theorem new_relation
    (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests (RingHom.ker p))
    {L : Type} [Field L] {j : K →+* L} {ξ : Fin n → L} (hz : ξ ≠ 0)
    (h : mapped p ≤ sat (LinearMap.range (synth (rows p E))) (RingHom.ker_isPrime (lineEval j ξ)))
    (ha : ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ)) :
    ∃ z ∈ relations (rows p E), ∀ f : symbols n K, f • z ∈ inherited p E →
      lineEval j ξ f = 0 := by
  obtain ⟨z,hz,hz'⟩ := stays_on_line (tails p E) (contained p E) hn hq ht hz h ha
  refine ⟨z,hz,fun f hf => hz' f ?_⟩
  have he := response_smul (rows p E) (tails p E) f z
  rw [show synth (rows p E) z = 0 from hz,crossS_zero_right,add_zero] at he
  rw [he]
  exact (mapped p).add_mem (inherited_drop p E _ hf) (inside (contained p E) _)

end Gromov.CurvedNonlinear.Characteristic.Frame
end
