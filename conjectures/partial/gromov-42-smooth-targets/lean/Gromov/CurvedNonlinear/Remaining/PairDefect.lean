module

public import Gromov.CurvedNonlinear.Remaining.SymbolDescent

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent

open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

abbrev FV (n : ℕ) (K : Type) [Field K] := VecS n (coeffRing n K)

inductive Combination (p : Pol n q →+* K) : FV n K → FV n K → Prop where
  | generator {u v : Vec n q} (h : Graded.Pair u v) :
      Combination p (transfer p ∘ u) (transfer p ∘ v)
  | add {u v x y} (h : Combination p u v) (g : Combination p x y) :
      Combination p (u+x) (v+y)
  | scale {u v} (h : Combination p u v) (a : coeffRing n K) :
      Combination p ((C a : symbols n K) • u) ((C a : symbols n K) • v)

namespace Combination

variable {u v : FV n K}

lemma zero : Combination p 0 0 := by
  have he : transfer p ∘ (0 : Vec n q) = 0 := by ext; simp
  rw [← he]
  exact generator Graded.Pair.zero

lemma horizontal (h : Combination p u v) : u ∈ mapped p := by
  induction h with
  | generator h => exact Submodule.subset_span ⟨_,⟨_,h⟩,rfl⟩
  | add _ _ h g => exact Submodule.add_mem _ h g
  | scale _ _ h => exact Submodule.smul_mem _ _ h

lemma lower_generator {w : Vec n q} (hw : w ∈ Graded.leading n q) :
    Combination p 0 (transfer p ∘ w) := by
  have he : transfer p ∘ (0 : Vec n q) = 0 := by ext; simp
  rw [← he]
  apply generator
  have hh : Graded.Lead w := hw
  rintro (_|d)
  · refine ⟨0,Submodule.zero_mem _,fun s a ha => ?_⟩
    simp
  obtain ⟨z,hz,h⟩ := hh.first d
  refine ⟨z,hz,fun s a ha => ?_⟩
  rw [h s a (by omega)]
  split_ifs <;> first | omega | simp

lemma lower (hu : u ∈ mapped p) : Combination p 0 u := by
  suffices ∀ f : symbols n K, Combination p 0 (f • u) by simpa using this 1
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w,hw,rfl⟩ := hu
    intro f
    induction f using MvPolynomial.induction_on generalizing w with
    | C a => simpa only [smul_zero] using (lower_generator (p := p) hw).scale a
    | add f g hf hg =>
      rw [add_smul]
      simpa only [zero_add] using (hf w hw).add (hg w hw)
    | mul_X f i hf =>
      have he : (X i : symbols n K) • (transfer p ∘ w) =
          transfer p ∘ ((X i : Symb n q) • w) := by
        funext s
        simp [transfer]
      rw [mul_smul,he]
      exact hf _ ((Graded.leading n q).smul_mem _ hw)
  | zero => intro f; rw [smul_zero]; exact zero
  | add x y _ _ hx hy =>
    intro f
    rw [smul_add]
    simpa only [zero_add] using (hx f).add (hy f)
  | smul a u _ ih => intro f; rw [← mul_smul]; exact ih _

lemma axis (h : Combination p u v) (i : Fin n) :
    Combination p ((X i : symbols n K) • u) ((X i : symbols n K) • v + rateS shift i u) := by
  induction h with
  | @generator w z hw =>
    have he : transfer p ∘ ((X i : Symb n q) • w) =
        (X i : symbols n K) • (transfer p ∘ w) := by funext s; simp [transfer]
    have hh : transfer p ∘ ((X i : Symb n q) • z + rate i w) =
        (X i : symbols n K) • (transfer p ∘ z) + rateS shift i (transfer p ∘ w) := by
      funext s
      simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,
        rate,rateS,transfer_dx]
      rw [transfer,map_X]
    rw [← he,← hh]
    exact generator (hw.axis i)
  | @add a b x y h g ha hx =>
    have he : rateS shift i (a+x) = rateS shift i a + rateS shift i x := by
      funext s
      simp [rateS,dx_add]
    rw [smul_add,smul_add,he,add_add_add_comm]
    exact ha.add hx
  | @scale a b h c ih =>
    have he : rateS shift i ((C c : symbols n K) • a) =
        (C c : symbols n K) • rateS shift i a + (C (shift i c) : symbols n K) • a := by
      funext s
      simp [rateS,dx_mul,dx_C,add_comm]
    rw [smul_comm (X i : symbols n K),smul_comm (X i : symbols n K),he,← add_assoc,← smul_add]
    simpa only [add_zero] using (ih.scale c).add
      (lower ((mapped p).smul_mem (C (shift i c)) h.horizontal))

lemma twist (h : Combination p u v) (f : symbols n K) :
    Combination p (f • u) (f • v + crossS shift f u) := by
  induction f using MvPolynomial.induction_on generalizing u v with
  | C a => simpa [crossS] using h.scale a
  | add f g hf hg =>
    rw [add_smul,add_smul,crossS_add_left,add_add_add_comm]
    exact (hf h).add (hg h)
  | mul_X f i hf =>
    rw [mul_smul,mul_smul,crossS_axis,add_comm (crossS _ _ _),← add_assoc,← smul_add]
    exact hf (h.axis i)

lemma project (u : FV n K) : u ∈ mapped p ↔ ∃ v, Combination p u v := by
  refine ⟨?_,fun ⟨_,h⟩ => h.horizontal⟩
  intro hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w,⟨z,hz⟩,rfl⟩ := hu
    exact ⟨_,generator hz⟩
  | zero => exact ⟨_,zero⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨_,hx⟩ := hx
    obtain ⟨_,hy⟩ := hy
    exact ⟨_,hx.add hy⟩
  | smul a _ _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,h.twist a⟩

end Combination

abbrev bracketData (n : ℕ) (K : Type) [Field K] [CharZero K] :=
  starDataS (S := coeffRing n K) (n := n) shift

def paired (p : Pol n q →+* K) :
    @Submodule (StarData.DualDeform (bracketData n K)) (PairVec n (coeffRing n K)) _ _
      (pairVecModule (S := coeffRing n K) (n := n) shift) := by
  let _ : Module (StarData.DualDeform (bracketData n K)) (PairVec n (coeffRing n K)) :=
    pairVecModule (S := coeffRing n K) (n := n) shift
  refine { carrier := {x | Combination p x.fst x.snd}
           zero_mem' := Combination.zero
           add_mem' := fun h g => Combination.add h g
           smul_mem' := ?_ }
  intro a x h
  have hh : Combination p x.fst x.snd := h
  have he := (hh.twist a.fst).add (Combination.lower ((mapped p).smul_mem a.snd hh.horizontal))
  change Combination p (a.fst • x.fst)
    (a.fst • x.snd + a.snd • x.fst + crossStar (starDataS shift) a.fst x.fst)
  rw [crossStar_eq]
  rw [add_zero,add_right_comm] at he
  exact he

def Defect (p : Pol n q →+* K) := ∃ v, Combination p 0 v ∧ v ∉ mapped p

def deformOfNoDefect (h : ¬Defect p) :
    FirstOrderDeform (bracketData n K) (original p) := by
  apply deformOfPairs (bracketData n K) (mapped p) (paired p) (fun u => Combination.project (p := p) u)
  exact fun v => ⟨fun hv => Combination.lower hv,fun hv => Classical.byContradiction fun hn => h ⟨v,hv,hn⟩⟩

theorem forced_defect (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) {ξ : Fin n → K} (hξ : ξ ≠ 0)
    (hf : Slice.Fractions (eval₂Hom p ξ)) (ha : ann n q ≤ RingHom.ker (eval₂Hom p ξ)) :
    Defect p := by
  by_contra h
  exact (no_deformation hn hq hu ht hξ hf ha).false (deformOfNoDefect h)

end Gromov.CurvedNonlinear.Characteristic
end
