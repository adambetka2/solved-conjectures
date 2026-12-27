module

public import SquareGap.Range.RootMoments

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

namespace Results.YMSquareBound.Range.Activity
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {S R : Finset (Link4 L T)} {e : Link4 L T}

lemma HasLeaves.subset (h : HasLeaves S) (s : R ⊆ S) : HasLeaves R :=
  fun _ a => h _ (a.trans s)

lemma gauge_match (hL : 2 ≤ L) (hT : 2 ≤ T) (h : HasLeaves S) (U V : Config4 L T) :
    ∃ g : Site4 L T → SU2, ∀ e ∈ S, gaugeTransform4 g U e = V e := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with z|hs
    · exact ⟨fun _ => 1, by simp [z]⟩
    obtain ⟨e, x, he, ht, hx⟩ := h S subset_rfl hs
    obtain ⟨g, hg⟩ := ih (S.erase e) (erase_ssubset he) (h.subset (erase_subset _ _))
    let y := stepSite4 e.1 e.2
    have ne : y ≠ e.1 := stepSite4_ne_self hL hT _ _
    let a := if e.1 = x then V e * g y * (U e)⁻¹ else (V e)⁻¹ * g e.1 * U e
    refine ⟨Function.update g x a, ?_⟩
    intro d hd
    by_cases eq : d = e
    · subst d
      change Function.update g x a e.1 * U e * (Function.update g x a y)⁻¹ = V e
      rcases ht with t|t
      · subst x
        simp [a, ne]
      · change y = x at t
        subst x
        simp [a, Ne.symm ne]
    · have h₁ : d.1 ≠ x := fun t => eq (hx d hd (Or.inl t))
      have h₂ : stepSite4 d.1 d.2 ≠ x := fun t => eq (hx d hd (Or.inr t))
      unfold gaugeTransform4
      rw [Function.update_of_ne h₁, Function.update_of_ne h₂]
      exact hg d (mem_erase.mpr ⟨eq,hd⟩)

def Invariant (F : Fun (Link4 L T)) : Prop :=
  ∀ (g : Site4 L T → SU2) (U : Config4 L T), F (gaugeTransform4 g U) = F U

variable {F G : Fun (Link4 L T)}

lemma Invariant.const (hL : 2 ≤ L) (hT : 2 ≤ T) (i : Invariant F)
    (f : On F S) (h : HasLeaves S) (U V : Config4 L T) : F U = F V := by
  obtain ⟨g, hg⟩ := gauge_match hL hT h U V
  exact (i g U).symm.trans (f.congr hg)

def integrate (e : Link4 L T) (F : Fun (Link4 L T)) : Fun (Link4 L T) :=
  ⟨fun U => ∫ u, F (Function.update U e u) ∂su2Haar,
    continuous_average (F.continuous.comp (_root_.continuous_update e))⟩

omit [NeZero L] [NeZero T] in
lemma integrate_apply (e : Link4 L T) (F : Fun (Link4 L T)) (U : Config4 L T) :
    integrate e F U = ∫ u, F (Function.update U e u) ∂su2Haar := rfl

lemma Invariant.integrated (i : Invariant F) (e : Link4 L T) : Invariant (integrate e F) := by
  intro g U
  let a := g e.1
  let b := (g (stepSite4 e.1 e.2))⁻¹
  have eq (u : SU2) : Function.update (gaugeTransform4 g U) e (a * u * b) =
      gaugeTransform4 g (Function.update U e u) := by
    funext d
    by_cases h : d = e
    · subst d; simp [a, b, gaugeTransform4]
    · simp [gaugeTransform4, h]
  have z : Sheet.Frame (fun u => a * u * b) :=
    (Sheet.Frame.identity.left a).right b
  rw [integrate_apply, integrate_apply, ← z.haar (fun u => F (Function.update (gaugeTransform4 g U) e u))]
  simp_rw [eq, i g]

omit [NeZero L] [NeZero T] in
lemma on_integrated (f : On F S) (e : Link4 L T) : On (integrate e F) (S.erase e) := by
  intro d hd U u
  rw [integrate_apply, integrate_apply]
  by_cases ne : d = e
  · subst d; simp
  · have dn : d ∉ S := fun h => hd (mem_erase.mpr ⟨ne,h⟩)
    simp_rw [Function.update_comm ne, f d dn]

omit [NeZero L] [NeZero T] in
lemma integrate_haar (e : Link4 L T) (F : Fun (Link4 L T)) :
    haar F = haar (integrate e F) := integral_split e F

omit [NeZero L] [NeZero T] in
lemma integrate_mul (e : Link4 L T) (g : On G R) (he : e ∉ R) :
    haar (F * G) = haar (integrate e F * G) := by
  unfold haar
  rw [integral_split e]
  simp_rw [_root_.mul_apply, g e he, integral_mul_const, integrate_apply]

theorem leaves_independent (hL : 2 ≤ L) (hT : 2 ≤ T) (i : Invariant F)
    (f : On F S) (g : On G R) (hf : HasLeaves (S ∩ R)) :
    haar (F * G) = haar F * haar G := by
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    by_cases h : S ⊆ R
    · let V : Config4 L T := fun _ => 1
      have c := i.const hL hT f (hf.subset (subset_inter subset_rfl h))
      unfold haar
      have r : (∫ U, F U ∂piHaar (Link4 L T)) = F V := by
        simp_rw [show ∀ U, F U = F V from fun U => c U V]
        simp
      rw [r, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun U => congrArg (· * G U) (c U V))
    · obtain ⟨e,he,hn⟩ := Set.not_subset.mp h
      rw [integrate_mul e g hn, integrate_haar e F]
      exact ih (S.erase e) (erase_ssubset he) (i.integrated e) (on_integrated f _)
        (hf.subset (inter_subset_inter (erase_subset _ _) subset_rfl))

variable {A B : Finset (Plaq L T)}

lemma invariant_factors (b : ℝ) (A : Finset (Plaq L T)) : Invariant (Sheet.factors b A) := by
  intro g U
  unfold Sheet.factors
  rw [_root_.prod_apply, _root_.prod_apply]
  refine prod_congr rfl fun p _ => ?_
  change Real.exp (b * trace p (gaugeTransform4 g U)) / Results.YMSurfaceGap.scale b - 1 = _
  rw [trace, plaquetteHol4_gaugeTransform, SU2.normTrace_conj]
  rfl

lemma on_factors (b : ℝ) (A : Finset (Plaq L T)) : On (Sheet.factors b A) (support A) :=
  On.prod fun p hp => ((plaquettes L T b).on p).mono (subset_biUnion_of_mem edges hp)

theorem weight_split (hL : 2 ≤ L) (hT : 2 ≤ T) (b : ℝ) (dis : Disjoint A B)
    (hf : HasLeaves (support A ∩ support B)) :
    Sheet.weight b (A ∪ B) = Sheet.weight b A * Sheet.weight b B := by
  rw [Sheet.weight, prod_union dis]
  exact leaves_independent hL hT (invariant_factors b A) (on_factors b A) (on_factors b B) hf

lemma support_mono (h : A ⊆ B) : support A ⊆ support B :=
  biUnion_subset_biUnion_of_subset_left _ h

end Results.YMSquareBound.Range.Activity
