module

public import SquareGap.Range.KernelChain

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
structure Frame (φ : SU2 → SU2) : Prop where
  rigid : ∀ u v, dot (φ u) (φ v) = dot u v
  haar : ∀ f : SU2 → ℝ, (∫ u, f (φ u) ∂su2Haar) = ∫ u, f u ∂su2Haar

namespace Frame

variable {φ ψ : SU2 → SU2}

lemma identity : Frame (fun u => u) := ⟨fun _ _ => rfl, fun _ => rfl⟩

lemma comp (h : Frame φ) (k : Frame ψ) : Frame (fun u => φ (ψ u)) :=
  ⟨fun u v => (h.rigid _ _).trans (k.rigid u v), fun f =>
    (k.haar (fun u => f (φ u))).trans (h.haar f)⟩

lemma left (a : SU2) (h : Frame φ) : Frame (fun u => a * φ u) :=
  comp (φ := fun u => a * u) ⟨dot_left a, integral_su2Haar_mul_left a⟩ h

lemma right (a : SU2) (h : Frame φ) : Frame (fun u => φ u * a) :=
  comp (φ := fun u => u * a) ⟨dot_right a, integral_su2Haar_mul_right a⟩ h

lemma inv (h : Frame φ) : Frame (fun u => (φ u)⁻¹) :=
  comp (φ := fun u => u⁻¹) ⟨dot_inv, integral_su2Haar_inv⟩ h

lemma kernel_eq (h : Frame φ) (b : ℝ) (u v : SU2) :
    kernel b (φ u) (φ v) = kernel b u v := by
  unfold kernel density
  rw [h.rigid]

lemma join (h : Frame φ) (b : ℝ) (n : ℕ) (x v : SU2) :
    (∫ u, chain b n x (φ u) * kernel b v u ∂su2Haar) = chain b (n + 1) x (φ v) := by
  have a := h.haar (fun u => chain b n x u * kernel b (φ v) u)
  simp_rw [h.kernel_eq] at a
  exact a

end Frame

lemma square_frame (U : Fin 4 → SU2) (i : Fin 4) :
    Frame (fun u => square (Function.update U i u)) := by
  fin_cases i <;> simp [square, Function.update]
  all_goals repeat first | exact Frame.identity | apply Frame.left | apply Frame.right | apply Frame.inv

lemma staple_frame (U : Fin 4 → SU2) (i j : Fin 4) (h : i ≠ j) :
    Frame (fun u => staple i (Function.update U j u)) := by
  fin_cases i <;> fin_cases j <;> simp_all [staple, Function.update]
  all_goals repeat first | exact Frame.identity | apply Frame.left | apply Frame.right | apply Frame.inv

variable {L T : ℕ} [NeZero L] [NeZero T]
variable {p : Plaq L T} {A X : Finset (Plaq L T)} {e : Link4 L T}

def Fresh (A : Finset (Plaq L T)) (e : Link4 L T) : Prop := ∀ p ∈ A, e ∉ edges p

structure Regular (A : Finset (Plaq L T)) (G : Config4 L T → SU2) : Prop where
  cont : Continuous G
  fixed : ∀ d, Fresh A d → ∀ U u, G (Function.update U d u) = G U
  frame : ∀ d, Single A d → ∀ U, Frame (fun u => G (Function.update U d u))

structure Hinge (p : Plaq L T) (e : Link4 L T) (V : Config4 L T → SU2) : Prop where
  cont : Continuous V
  fixed : ∀ d, d ∉ edges p → ∀ U u, V (Function.update U d u) = V U
  frame : ∀ d, d ∈ edges p → d ≠ e → ∀ U, Frame (fun u => V (Function.update U d u))
  action : ∀ b U u, excess b p (Function.update U e u) = kernel b (V U) u

omit [NeZero L] [NeZero T] in
lemma coordinates (ι : Fin 4 ↪ Link4 L T) (U : Config4 L T) (i : Fin 4) (u : SU2) :
    (Function.update U (ι i) u) ∘ ι = Function.update (U ∘ ι) i u := by
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne (ι.injective.ne h), Function.update_of_ne h]

lemma regular_face (hL : 2 ≤ L) (hT : 2 ≤ T) (hp : p ∈ plaqs L T) :
    ∃ G, Regular {p} G ∧ ∀ b U, excess b p U = chain b 0 1 (G U) := by
  let ι := corner hL hT p hp
  have em : univ.map ι = edges p := map_corner hL hT p hp
  refine ⟨fun U => square (U ∘ ι), ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold square
    simp only [Function.comp_apply]
    fun_prop
  · intro d hd U u
    have ne (i) : ι i ≠ d := fun h => hd p (mem_singleton_self _)
      (em ▸ mem_map.mpr ⟨i, mem_univ i, h⟩)
    have h : (Function.update U d u) ∘ ι = U ∘ ι :=
      funext fun i => by simp [ne i]
    rw [h]
  · rintro d ⟨q, hq, hd, _⟩ U
    rw [mem_singleton] at hq
    subst q
    rw [← em] at hd
    obtain ⟨i, _, rfl⟩ := mem_map.mp hd
    simp_rw [coordinates]
    exact square_frame _ _
  · intro b U
    change Real.exp (b * trace p U) / single b - 1 = kernel b 1 _
    rw [kernel, density, dot_trace, inv_one, mul_one]
    rfl

lemma hinge_face (hL : 2 ≤ L) (hT : 2 ≤ T) (hp : p ∈ plaqs L T) (he : e ∈ edges p) :
    ∃ V, Hinge p e V := by
  let ι := corner hL hT p hp
  have em : univ.map ι = edges p := map_corner hL hT p hp
  rw [← em] at he
  obtain ⟨i, _, rfl⟩ := mem_map.mp he
  refine ⟨fun U => staple i (U ∘ ι), ?_, ?_, ?_, ?_⟩
  · have c : Continuous (fun U : Config4 L T => U ∘ ι) :=
      continuous_pi fun j => continuous_apply (ι j)
    suffices Continuous (staple i) from this.comp c
    fin_cases i <;> unfold staple <;> fun_prop
  · intro d hd U u
    have ne (j) : ι j ≠ d := fun h => hd (em ▸ mem_map.mpr ⟨j, mem_univ j, h⟩)
    have h : (Function.update U d u) ∘ ι = U ∘ ι := funext fun j => by simp [ne j]
    rw [h]
  · intro d hd hn U
    rw [← em] at hd
    obtain ⟨j, _, rfl⟩ := mem_map.mp hd
    simp_rw [coordinates]
    exact staple_frame _ _ _ (fun h => hn (congrArg ι h.symm))
  · intro b U u
    change Real.exp (b * SU2.normTrace (square (Function.update U (ι i) u ∘ ι))) / single b - 1 = _
    rw [coordinates, square_staple]
    rfl

end Results.YMSquareBound.Range.Sheet
