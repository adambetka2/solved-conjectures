module

public import Conway99.SquareSyzygyEdgeTargets
public import Conway99.WingCounts

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal

local notation "Ω" => ({s // s ∈ squareSyzygyTriples G} → ℚ)
local notation "δ₀" => squareSyzygyExtend G
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ} {S : Finset V}

def SquareSyzygyLevel (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (i j k : V) : Prop :=
  j ∈ across G i ∧ k ∈ far G i j ∧ squareSyzygyExtend G g {i,j,k} = t

local notation "L₀" => SquareSyzygyLevel G g t

lemma SquareSyzygyLevel.flip (s : (L₀) i j k) : (L₀) j i k := by
  exact ⟨Diagonal.reverse s.1,by rw [far_symm]; exact s.2.1,by rw [insert_comm]; exact s.2.2⟩

lemma SquareSyzygyLevel.swap (s : (L₀) i j k) : (L₀) i k j := by
  exact ⟨(mem_far.mp s.2.1).1,far_rotate s.1 s.2.1,by rw [pair_comm k j]; exact s.2.2⟩

lemma SquareSyzygyLevel.diagonal (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k)
    (q : circuit G j u k v) : (L₀) i u v := by
  have d := s.flip.swap
  have f : i ∈ far G j k := d.2.1
  have a : u ∈ common G j k := by rw [q.parents h]; simp
  have b : v ∈ common G j k := by rw [q.parents h]; simp
  have y : i ∈ across G u :=
    mem_across.mpr ⟨by
      intro r
      have l := (mem_common.mp a).1
      rw [r] at l
      exact (mem_across.mp s.1).2 l.symm,
      fun e => (mem_far.mp f).2.2 u a e.symm⟩
  have z : i ∈ across G v :=
    mem_across.mpr ⟨by
      intro r
      have l := (mem_common.mp b).1
      rw [r] at l
      exact (mem_across.mp s.1).2 l.symm,fun e => (mem_far.mp f).2.2 v b e.symm⟩
  have w : i ∈ far G u v := by
    refine mem_far.mpr ⟨y,z,?_⟩
    rw [q.rot.parents h]
    intro x m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact (mem_across.mp s.swap.1).2
    exact (mem_across.mp s.1).2
  refine ⟨Diagonal.reverse y,?_,?_⟩
  · rw [far_symm]
    exact far_rotate (mem_across.mpr ⟨q.2.1,q.rot.missing h⟩) w
  exact ((squareSyzygy_flat_iff h).mp p i q).symm.trans s.2.2

noncomputable def squareSyzygyLabels (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) : Finset V := by
  classical
  exact univ.filter fun i => ∃ j k, SquareSyzygyLevel G g t i j k

local notation "P₀" => squareSyzygyLabels G g t

lemma squareSyzygy_label : i ∈ (P₀) ↔ ∃ j k, (L₀) i j k := by
  classical
  simp only [squareSyzygyLabels,mem_filter,mem_univ,true_and]

lemma SquareSyzygyLevel.neighbor (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (s : (L₀) i j k)
    (m : x ∈ common G i j) : x ∈ (P₀) := by
  obtain ⟨u,v,q⟩ := circuit_of_across h s.1
  have f := SquareSyzygyLevel.diagonal h p s.swap.flip q
  rw [q.parents h] at m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact squareSyzygy_label.mpr ⟨_,_,f.flip⟩
  exact squareSyzygy_label.mpr ⟨_,_,f.swap.flip⟩

end Conway99.Correspondence
