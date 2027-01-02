module

public import Conway99.NortonSupport

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l u v : V} {X Y W : Matrix V V ℚ} {a b c d : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "R" => pairCutFrame G
local notation "δ" => (fun i : V => (Pi.single i (1 : ℚ) : V → ℚ))
local notation "F" => pairCutForm
local notation "E₀" => extendedSquares G ⊓ mixed G
local notation "C₀" => commutator G
local notation "H" => pairCutPair
local notation "Z₀" => pairCutProbe G

local notation "B" => nortonBlock G
local notation "M" => nortonMask G
local notation "L" => nortonSchur G
local notation "w" => nortonRow G

variable {t r s : ℚ}

local notation "P" => edgeHalf G
local notation "S" => shift G

theorem norton_edge_exact (h : G.IsSRGWith 99 14 1 2) (q : t ^ 2 = 4) :
    mixed G ⊓ LinearMap.ker (L t) = edgeKernel G := by
  apply le_antisymm
  · intro X p
    exact norton_schur_close h p.1 p.2 (by linarith)
  intro X p
  exact ⟨⟨p.1.1,p.2⟩,LinearMap.mem_ker.mpr (by rw [norton_edge_action h p t,q,sub_self,zero_smul])⟩

theorem norton_generic_exact (h : G.IsSRGWith 99 14 1 2) (a : t ^ 2 ≠ 4)
    (b : t ^ 2 ≠ 16) :
    mixed G ⊓ LinearMap.ker (L t) = ⊥ := by
  apply eq_bot_iff.mpr
  intro X p
  have v := norton_schur_close h p.1 p.2 b
  have z : L t X = 0 := p.2
  rw [norton_edge_action h v] at z
  exact (smul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr a)

theorem norton_edge_rank (h : G.IsSRGWith 99 14 1 2) (q : t ^ 2 = 4) :
    finrank ℚ (nortonSpan G t) + finrank ℚ (edgeKernel G) = 2376 := by
  have e := restrict_rank (mixed G) (L t)
  rw [norton_edge_exact h q,mixed_dimension h] at e
  rw [norton_span_eq h t,e]

theorem norton_generic_rank (h : G.IsSRGWith 99 14 1 2) (a : t ^ 2 ≠ 4)
    (b : t ^ 2 ≠ 16) : finrank ℚ (nortonSpan G t) = 2376 := by
  have e := restrict_rank (mixed G) (L t)
  rw [norton_generic_exact h a b,mixed_dimension h,finrank_bot,add_zero] at e
  rw [norton_span_eq h t,e]

theorem norton_rank_formula (h : G.IsSRGWith 99 14 1 2) (t : ℚ) :
    finrank ℚ (nortonSpan G t) +
      (if t ^ 2 = 16 then finrank ℚ (squareSpace G) else
       if t ^ 2 = 4 then finrank ℚ (edgeKernel G) else 0) = 2376 := by
  by_cases a : t ^ 2 = 16
  · rw [ite_eq_left a,norton_span_rank h a]
  rw [ite_eq_right a]
  by_cases b : t ^ 2 = 4
  · rw [ite_eq_left b,norton_edge_rank h b]
  rw [ite_eq_right b,norton_generic_rank h b a,add_zero]

theorem norton_square_disjoint (h : G.IsSRGWith 99 14 1 2) (q : t ^ 2 = 16) :
    Disjoint (nortonSpan G t) (squareSpace G) := by
  rw [norton_span_eq h t,Submodule.disjoint_def]
  rintro _ ⟨X,m,rfl⟩ p
  have s : Opposed G (L t X) := p.1
  have v : L t X ∈ mixed G := p.2
  have z := (pairCut_center _).mpr (shift_centered h v.2)
  have d := (norton_row_criterion h m t).mp z
  ext i j
  rw [Matrix.zero_apply]
  by_cases n : i = j
  · subst j
    exact s.diag _
  by_cases e : G.Adj i j
  · exact s.edge e
  obtain ⟨u,v',c⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,e⟩)
  have y := norton_sides h m d c.rot t
  rw [norton_sides_rotate h c,q,(show X.IsSymm from m.1).apply i j] at y
  have b := norton_sides h m d c t
  rw [q] at b
  linarith [s.square c]

end Conway99.Correspondence
