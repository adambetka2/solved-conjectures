module

public import Conway99.NortonEdges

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
local notation "U" => nortonProduct G
local notation "D" => nortonJoint G
local notation "T" => nortonChange G

def nortonKernel (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  mixed G ⊓ LinearMap.ker (nortonJoint G)

local notation "K" => nortonKernel G

lemma norton_extended (h : G.IsSRGWith 99 14 1 2) : K ≤ E₀ := by
  intro X p
  have m : X ∈ mixed G := p.1
  have z : D X = 0 := p.2
  have d (i : V) : X i i = 0 := by
    have e := norton_joint_diagonal h m i
    rw [z,Matrix.zero_apply] at e
    linarith
  refine ⟨pairCut_extended h m.1 d ?_,m⟩
  intro i u j v q
  have e := norton_joint_far h m d q
  rw [z,Matrix.zero_apply] at e
  exact eq_neg_of_add_eq_zero_left e.symm

lemma norton_edge_test (h : G.IsSRGWith 99 14 1 2) (p : X ∈ E₀) :
    X ∈ K ↔ ∀ ⦃i j⦄, G.Adj i j → T 23 X i j = 0 := by
  constructor
  · intro l i j e
    obtain ⟨k,a,b⟩ := Diagonal.triangle h e
    have v := norton_joint_edge h p e a b
    rw [show D X = 0 from l.2,Matrix.zero_apply] at v
    linarith
  intro l
  have m : X ∈ mixed G := p.2
  obtain ⟨-,d,-,q⟩ := residue_extension_law h ((pairCut_extension_eq h).symm ▸ p)
  refine ⟨m,LinearMap.mem_ker.mpr ?_⟩
  ext i j
  rw [Matrix.zero_apply]
  by_cases n : i = j
  · subst j
    linarith [norton_joint_diagonal h m i,d i]
  by_cases e : G.Adj i j
  · obtain ⟨k,a,b⟩ := Diagonal.triangle h e
    linarith [norton_joint_edge h p e a b,l e]
  obtain ⟨u,v,c⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,e⟩)
  rw [norton_joint_far h m d c,q c,neg_add_cancel]

theorem norton_kernel_iff (h : G.IsSRGWith 99 14 1 2) :
    X ∈ K ↔ X ∈ E₀ ∧ T 23 X ∈ squareSpace G := by
  constructor
  · intro x
    have p := norton_extended h x
    have f := norton_change_mem h 23 p
    obtain ⟨s,d,-,q⟩ := residue_extension_law h ((pairCut_extension_eq h).symm ▸ f)
    exact ⟨p,⟨s,d,(norton_edge_test h p).mp x,q⟩,f.2⟩
  rintro ⟨p,r⟩
  exact (norton_edge_test h p).mpr (show Opposed G (T 23 X) from r.1).edge

theorem norton_square_image (h : G.IsSRGWith 99 14 1 2) :
    (K).map (T 23) = squareSpace G := by
  apply le_antisymm
  · rintro _ ⟨X,p,rfl⟩
    exact ((norton_kernel_iff h).mp p).2
  intro Y p
  have e : Y ∈ E₀ := ⟨Submodule.mem_sup_left p.1,p.2⟩
  rw [← norton_change_onto h (show (0 : ℚ) < 23 by norm_num)] at e
  obtain ⟨X,q,rfl⟩ := e
  exact ⟨X,(norton_kernel_iff h).mpr ⟨q,p⟩,rfl⟩

end Conway99.Correspondence
