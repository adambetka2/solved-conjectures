module

public import Conway99.BalancedCancellation
public import Conway99.EdgeGap

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "L" => shift G
local notation "P" => signProjection G
local notation "K" => commutator G

local notation "J" => onesMatrix V
local notation "E" => projE G
local notation "F" => projF G

lemma matching_image :
    (matchingSpace G).map P = (farMode G 3).map P ⊓ negativeImage G := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨X,p,rfl⟩
    exact ⟨⟨_,p.1,rfl⟩,Submodule.mem_comap.mp p.2⟩
  rintro _ ⟨⟨X,p,rfl⟩,q⟩
  exact ⟨X,⟨p,Submodule.mem_comap.mpr q⟩,rfl⟩

lemma matching_kernel :
    matchingSpace G ⊓ LinearMap.ker P = farMode G 3 ⊓ LinearMap.ker P := by
  refine le_antisymm (fun _ q => ⟨q.1.1,q.2⟩) ?_
  rintro X ⟨p,q⟩
  refine ⟨⟨p,Submodule.mem_comap.mpr ?_⟩,q⟩
  rw [show P X = 0 from q]
  exact Submodule.zero_mem _

lemma matching_rank :
    Module.finrank ℚ (modeImage G) + Module.finrank ℚ (matchingSpace G) =
      Module.finrank ℚ (farMode G 3) + Module.finrank ℚ (negativeImage G) := by
  have b := restrict_rank (matchingSpace G) P
  rw [matching_image,matching_kernel] at b
  have c := restrict_rank (farMode G 3) P
  have d := Submodule.finrank_sup_add_finrank_inf_eq ((farMode G 3).map P) (negativeImage G)
  unfold modeImage
  omega

theorem matching_periods (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (periodSpace G) =
      Module.finrank ℚ (negativeTests G) + Module.finrank ℚ (matchingSpace G) := by
  have a := mode_image_rank h
  have b := matching_rank (G := G)
  have c := positive_far_rank h
  have d := negative_rank h
  have e := period_rank h
  omega

theorem matching_balance (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) + 2 * Module.finrank ℚ (edgeKernel G) =
      67 + Module.finrank ℚ (silent G) + Module.finrank ℚ (negativeTests G) +
        Module.finrank ℚ (matchingSpace G) + Module.finrank ℚ (periodRadical G) := by
  have a := matching_periods h
  have b := balanced_periods h
  omega

theorem matched_period_bound : MatchedPeriodBound := by
  intro V _ _ G _ h
  exact ⟨positive_far_rank h,matching_periods h,matching_balance h⟩

theorem matching_target (h : G.IsSRGWith 99 14 1 2) :
    101 ≤ Module.finrank ℚ (balancedSpace G) ↔
      34 + 2 * Module.finrank ℚ (edgeKernel G) ≤
        Module.finrank ℚ (silent G) + Module.finrank ℚ (negativeTests G) +
        Module.finrank ℚ (matchingSpace G) + Module.finrank ℚ (periodRadical G) := by
  have a := matching_balance h
  omega

theorem matching_lower (h : G.IsSRGWith 99 14 1 2) :
    47 + Module.finrank ℚ (silent G) + Module.finrank ℚ (negativeTests G) +
      Module.finrank ℚ (matchingSpace G) + Module.finrank ℚ (pairedModes G) ≤
        Module.finrank ℚ (balancedSpace G) := by
  have a := matching_balance h
  have b := period_rank h
  have c := matching_periods h
  have d := commuting_residual h
  have e := edge_ten h
  rw [paired_rank h]
  omega

theorem matched_hundred_one (h : G.IsSRGWith 99 14 1 2)
    (p : 54 ≤ Module.finrank ℚ (silent G) + Module.finrank ℚ (negativeTests G) +
      Module.finrank ℚ (matchingSpace G) + Module.finrank ℚ (pairedModes G)) :
    101 ≤ Module.finrank ℚ (balancedSpace G) := by
  have a := matching_lower h
  omega

theorem paired_hundred_one (h : G.IsSRGWith 99 14 1 2)
    (p : 27 ≤ Module.finrank ℚ (pairedModes G)) :
    101 ≤ Module.finrank ℚ (balancedSpace G) := by
  apply matched_hundred_one h
  have a := Submodule.finrank_mono (paired_matching h)
  omega

end Conway99.Correspondence
