module

public import Conway99.NeighborModeSkew
public import Conway99.BalancedColumns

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
local notation "Γ" => pairCutOperator G
local notation "H" => pairCutPair
local notation "E₀" => extendedSquares G ⊓ mixed G
local notation "C₀" => commutator G
local notation "L₊" => pairCutFiber G 33
local notation "O" => Diagonal.across G
local notation "N" => G.neighborFinset
local notation "U" => advances G

variable {B D S T : Finset V} {x y z a₁ a₂ b₁ b₂ : V}
variable {r s : ℚ}
local notation "M₀" => neighborModeRoot G
local notation "D₀" => neighborMode G
local notation "K" => neighborModeBlock G

lemma neighborMode_shift_local (h : G.IsSRGWith 99 14 1 2)
    (l : r + s = -1) (k : r * s = -12) (p : X ∈ K x r (N x))
    (m : i ∈ N x) : columnShift G i r X ∈ localModes G s x := by
  obtain ⟨a,_,b,_⟩ := neighborMode_extended h p.1.1
  have t := congrArg Matrix.transpose (shift_centered h b)
  rw [Matrix.transpose_mul,onesMatrix_transpose,a.eq,Matrix.transpose_zero] at t
  exact ⟨column_mode h t i l k,LinearMap.mem_ker.mpr
    (funext fun j => p.2 i m j.val j.property)⟩

lemma neighborMode_local_cost (h : G.IsSRGWith 99 14 1 2)
    (l : r + s = -1) (k : r * s = -12) (x : V) :
    finrank ℚ (K x r (N x)) ≤
      13 * finrank ℚ (localModes G s x) + finrank ℚ (D₀ x r) := by
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (N x).card by rw [neighborMode_neighbors h]; decide)
  let W := K x r (N x)
  let f : W →ₗ[ℚ] (↥((N x).erase i) → localModes G s x) :=
    { toFun := fun Y j => ⟨columnShift G j.val r Y.val,neighborMode_shift_local h l k
        Y.property (mem_erase.mp j.property).2⟩
      map_add' := fun Y Z => funext fun j => Subtype.ext (map_add (columnShift G j.val r) Y.val Z.val)
      map_smul' := fun a Y => funext fun j => Subtype.ext (map_smul (columnShift G j.val r) a Y.val) }
  have d : (LinearMap.ker f).map W.subtype ≤ D₀ x r := by
    rintro _ ⟨Y,p,rfl⟩
    have a : f Y = 0 := p
    have c (j : V) (w : j ∈ (N x).erase i) : columnShift G j r Y.val = 0 :=
      congrArg Subtype.val (congrFun a ⟨j,w⟩)
    have b : ∑ j ∈ N x, columnShift G j r Y.val = 0 := by
      funext y
      rw [Finset.sum_apply]
      exact neighborMode_shift_sum Y.property.1 _ _
    have w : columnShift G i r Y.val = 0 := by
      rwa [← add_sum_erase _ _ m,sum_eq_zero c,add_zero] at b
    refine ⟨Y.property.1.1,fun j n => ?_⟩
    by_cases v : j = i
    · exact v.symm ▸ w
    exact c j (mem_erase.mpr ⟨v,n⟩)
  have a := Submodule.finrank_le (LinearMap.range f)
  rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_coe,
    card_erase_of_mem m,neighborMode_neighbors h,smul_eq_mul] at a
  have b := Submodule.finrank_mono d
  rw [Submodule.finrank_map_subtype_eq] at b
  rw [← LinearMap.finrank_range_add_finrank_ker f]
  exact Nat.add_le_add a b

theorem neighborMode_cost (h : G.IsSRGWith 99 14 1 2)
    (l : r + s = -1) (k : r * s = -12) (x : V) :
    finrank ℚ (squareSpace G) + 364 ≤
      174 + 13 * finrank ℚ (localModes G s x) + finrank ℚ (D₀ x r) := by
  have a := neighborMode_local_cost h l k x
  have b := neighborMode_skew_cost h x r
  have c := neighborMode_root_cost h x
  rw [neighborMode_extended_rank h] at c
  omega

theorem neighborMode_bounds : NeighborModeBounds := by
  intro V _ _ G _ h x
  have a := neighborMode_cost h (r := 3) (s := -4) (by norm_num) (by norm_num) x
  have b := neighborMode_cost h (r := -4) (s := 3) (by norm_num) (by norm_num) x
  rw [show finrank ℚ (localModes G (-4) x) = 30 from (local_dimensions h x).2] at a
  rw [show finrank ℚ (localModes G 3 x) = 40 from (local_dimensions h x).1] at b
  omega

theorem neighborMode_lower (h : G.IsSRGWith 99 14 1 2) (x : V) :
    89 ≤ finrank ℚ (D₀ x 3) := by
  have a := (neighborMode_bounds h x).1
  have b := square_lower_nine h
  omega

theorem neighborMode_upper (h : G.IsSRGWith 99 14 1 2)
    (t : finrank ℚ (D₀ x 3) ≤ 350 ∨ finrank ℚ (D₀ x (-4)) ≤ 220) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  have a := neighborMode_bounds h x
  omega

theorem neighborMode_cross (h : G.IsSRGWith 99 14 1 2)
    (t : finrank ℚ (D₀ x 3) ≤ 249 ∨ finrank ℚ (D₀ x (-4)) ≤ 119) :
    finrank ℚ (squareSpace G) < 450 := by
  have a := neighborMode_bounds h x
  omega

end Conway99.Correspondence
