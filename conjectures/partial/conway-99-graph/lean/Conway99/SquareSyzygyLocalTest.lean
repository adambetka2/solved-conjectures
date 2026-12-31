module

public import Conway99.SquareSyzygyWingSums

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X : Matrix V V ℚ} {w c d l r : V}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G

local notation "Ω" => ({s // s ∈ squareSyzygyTriples G} → ℚ)
local notation "δ₀" => squareSyzygyExtend G
local notation "G₀" => squareSyzygyGradient G
local notation "Z₀" => squareSyzygySlice G
local notation "Σ₀" => squareSyzygySide G
local notation "C₀" => squareSyzygyWedges G
local notation "S₀" => squareSyzygyEdgeSums G
local notation "N₁" => squareSyzygyNormalized G univ
local notation "D₂" => squareSyzygyDual G univ
variable {g : ↥(squareSyzygyTriples G) → ℚ}

theorem squareSyzygy_local_test_flat (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ D₂) (s : ∀ i, SquareSyzygyLocal G i ((G₀) g i))
    (k : ∀ ⦃i j l⦄, G.Adj i j → G.Adj i l → G.Adj j l → (S₀) g i j = (S₀) g i l) :
    g ∈ LinearMap.ker (G₀) := by
  apply LinearMap.mem_ker.mpr
  funext i
  have t : (G₀) g i ∈ M := squareSyzygy_focus h p (mem_univ i)
  apply squareSyzygy_local_recovery h t (s i)
  intro j e
  obtain ⟨l,a,b⟩ := triangle h e
  have d := squareSyzygy_local_difference h p s e a b
  rw [k e a b,sub_self,squareSyzygy_wedges_signed h g e] at d
  change 0 = 3 * (2 * ((G₀) g i * (A)) j i) at d
  linarith

def SquareSyzygyIndex (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (w : V × V × V) : Prop :=
  w.1 ∉ H ∨ (w.2.1 ∈ across G w.1 ∧ w.2.2 ∈ across G w.1 ∧
    w.2.2 ∈ across G w.2.1)

def squareSyzygyOutside (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) : (↥(squareSyzygyTriples G) → ℚ) →ₗ[ℚ]
    ({w // SquareSyzygyIndex G H w} → ℚ) where
  toFun g w := 2 * squareSyzygyGradient G g w.val.1 w.val.2.1 w.val.2.2
  map_add' _ _ := by funext; simp [map_add,mul_add]
  map_smul' _ _ := by funext; simp [map_smul]; ring

local notation "R₀" => squareSyzygyOutside G H

theorem squareSyzygy_outside_apply (h : G.IsSRGWith 99 14 1 2)
    (g : Ω) (m : SquareSyzygyIndex G H (i,j,k)) (q : circuit G j u k v) :
    (R₀) g ⟨(i,j,k),m⟩ = (δ₀) g {i,j,k} - (δ₀) g {i,u,v} :=
  squareSyzygy_difference h g i q

lemma squareSyzygy_outside_zero (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (R₀)) (i j k : V)
    (e : i ∉ H ∨ (j ∈ across G i ∧ k ∈ across G i)) :
    (G₀) g i j k = 0 := by
  by_cases a : k ∈ across G j
  · have t : SquareSyzygyIndex G H (i,j,k) := e.imp_right fun l => ⟨l.1,l.2,a⟩
    have d : 2 * (G₀) g i j k = 0 := congrFun (LinearMap.mem_ker.mp p) ⟨(i,j,k),t⟩
    linarith
  have v : Opposed G ((G₀) g i) := (sign_proj h).map_mem _
  by_cases r : j = k
  · rw [r,v.diag]
  exact v.edge (by_contra fun z => a (mem_across.mpr ⟨r,z⟩))

lemma squareSyzygy_gradient_outside (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) : LinearMap.ker (squareSyzygyGradient G) ≤
      LinearMap.ker (squareSyzygyOutside G H) := by
  intro g p
  apply LinearMap.mem_ker.mpr
  funext w
  change 2 * squareSyzygyGradient G g w.val.1 w.val.2.1 w.val.2.2 = 0
  rw [LinearMap.mem_ker.mp p,Pi.zero_apply,Matrix.zero_apply,mul_zero]

end Conway99.Correspondence
