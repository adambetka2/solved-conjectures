module

public import Conway99.SquareSyzygyClawChart

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}

variable {S : Finset V} {w c d l r : V}
local notation "δ₀" => squareSyzygyExtend G
local notation "I₀" => SquareSyzygyClaw G g t
local notation "F₀" => SquareSyzygyFlag G g t
local notation "S₀" => squareSyzygySource G
local notation "W₀" => squareSyzygyClaws G g t
local notation "c₀" => squareSyzygyCenter G g t
variable {X Y Z : ↥(squareSyzygyClaws G g t)}
open scoped Classical
local notation "B₀" => squareSyzygyClawGraph G g t
local notation "A₀" => @squareSyzygyAux V _ _ G _ g t
variable {h : G.IsSRGWith 99 14 1 2}

noncomputable def squareSyzygyLevelRows (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :=
  (squareSyzygyFree h).filter fun S => squareSyzygyExtend G g S = t

local notation "T₀" => squareSyzygyLevelRows h g t

lemma squareSyzygy_keep_value (S : ↥(squareSyzygyFree h)) :
    (δ₀) g S.val = squareSyzygyKeep h g S := by
  change (if a : S.val ∈ squareSyzygyTriples G then g ⟨S.val,a⟩ else 0) = _
  rw [dite_eq_left (mem_sdiff.mp S.property).1]
  rfl

theorem squareSyzygy_level_size (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :
    squareSyzygyFreeSize h g t = ((squareSyzygyLevelRows h g t).card : ℤ) := by
  rw [squareSyzygyFreeSize,sum_boole]
  congr 1
  apply card_bij (fun s _ => s.val)
  · intro s m
    exact mem_filter.mpr ⟨s.property,by rw [squareSyzygy_keep_value]; exact (mem_filter.mp m).2⟩
  · intro s _ u _ l
    exact Subtype.ext l
  intro s m
  let a : ↥(squareSyzygyFree h) := ⟨s,(mem_filter.mp m).1⟩
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,by rw [← squareSyzygy_keep_value]; exact (mem_filter.mp m).2⟩,rfl⟩

lemma squareSyzygy_three_points (n : i ≠ j) (u : i ≠ k) (v : j ≠ k)
    (e : ¬ G.Adj i k) : ({i,j,k} : Finset V) ∈ squareSyzygyTriples G := by
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
    card_eq_three.mpr ⟨i,j,k,n,u,v,rfl⟩⟩,?_⟩
  intro l
  exact e ((_root_.SimpleGraph.mem_cliqueFinset_iff.mp l).1
    (by simp : i ∈ (↑({i,j,k} : Finset V) : Set V)) (by simp) u)

theorem SquareSyzygyClaw.row (h : G.IsSRGWith 99 14 1 2) (p : (I₀) x S) :
    S ∈ squareSyzygyLevelRows h g t := by
  obtain ⟨i,j,k,n,u,v,rfl⟩ := card_eq_three.mp p.1
  have a := p.2.2.1 i (by simp) j (by simp)
  have b := p.2.2.1 i (by simp) k (by simp)
  have c := p.2.2.1 j (by simp) k (by simp)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨squareSyzygy_three_points n u v b,
    squareSyzygy_free_before h (mem_across.mpr ⟨n,a⟩) (mem_across.mpr ⟨u,b⟩)
      (mem_across.mpr ⟨v,c⟩)⟩,p.2.2.2⟩

theorem SquareSyzygyFlag.row (h : G.IsSRGWith 99 14 1 2) (p : (F₀) x a y) :
    ({x,a,y} : Finset V) ∈ squareSyzygyLevelRows h g t := by
  obtain ⟨n,e⟩ := mem_across.mp p.2.1
  obtain ⟨u,q⟩ := mem_across.mp p.2.2.1
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨squareSyzygy_three_points p.1.ne n u e,?_⟩,p.2.2.2.2⟩
  intro l
  rcases mem_union.mp l with l|l
  · exact e (mem_common.mp (squareSyzygy_path_shape l q)).2.symm
  rw [insert_comm,show ({x,y} : Finset V) = {y,x} from pair_comm x y,
    insert_comm a y,show ({a,x} : Finset V) = {x,a} from pair_comm a x] at l
  obtain ⟨b,m,r⟩ := squareSyzygy_wing_shape h l
  exact p.2.2.2.1 b m r

end Conway99.Correspondence
