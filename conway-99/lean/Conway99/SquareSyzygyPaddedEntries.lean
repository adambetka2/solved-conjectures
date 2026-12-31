module

public import Conway99.SquareSyzygyBlockBalance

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

variable {h : G.IsSRGWith 99 14 1 2}
local notation "T" => squareSyzygyTriples G

local notation "Ω" => ({s // s ∈ squareSyzygyTriples G} → ℚ)
local notation "δ₀" => squareSyzygyExtend G
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ}

lemma squareSyzygy_pad_zero (h : G.IsSRGWith 99 14 1 2)
    (f : ↥(squareSyzygyFree h) → ℚ) (s : Finset V)
    (m : s ∈ squareSyzygyPaths G ∪ squareSyzygyWings h) :
    (δ₀) (squareSyzygyPad h f) s = 0 := by
  have n : s ∉ squareSyzygyFree h := fun t => (mem_sdiff.mp t).2 m
  simp [squareSyzygyExtend,squareSyzygyPad,n]

lemma squareSyzygy_pad_path (h : G.IsSRGWith 99 14 1 2)
    (f : ↥(squareSyzygyFree h) → ℚ) (m : y ∈ across G x) :
    (G₀) (squareSyzygyPad h f) x x y = 0 := by
  obtain ⟨a,b,q⟩ := circuit_of_across h m
  have t := squareSyzygy_difference h (squareSyzygyPad h f) x q
  have d : ({x,a,b} : Finset V) ∈ squareSyzygyPaths G :=
    mem_image.mpr ⟨(x,a,b),squareSyzygy_mem_sites.mpr (squareSyzygy_site_corner h q),rfl⟩
  rw [squareSyzygy_repeat,squareSyzygy_pad_zero h f _ (mem_union_left _ d),sub_zero] at t
  exact (mul_eq_zero.mp t).resolve_left (by norm_num)

lemma squareSyzygy_pad_wing (h : G.IsSRGWith 99 14 1 2)
    (f : ↥(squareSyzygyFree h) → ℚ) (e : G.Adj x a) (l : G.Adj x b)
    (d : G.Adj a b) (m : y ∈ exterior G b x a) :
    (δ₀) (squareSyzygyPad h f) {x,a,y} = 0 := by
  obtain ⟨n,k⟩ := mem_across.mp (side_apart h l e d.symm m)
  have g : G.Adj b y := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp
    (mem_erase.mp (mem_erase.mp m).2).2
  have v : Corner G b x y := ⟨l.symm,g,n,k⟩
  apply squareSyzygy_pad_zero h
  apply mem_union_right
  refine mem_image.mpr ⟨(b,x,y),squareSyzygy_mem_sites.mpr v,?_⟩
  change ({x,mate h b x,y} : Finset V) = _
  rw [mate_eq h l.symm d.symm e]

lemma squareSyzygy_pad_pair (h : G.IsSRGWith 99 14 1 2)
    (f : ↥(squareSyzygyFree h) → ℚ) (e : G.Adj x a) (l : G.Adj x b)
    (d : G.Adj a b) (m : y ∈ exterior G b x a) :
    (G₀) (squareSyzygyPad h f) x a y = 0 := by
  have p := m
  rw [exterior,erase_right_comm] at p
  obtain ⟨z,⟨t,g⟩,_⟩ := other_corner h d.symm l.symm e.symm p
  have r : z ∈ exterior G a x b := by rwa [exterior,erase_right_comm]
  have u := m
  have v := r
  simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at u v
  have q : circuit G a b y z := ⟨u.1.symm,v.1.symm,d,u.2.2,g,v.2.2.symm⟩
  have k := squareSyzygy_difference h (squareSyzygyPad h f) x q
  rw [squareSyzygy_pad_wing h f e l d m,squareSyzygy_pad_wing h f l e d.symm r,sub_zero] at k
  exact (mul_eq_zero.mp k).resolve_left (by norm_num)

theorem squareSyzygy_pad_sites (h : G.IsSRGWith 99 14 1 2)
    (f : ↥(squareSyzygyFree h) → ℚ) (r : Cells.Root G x false) :
    squareSyzygyRead r ((G₀) (squareSyzygyPad h f) x) = 0 := by
  funext w
  rcases w with y|⟨i,y⟩
  · exact squareSyzygy_pad_path h f y.2
  exact squareSyzygy_pad_pair h f (r.touch i false) (r.touch i true) (r.flip i false) y.2

end Conway99.Correspondence
