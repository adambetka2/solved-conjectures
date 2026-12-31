module

public import Conway99.SquareSyzygyOutsideRank
public import Conway99.RootAxes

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

local notation "R" => Cells.Root G x false
variable {W : Matrix V V ℚ}

def squareSyzygyBlock (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x : V) : Matrix V V ℚ →ₗ[ℚ] Matrix ↥(across G x) ↥(across G x) ℚ where
  toFun X := Matrix.of fun i j => X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def squareSyzygyStar (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  squareSpace G ⊓ LinearMap.ker (squareSyzygyBlock G x)

local notation "K" => squareSyzygyStar G x

lemma squareSyzygy_star_iff :
    X ∈ (K) ↔ X ∈ M ∧ SquareSyzygyLocal G x X := by
  rw [squareSyzygyStar,Submodule.mem_inf,LinearMap.mem_ker]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro l a b h k
    exact congrArg (fun u => u ⟨a,h⟩ ⟨b,k⟩) l
  intro l
  ext i j
  exact l i.2 j.2

def squareSyzygySeven (r : R) : Matrix V V ℚ →ₗ[ℚ] (Fin 7 → ℚ) where
  toFun X i := (X * (A)) (r.pt i false) (r.pt i true)
  map_add' _ _ := by funext; simp only [Matrix.add_mul,Matrix.add_apply,Pi.add_apply]
  map_smul' _ _ := by funext; simp only [Matrix.smul_mul,Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply]

lemma squareSyzygy_seven_kernel (r : R) :
    (K) ⊓ LinearMap.ker (squareSyzygySeven r) = ⊥ := by
  apply bot_unique
  intro X p
  obtain ⟨m,s⟩ := squareSyzygy_star_iff.mp p.1
  apply (Submodule.mem_bot ℚ).mpr
  apply (squareSyzygy_local_test r.h m s).mpr
  intro a b e f d
  obtain ⟨i,t,rfl⟩ := r.onto _ e
  have v : (X * (A)) (r.pt i false) (r.pt i true) = 0 :=
    congrFun (LinearMap.mem_ker.mp p.2) i
  have l := unique r.h e f d (r.touch i (!t)) (r.flip i t)
  rw [l]
  cases t
  · exact v
  rw [squareSyzygy_side_skew r.h m.1 (r.flip i true)]
  change -((X * (A)) (r.pt i false) (r.pt i true)) = 0
  rw [v,neg_zero]

lemma squareSyzygy_turn_local (h : G.IsSRGWith 99 14 1 2)
    (p : W ∈ turns G) (s : ∀ i ∈ across G x, ∀ j, W i j = 0) :
    boundary G W ∈ K := by
  apply squareSyzygy_star_iff.mpr
  refine ⟨(turns_signs h p).2,?_⟩
  intro i j a b
  have t (k : V) : W k j = 0 := by rw [skew_apply p.1,s j b,neg_zero]
  rw [(turns_signs h p).1,commutator_apply,Matrix.sub_apply]
  simp [Matrix.mul_apply,t,s i a]

lemma squareSyzygy_turn_value (h : G.IsSRGWith 99 14 1 2)
    (p : W ∈ turns G) (s : ∀ i ∈ across G x, ∀ j, W i j = 0)
    (e : G.Adj x a) (f : G.Adj x b) (d : G.Adj a b) :
    (boundary G W * (A)) a b = -(12 * W a b) := by
  obtain ⟨y,l⟩ := card_pos.mp (show 0 < (exterior G b x a).card from
    (twelve_side h f e d.symm).symm ▸ (by decide : 0 < 12))
  have m := side_apart h f e d.symm l
  simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at l
  have t := squareSyzygy_star_iff.mp (squareSyzygy_turn_local h p s)
  rw [squareSyzygy_local_side h t.1 t.2 e f d m l.2.2,(turns_signs h p).1,
    commutator_apply,Matrix.sub_apply,_root_.SimpleGraph.mul_adjMatrix_apply,
    _root_.SimpleGraph.adjMatrix_mul_apply]
  have z (k : V) : W k y = 0 := by rw [skew_apply p.1,s y m,neg_zero]
  rw [sum_eq_zero (s := G.neighborFinset a) (f := fun k => W k y) (fun k _ => z k),
    sum_eq_single_of_mem b ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr l.2.2.symm)]
  · ring
  intro i n r
  by_cases q : G.Adj a i
  · have u : G.Adj y i := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp n
    have v : x ≠ i := by rintro rfl; exact (mem_across.mp m).2 u.symm
    have w : ¬ G.Adj x i := fun j => r (unique h e j q f d)
    rw [skew_apply p.1,s i (mem_across.mpr ⟨v,w⟩),neg_zero]
  exact p.1.2 q

end Conway99.Correspondence
