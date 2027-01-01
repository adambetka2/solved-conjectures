module

public import Conway99.SquareSyzygyRawSites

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

local notation "K" => squareSyzygyStar G x

local notation "Q₀" => signs G ⊓ LinearMap.ker (squareSyzygyBlock G x)

lemma squareSyzygy_end_ne (r : R) (p : SquareSyzygySite r)
    (e : G.Adj x u) : u ≠ squareSyzygyEnd r p := by
  intro t
  exact (mem_across.mp (squareSyzygy_end_far r p)).2 (t ▸ e)

lemma squareSyzygy_chord (r : R) (p : SquareSyzygySite r) :
    ∃ u v, circuit G (squareSyzygyLabel r p) u (squareSyzygyEnd r p) v ∧
      G.Adj x u ∧ (G.Adj x v ∨ ∀ j, u ≠ squareSyzygyLabel r j) := by
  rcases p with y|⟨i,y⟩
  · obtain ⟨u,v,q⟩ := circuit_of_across r.h y.2
    exact ⟨u,v,q,q.2.2.1,Or.inl q.2.2.2.2.2.symm⟩
  have t := y.2
  have m : y.val ∈ exterior G (r.pt i true) (r.pt i false) x := by
    rwa [exterior,erase_right_comm]
  obtain ⟨v,⟨l,d⟩,_⟩ := other_corner r.h (r.flip i true) (r.touch i true).symm
    (r.touch i false).symm m
  simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at t l
  exact ⟨_,v,⟨t.1.symm,l.2.1.symm,r.flip i false,t.2.2,d,l.2.2.symm⟩,
    r.touch i true,Or.inr fun j => squareSyzygy_label_true r j i⟩

lemma squareSyzygy_raw_impulse (r : R) (p : SquareSyzygySite r) :
    ∃ X ∈ (Q₀), ∀ q, squareSyzygyRead r X q = if p = q then 1 else 0 := by
  obtain ⟨u,v,t,a,b⟩ := squareSyzygy_chord r p
  let L := squareSyzygyLabel r
  let E := squareSyzygyEnd r
  refine ⟨impulse (L p) (E p) u v,⟨impulse_signs r.h t,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · ext i j
    have d (k : ↥(across G x)) : u ≠ k.val :=
      fun w => (mem_across.mp k.2).2 (w ▸ a)
    change impulse (L p) (E p) u v i j = 0
    simp [impulse,L,squareSyzygy_label_ne r p i.2,squareSyzygy_label_ne r p j.2,d]
  intro q
  have k : ¬ (u = L q ∧ v = E q) :=
    fun m => b.elim (fun e => squareSyzygy_end_ne r q e m.2) (fun d => d q m.1)
  have f : (L p = L q ∧ E p = E q) ↔ p = q :=
    ⟨fun z => squareSyzygy_site_inj r z.1 z.2,by rintro rfl; exact ⟨rfl,rfl⟩⟩
  have w : E p ≠ L q := Ne.symm (squareSyzygy_label_ne r q (squareSyzygy_end_far r p))
  have g : u ≠ E q := squareSyzygy_end_ne r q a
  change impulse (L p) (E p) u v (L q) (E q) = _
  simp only [impulse,Matrix.sub_apply,Matrix.add_apply,Matrix.single_apply,k,f,w,g,
    false_and,and_false,ite_false,add_zero,sub_zero]

theorem squareSyzygy_raw_onto (r : R) : (Q₀).map (squareSyzygyRead r) = ⊤ := by
  classical
  choose Y m e using squareSyzygy_raw_impulse r
  apply top_unique
  intro f _
  refine ⟨∑ i, f i • Y i,Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (m i)),?_⟩
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,e]
  simp

end Conway99.Correspondence
