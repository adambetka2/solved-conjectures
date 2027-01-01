module

public import Conway99.BalancedPathRank
public import Conway99.ColumnRecovery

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

def commutingBalance (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  balancedSpace G ⊓ LinearMap.ker (commutator G)

omit [DecidableEq V] in
lemma commuting_pair (p : X ∈ commutingBalance G) : A * X = X * A :=
  sub_eq_zero.mp p.2

lemma commuting_twice (h : G.IsSRGWith 99 14 1 2) (p : X ∈ commutingBalance G) :
    L (L X) = (49 : ℚ) • X := by
  have t := balanced_decomposition h p.1
  rwa [show K X = 0 from p.2,map_zero,add_zero] at t

theorem commuting_shift (h : G.IsSRGWith 99 14 1 2) (p : X ∈ commutingBalance G) :
    L X ∈ faceRelations G := by
  have t : Balanced G X := p.1
  have r := shift_symm (G := G) t.symm
  have i : closeProjection G X = 0 := (close_zero_iff t.symm).mpr ⟨t.diag,t.edge⟩
  refine ⟨⟨⟨⟨r,(close_zero_iff r).mpr ⟨t.shift_diag,fun _ _ => t.shift_edge h⟩⟩,
    LinearMap.mem_ker.mpr ?_⟩,LinearMap.mem_ker.mpr ?_⟩,LinearMap.mem_ker.mpr ?_⟩
  · ext a b
    by_cases n : b ∈ Diagonal.across G a
    · obtain ⟨u,v,c⟩ := circuit_of_across h n
      rw [sign_circuit h _ c,r.apply a b,r.apply u v,t.equal c,Matrix.zero_apply]
      ring
    rw [sign_apply,ite_eq_right n,Matrix.zero_apply]
  · rw [LinearMap.comp_apply,commuting_twice h p,map_smul,i,smul_zero]
  apply LinearMap.ext
  rintro ⟨Y,q⟩
  change (L X * Y).trace = 0
  rw [shift_pairing,show L Y = 0 from q.1.2,Matrix.mul_zero,trace_zero]

theorem commuting_relation (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (commutingBalance G) ≤ Module.finrank ℚ (faceRelations G) := by
  have a : (commutingBalance G).map L ≤ faceRelations G := by
    rintro _ ⟨Y,p,rfl⟩
    exact commuting_shift h p
  have z : commutingBalance G ⊓ LinearMap.ker L = ⊥ := by
    refine bot_unique ?_
    rintro Y ⟨p,q⟩
    have d := commuting_twice h p
    rw [show L Y = 0 from q,map_zero,eq_comm,smul_eq_zero] at d
    exact (Submodule.mem_bot ℚ).mpr (d.resolve_left (by norm_num))
  have b := restrict_rank (commutingBalance G) L
  rw [z,finrank_bot,add_zero] at b
  rw [← b]
  exact Submodule.finrank_mono a

theorem commuting_residual (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) + Module.finrank ℚ (silent G) +
      Module.finrank ℚ (commutingBalance G) ≤
        Module.finrank ℚ (balancedSpace G) + 231 + Module.finrank ℚ (edgeKernel G) := by
  obtain ⟨c⟩ := corners_exist G
  have i : residual c ⊓ commutingBalance G = ⊥ :=
    bot_unique fun _ t => (Submodule.mem_bot ℚ).mpr (residual_commuting h t.1 t.2.2)
  have f := Submodule.finrank_sup_add_finrank_inf_eq (residual c) (commutingBalance G)
  rw [i,finrank_bot] at f
  have a := Submodule.finrank_mono
    (sup_le (residual_le_balanced h c) (show commutingBalance G ≤ balancedSpace G from inf_le_left))
  have b := residual_exact h c
  omega

theorem commuting_contributions (h : G.IsSRGWith 99 14 1 2) :
    67 + Module.finrank ℚ (silent G) + Module.finrank ℚ (faceRelations G) +
      Module.finrank ℚ (commutingBalance G) ≤
        Module.finrank ℚ (balancedSpace G) + 2 * Module.finrank ℚ (edgeKernel G) := by
  have a := commuting_residual h
  have b := face_relation_bound h
  omega

theorem commuting_double (h : G.IsSRGWith 99 14 1 2) :
    43 + Module.finrank ℚ (silent G) + 2 * Module.finrank ℚ (commutingBalance G) ≤
      Module.finrank ℚ (balancedSpace G) := by
  have a := commuting_contributions h
  have b := commuting_relation h
  have c := surplus_kernel h
  omega

end Conway99.Correspondence
