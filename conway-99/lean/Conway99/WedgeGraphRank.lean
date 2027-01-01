module

public import Conway99.WedgeGraphTest
public import Conway99.ChannelTest

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Rigidity Diagonal CornerForms TriangleForest Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j x y z u v : V} {S T : Finset V}

variable {X Y : Matrix V V ℚ} {c : ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "L" => shift G

def sameSquares (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  LinearMap.ker (channelSwap G - LinearMap.id)

noncomputable def wedgeRead (h : G.IsSRGWith 99 14 1 2) (c : ℚ) :
    (Matrix V V ℚ) →ₗ[ℚ] (Site V → ℚ) where
  toFun X a := if Corner G a.1 a.2.1 a.2.2 then
    X (mate h a.1 a.2.1) (mate h a.1 a.2.2) - c * X a.2.1 a.2.2 else 0
  map_add' X Y := by
    funext a
    simp only [Matrix.add_apply,Pi.add_apply]
    split <;> ring
  map_smul' t X := by
    funext a
    simp only [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> ring

noncomputable def wedgeDualRank (h : G.IsSRGWith 99 14 1 2) :=
  finrank ℚ (((sameSquares G).map (commutator G)).map (wedgeRead h 1))

noncomputable def wedgeShiftRank (h : G.IsSRGWith 99 14 1 2) :=
  finrank ℚ (((signs G).map (shift G)).map (wedgeRead h (-1)))

noncomputable def wedgeDualLoss (h : G.IsSRGWith 99 14 1 2) :=
  finrank ℚ ↥(((sameSquares G).map (commutator G)) ⊓ LinearMap.ker (wedgeRead h 1))

noncomputable def wedgeShiftLoss (h : G.IsSRGWith 99 14 1 2) :=
  finrank ℚ ↥(((signs G).map (shift G)) ⊓ LinearMap.ker (wedgeRead h (-1)))

def WedgeRanks : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsSRGWith 99 14 1 2),
    finrank ℚ (squareSpace G) + wedgeDualRank h + wedgeDualLoss h = 2012 ∧
    finrank ℚ (squareSpace G) + wedgeShiftRank h + wedgeShiftLoss h = 2079

lemma wedge_read_ker {h : G.IsSRGWith 99 14 1 2} :
    Y ∈ LinearMap.ker (wedgeRead h c) ↔ WedgeTurn h c Y := by
  rw [LinearMap.mem_ker]
  constructor
  · intro p x i j a
    have r := congrFun p (x,i,j)
    change (if Corner G x i j then Y (mate h x i) (mate h x j) - c * Y i j else 0) = 0 at r
    rwa [ite_eq_left a,sub_eq_zero] at r
  intro p
  funext a
  change (if Corner G a.1 a.2.1 a.2.2 then
    Y (mate h a.1 a.2.1) (mate h a.1 a.2.2) - c * Y a.2.1 a.2.2 else 0) = 0
  split
  · next v => rw [p v,sub_self]
  rfl

lemma same_iff (h : G.IsSRGWith 99 14 1 2) :
    X ∈ sameSquares G ↔ X.IsSymm ∧ (∀ i, X i i = 0) ∧
      (∀ ⦃i j⦄, G.Adj i j → X i j = 0) ∧ ∀ ⦃i u j v⦄, circuit G i u j v → X i j = X u v := by
  rw [sameSquares,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
  constructor
  · intro a
    have q : channelFar G X = X := by rw [← channel_swap_sq h,a,a]
    have z := channel_far_props (G := G) X
    rw [q] at z
    obtain ⟨s,d,e⟩ := z
    refine ⟨s,d,e,?_⟩
    intro i u j v g
    have f := channel_swap_circuit h X g
    rw [a,s.apply u v] at f
    linarith
  rintro ⟨s,d,e,f⟩
  ext i j
  by_cases a : j ∈ across G i
  · obtain ⟨u,v,q⟩ := circuit_of_across h a
    rw [channel_swap_circuit h _ q,s.apply u v,f q]
    ring
  rw [channel_swap_close _ a]
  by_cases n : i = j
  · subst j
    exact (d i).symm
  exact (e (by_contra fun b => a (mem_across.mpr ⟨n,b⟩))).symm

lemma same_projector (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.IsProj (sameSquares G) (channelFar G - signProjection G) := by
  constructor
  · intro X
    rw [sameSquares,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
    have a : channelFar G X - signProjection G X =
        (1/2 : ℚ) • (channelFar G X + channelSwap G X) := by
      rw [channelSwap,LinearMap.sub_apply,LinearMap.smul_apply]
      module
    rw [LinearMap.sub_apply,a,map_smul,map_add,channel_swap_sq h,← channel_swap_sq h,
      channel_swap_cube h,add_comm]
  intro X p
  have a : channelSwap G X = X := sub_eq_zero.mp (LinearMap.mem_ker.mp p)
  have b : channelFar G X = X := by rw [← channel_swap_sq h,a,a]
  rw [channelSwap,LinearMap.sub_apply,LinearMap.smul_apply,b,sub_eq_self] at a
  rw [LinearMap.sub_apply,b,(smul_eq_zero.mp a).resolve_left (by norm_num),sub_zero]

lemma same_dimension (h : G.IsSRGWith 99 14 1 2) : finrank ℚ (sameSquares G) = 2079 := by
  apply rank_projector (same_projector h)
  simp only [LinearMap.sub_apply,Matrix.sub_apply,channel_far_single,sign_single h,sum_sub_distrib,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,count_across h,nsmul_eq_mul,card_univ,h.card]
  norm_num

lemma same_commute (h : G.IsSRGWith 99 14 1 2) :
    sameSquares G ⊓ LinearMap.ker (commutator G) = squareDual G := by
  ext X
  rw [Submodule.mem_inf,same_iff h,dual_iff h,LinearMap.mem_ker,commutator_apply,sub_eq_zero]
  tauto

omit [DecidableEq V] in
lemma signs_shift (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    signs G ⊓ LinearMap.ker (shift G) = squareSpace G := by
  ext X
  constructor
  · intro p
    have d : Opposed G X := p.1
    exact ⟨p.1,d.symm,p.2⟩
  intro p
  exact ⟨p.1,p.2.2⟩

theorem wedge_ranks : WedgeRanks := by
  intro V _ _ G _ h
  have a := restrict_rank (sameSquares G) (commutator G)
  have b := restrict_rank (signs G) (shift G)
  rw [same_commute h,dual_square_identity h,same_dimension h] at a
  rw [signs_shift,signs_dimension h] at b
  have c := restrict_rank ((sameSquares G).map (commutator G)) (wedgeRead h 1)
  have d := restrict_rank ((signs G).map (shift G)) (wedgeRead h (-1))
  unfold wedgeDualRank wedgeDualLoss wedgeShiftRank wedgeShiftLoss
  omega

theorem wedge_upper (h : G.IsSRGWith 99 14 1 2)
    (r : 1612 ≤ wedgeDualRank h ∨ 1679 ≤ wedgeShiftRank h) :
    finrank ℚ (squareSpace G) ≤ 400 := by
  obtain ⟨a,b⟩ := wedge_ranks h
  omega

theorem wedge_lower (h : G.IsSRGWith 99 14 1 2)
    (r : wedgeDualRank h + wedgeDualLoss h ≤ 1711 ∨ wedgeShiftRank h + wedgeShiftLoss h ≤ 1778) :
    301 ≤ finrank ℚ (squareSpace G) := by
  obtain ⟨a,b⟩ := wedge_ranks h
  omega

end Conway99.Correspondence
