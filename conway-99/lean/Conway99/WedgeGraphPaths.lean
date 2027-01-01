module

public import Conway99.WedgeGraphRank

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

inductive AcrossWalk (h : G.IsSRGWith 99 14 1 2) (i j : V) : ℕ → V → V → Prop
  | start : AcrossWalk h i j 0 i j
  | more {n u v x} : AcrossWalk h i j n u v → Corner G x u v →
      AcrossWalk h i j (n+1) (mate h x u) (mate h x v)

def WedgeReturn (h : G.IsSRGWith 99 14 1 2) (c s : ℚ) (U : Finset (V × V)) : Prop :=
  ∀ i j, j ∈ across G i →
    (∃ n u v, AcrossWalk h i j n u v ∧ ((u,v) ∈ U ∨ (v,u) ∈ U)) ∨
    (∃ n, AcrossWalk h i j n i j ∧ c^n ≠ 1) ∨ (∃ n, AcrossWalk h i j n j i ∧ c^n ≠ s)

def WedgeLossBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsSRGWith 99 14 1 2) (U : Finset (V × V)),
    (WedgeReturn h 1 (-1) U → wedgeDualLoss h ≤ U.card) ∧
    (WedgeReturn h (-1) 1 U → wedgeShiftLoss h ≤ U.card)

lemma WedgeTurn.walk {h : G.IsSRGWith 99 14 1 2} (p : WedgeTurn h c Y) {n : ℕ}
    (a : AcrossWalk h i j n u v) : Y u v = c^n * Y i j := by
  induction a with
  | start => simp
  | more _ t r => rw [p t,r,pow_succ]; ring

lemma wedge_return_rank {h : G.IsSRGWith 99 14 1 2} {s : ℚ}
    {U : Finset (V × V)} (a : WedgeReturn h c s U) (n : c ≠ 0)
    (W : Submodule ℚ (Matrix V V ℚ))
    (p : ∀ X ∈ W, WedgeTurn h c X ∧ (∀ i j, X j i = s * X i j) ∧
      ∀ i j, j ∉ across G i → X i j = 0) : finrank ℚ W ≤ U.card := by
  let f : W →ₗ[ℚ] (↥U → ℚ) :=
    { toFun := fun X t => X.val t.val.1 t.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr ?_
    rintro ⟨X,m⟩ z
    obtain ⟨t,d,e⟩ := p X m
    have r (i j : V) (b : (i,j) ∈ U) : X i j = 0 := congrFun z ⟨(i,j),b⟩
    apply Subtype.ext
    ext i j
    change X i j = 0
    by_cases b : j ∈ across G i
    · rcases a i j b with ⟨k,u,v,w,l⟩ | ⟨k,w,l⟩ | ⟨k,w,l⟩
      · have q : X u v = 0 := by
          rcases l with l | l
          · exact r _ _ l
          rw [d v u,r v u l,mul_zero]
        rw [t.walk w] at q
        exact (mul_eq_zero.mp q).resolve_left (pow_ne_zero _ n)
      · have q := t.walk w
        exact (mul_eq_zero.mp (show (c^k-1) * X i j = 0 by rw [sub_mul,one_mul,← q,sub_self])).resolve_left
          (sub_ne_zero.mpr l)
      · have q := t.walk w
        rw [d] at q
        exact (mul_eq_zero.mp (show (c^k-s) * X i j = 0 by rw [sub_mul,q,sub_self])).resolve_left
          (sub_ne_zero.mpr l)
    exact e i j b
  have b := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [Module.finrank_pi,Fintype.card_coe] using b

lemma same_exchange (h : G.IsSRGWith 99 14 1 2) (p : X ∈ sameSquares G) (e : G.Adj x y) :
    commutator G X x y = 0 := by
  obtain ⟨s,d,k,r⟩ := (same_iff h).mp p
  let a : G.Dart := ⟨(x,y),e⟩
  have m : (∑ b ∈ (parallel G).neighborFinset a, X a.snd b.fst) =
      ∑ b ∈ (parallel G).neighborFinset a, X a.fst b.snd := by
    refine sum_congr rfl fun b j => ?_
    have q : circuit G a.fst a.snd b.snd b.fst :=
      square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp j)
    exact (r q).symm
  have t := exterior_load h a.symm (X a.fst)
  rw [tip_flip] at t
  change (∑ u ∈ exterior G a.snd a.fst (tip h a), X a.fst u) =
    (∑ u ∈ G.neighborFinset a.snd, X a.fst u) - X a.fst a.fst - X a.fst (tip h a) at t
  rw [parallel_sum h (tip_left h a) (tip_right h a) (X a.snd),
    parallel_sum_snd h (tip_left h a) (tip_right h a) (X a.fst),exterior_load,t,d,d,
    k (tip_right h a),k (tip_left h a)] at m
  simp only [sub_zero] at m
  rw [commutator_apply,Matrix.sub_apply,symm_adj s,sub_eq_zero,
    _root_.SimpleGraph.mul_adjMatrix_apply,_root_.SimpleGraph.mul_adjMatrix_apply]
  exact m

theorem wedge_loss_bound : WedgeLossBound := by
  intro V _ _ G _ h U
  constructor
  · intro a
    refine wedge_return_rank a one_ne_zero _ ?_
    rintro _ ⟨⟨X,p,rfl⟩,q⟩
    obtain ⟨s,_,_,_⟩ := (same_iff h).mp p
    have u : (commutator G X)ᵀ = -commutator G X := by
      rw [commutator_apply,transpose_sub,transpose_mul,transpose_mul,s.eq,
        TriangleForest.adjMatrix_transpose,neg_sub]
    refine ⟨wedge_read_ker.mp q,fun i j => ?_,fun i j n => ?_⟩
    · change (commutator G X)ᵀ i j = _
      rw [u,Matrix.neg_apply,neg_one_mul]
    by_cases v : i = j
    · subst j
      rw [commutator_apply,Matrix.sub_apply,symm_adj s,sub_self]
    exact same_exchange h p (by_contra fun b => n (mem_across.mpr ⟨v,b⟩))
  intro a
  refine wedge_return_rank a (by norm_num) _ ?_
  rintro _ ⟨⟨X,p,rfl⟩,q⟩
  change Opposed G X at p
  refine ⟨wedge_read_ker.mp q,fun i j => ?_,fun i j n => ?_⟩
  · rw [(shift_symm (G := G) p.symm).apply i j,one_mul]
  by_cases v : i = j
  · subst j
    exact p.shift_diag _
  exact p.shift_edge h (by_contra fun b => n (mem_across.mpr ⟨v,b⟩))

theorem wedge_interval (h : G.IsSRGWith 99 14 1 2) (U : Finset (V × V))
    (p : WedgeReturn h 1 (-1) U) (t : 1612 ≤ wedgeDualRank h)
    (u : wedgeDualRank h + U.card ≤ 1711) :
    301 ≤ finrank ℚ (squareSpace G) ∧ finrank ℚ (squareSpace G) ≤ 400 := by
  have a := (wedge_loss_bound h U).1 p
  exact ⟨wedge_lower h (.inl (by omega)),wedge_upper h (.inl t)⟩

end Conway99.Correspondence
