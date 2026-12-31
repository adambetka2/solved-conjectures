module

public import Conway99.ResidueSquares

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "E₇" => residuePlus G
local notation "F₇" => residueMinus G
local notation "P₇" => residueForms (residuePlus G) (residueMinus G)

variable {X : Matrix V V 𝔽} {x y u v : V}

def residueRead (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V 𝔽 →ₗ[𝔽] Dual 𝔽 (↥(residueSites G) → 𝔽) where
  toFun := fun X =>
    { toFun := fun w => ∑ i, ∑ j, X i j * residueSpread G w (i,j)
      map_add' := fun w z => by simp [mul_add,sum_add_distrib]
      map_smul' := fun a w => by simp [← mul_sum,mul_left_comm _ a] }
  map_add' := fun X Y => by
    ext w
    simp [add_mul,sum_add_distrib]
  map_smul' := fun a X => by
    ext w
    simp [mul_assoc,← mul_sum]

def residueKernel (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule 𝔽 (Matrix V V 𝔽) :=
  residueForms (residuePlus G) (residueMinus G) ⊓ LinearMap.ker (residueRead G)

local notation "T₇" => residueKernel G

lemma residue_read_zero (h : G.IsSRGWith 99 14 1 2) (p : X ∈ residueRect E₇ F₇)
    {w : ↥(residueSites G) → 𝔽} (a : w ∈ residueValues G) :
    residueRead G X w = 0 := by
  obtain ⟨Y,z,q,b,c⟩ := residue_dual_lift (Submodule.mem_comap.mp a)
  refine residue_rect_induction (C := fun Z => residueRead G Z w = 0) p
    (by simp) ?_ (fun _ _ t r => by simp [t,r]) (fun _ _ t => by simp [t])
  intro u e v f
  have t := residue_orthogonal h q b e f
  simp only [c] at t
  exact t

lemma residue_read_symm (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V 𝔽)
    {w : ↥(residueSites G) → 𝔽} (a : w ∈ residueValues G) :
    residueRead G Xᵀ w = residueRead G X w := by
  obtain ⟨Y,z,q,b,c⟩ := residue_dual_lift (Submodule.mem_comap.mp a)
  have s (i j : V) : residueSpread G w (j,i) = residueSpread G w (i,j) := by
    have d := ((dual_iff h).mp q).1.apply i j
    rw [b,b] at d
    have e : z (j,i) = z (i,j) := by exact_mod_cast d
    rw [← c,← c,e]
  change ∑ i, ∑ j, X j i * residueSpread G w (i,j) = ∑ i, ∑ j, X i j * residueSpread G w (i,j)
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (X i j * ·) (s i j)

theorem residue_read_upper (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 ((P₇).map (residueRead G)) + finrank ℚ (squareSpace G) + 67 ≤ 2079 := by
  have a : (P₇).map (residueRead G) ≤ (residueValues G).dualAnnihilator := by
    rintro _ ⟨_,⟨X,p,rfl⟩,rfl⟩
    refine (Submodule.mem_dualAnnihilator _).mpr ?_
    intro w q
    change residueRead G (X + Xᵀ) w = 0
    rw [map_add,LinearMap.add_apply,residue_read_symm h X q,residue_read_zero h p q,add_zero]
  have b := Submodule.finrank_mono a
  have c := residue_values_lower h
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (residueValues G)
  rw [finrank_pi,Fintype.card_coe,residue_sites_card h] at d
  omega

theorem residue_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + 364 ≤
      (finrank 𝔽 (residueOverlap G)).choose 2 + finrank 𝔽 T₇ := by
  have a := residue_read_upper h
  have b := residue_restrict_rank P₇ (residueRead G)
  have c := residue_forms_dimension E₇ F₇
  have d := Nat.mul_le_mul (residue_mode_lower h).1 (residue_mode_lower h).2
  unfold residueOverlap residueKernel
  omega

theorem residue_target (h : G.IsSRGWith 99 14 1 2)
    (r : finrank 𝔽 (residueOverlap G) ≤ 42) (t : finrank 𝔽 T₇ ≤ 53) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  have a := residue_rank h
  have b := Nat.choose_le_choose 2 r
  rw [Nat.choose_two_right 42] at b
  omega

lemma residue_opposed (h : G.IsSRGWith 99 14 1 2) (p : X ∈ T₇)
    (q : circuit G x u y v) : X x y + X u v = 0 := by
  let f : ↥(residueSites G) → 𝔽 := fun t => if t.val = corners G (x,y) then 1 else 0
  have a : ∑ i, ∑ j, X i j * residueSpread G f (i,j) = 0 :=
    congrArg (fun w : Dual 𝔽 (↥(residueSites G) → 𝔽) => w f) (LinearMap.mem_ker.mp p.2)
  have b : ∑ r : V × V, X r.1 r.2 * residueSpread G f r = 0 := by
    rw [Fintype.sum_prod_type]
    exact a
  have e : (∑ r ∈ (separated G).filter (fun k => corners G k = corners G (x,y)),
      X r.1 r.2) = 0 := by
    rw [← b,sum_filter, separated,sum_filter]
    refine sum_congr rfl fun r _ => ?_
    by_cases m : r ∈ separated G
    · have n := (mem_filter.mp m).2
      simp [residueSpread,f,n,m]
    have n : r.2 ∉ Diagonal.across G r.1 := fun k => m (mem_filter.mpr ⟨mem_univ _,k⟩)
    simp [residueSpread,n,m]
  have d1 := q.1
  have d2 := q.2.1
  have d3 := q.2.2.1.ne
  have d4 := q.2.2.2.1.ne
  have d5 := q.2.2.2.2.1.ne
  have d6 := q.2.2.2.2.2.ne
  rw [corner_pairs h q,sum_insert (by simp [d1,d3,d6.symm]),
    sum_insert (by simp [d4.symm,d5]),sum_insert (by simp [d2]),sum_singleton] at e
  change X x y + (X y x + (X u v + X v u)) = 0 at e
  have s := residue_is_symm p.1
  rw [s.apply x y,s.apply u v] at e
  have t : (2 : 𝔽) * (X x y + X u v) = 0 := by linear_combination e
  exact (mul_eq_zero.mp t).resolve_left (by decide)

end Conway99.Correspondence
