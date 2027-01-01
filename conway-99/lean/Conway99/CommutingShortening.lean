module

public import Conway99.CommutingColumns

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2


def rootShort (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) (n : ℕ) (p : V) :=
  rootResidues G x n ⊓ LinearMap.ker (binaryColumn p)

def rootLink (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) (n : ℕ) (p q : V) :=
  rootShort G x n p ⊓ LinearMap.ker (binaryColumn q)

theorem commuting_shortening (h : G.IsSRGWith 99 14 1 2) (m : p ∈ across G x) (n : ℕ) :
    finrank 𝔽 (rootResidues G x n) ≤ 48 + finrank 𝔽 (rootShort G x n p) := by
  have t := commuting_column_cost h m m (rootResidues G x n) le_rfl (Or.inl rfl)
  rw [commuting_site_self,far_size h m] at t
  unfold rootShort
  have u := image_dimension (rootResidues G x n) (binaryColumn p)
  omega

theorem commuting_link (h : G.IsSRGWith 99 14 1 2) (m : p ∈ across G x)
    (k : q ∈ across G x) (e : G.Adj p q) (xa : G.Adj x a) (pa : G.Adj p a)
    (qa : G.Adj q a) (n : ℕ) :
    finrank 𝔽 (rootResidues G x n) ≤ 86 + finrank 𝔽 (rootLink G x n p q) := by
  have t := commuting_column_cost (n := n) h k m (rootShort G x n p) inf_le_left
    (Or.inr ⟨e.symm,inf_le_right⟩)
  have r := commuting_shared h k m e.symm xa qa pa
  have s := commuting_shortening h m n
  have u := image_dimension (rootShort G x n p) (binaryColumn q)
  unfold rootLink
  omega

theorem commuting_partner (h : G.IsSRGWith 99 14 1 2) (m : p ∈ across G x)
    (xa : G.Adj x a) (pa : G.Adj p a) :
    ∃ q ∈ across G x, G.Adj p q ∧ G.Adj q a := by
  obtain ⟨q,pq,aq⟩ := Diagonal.triangle h pa
  exact ⟨q,mem_across.mpr ⟨fun d => (mem_across.mp m).2 (d.symm ▸ pq.symm),
    fun xq => (mem_across.mp m).1 (Diagonal.unique h aq xa.symm xq.symm pa.symm pq.symm)⟩,
    pq,aq.symm⟩

theorem commuting_link_target (h : G.IsSRGWith 99 14 1 2) (m : p ∈ across G x)
    (k : q ∈ across G x) (e : G.Adj p q) (xa : G.Adj x a) (pa : G.Adj p a)
    (qa : G.Adj q a) {n : ℕ} (d : finrank 𝔽 (rootLink G x n p q) ≤ 4) :
    finrank ℚ (commutingPairs G x) ≤ 90 ∧ finrank ℚ (squareSpace G) ≤ 550 := by
  have t := (commuting_reduction h x n).trans (commuting_link h m k e xa pa qa n)
  have u : finrank ℚ (commutingPairs G x) ≤ 90 := by omega
  exact ⟨u,commuting_threshold h u⟩

theorem commuting_link_survivors (h : G.IsSRGWith 99 14 1 2) (m : p ∈ across G x)
    (k : q ∈ across G x) (e : G.Adj p q) (xa : G.Adj x a) (pa : G.Adj p a)
    (qa : G.Adj q a) (n : ℕ) (d : 91 ≤ finrank ℚ (commutingPairs G x)) :
    43 ≤ finrank 𝔽 (rootShort G x n p) ∧ 5 ≤ finrank 𝔽 (rootLink G x n p q) := by
  have t := (commuting_reduction h x n).trans (commuting_link h m k e xa pa qa n)
  have u := (commuting_reduction h x n).trans (commuting_shortening h m n)
  omega


def shortExterior (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x p : V) :=
  rootExterior G x ⊓ LinearMap.ker (binaryColumn p)

noncomputable def shortRank (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x p : V) :=
  finrank 𝔽 ((shortExterior G x p).map (rootTests G x))

lemma commuting_impulse (h : G.IsSRGWith 99 14 1 2) (m : p ∈ across G x)
    (n : i ∈ far G x p) (e : circuit G p u i v) :
    evenImpulse p i u v ∈ rootExterior G x := by
  have t : (p,i) ∈ boundaryTurnExteriorPairs G {x} := by
    rwa [boundaryTurn_exterior_pair,commuting_outer,commuting_far m,and_iff_right m]
  have s := (mem_filter.mp t).2
  rw [commuting_outer,corners_circuit h e] at s
  refine ⟨impulse_even h e,fun j g k => ?_⟩
  have a : p ≠ j := fun r => g (s (by simp [← r]))
  have b : i ≠ j := fun r => g (s (by simp [← r]))
  have c : u ≠ j := fun r => g (s (by simp [← r]))
  have d : v ≠ j := fun r => g (s (by simp [← r]))
  simp [evenImpulse,a,b,c,d]

theorem commuting_short_variables (h : G.IsSRGWith 99 14 1 2) (m : p ∈ across G x) :
    finrank 𝔽 (shortExterior G x p) = 1020 := by
  let S := far G x p
  let L : Matrix V V 𝔽 →ₗ[𝔽] (↥S → 𝔽) :=
    { toFun := fun Z i => Z p i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have k : rootExterior G x ⊓ LinearMap.ker L = shortExterior G x p := by
    ext Z
    simp only [shortExterior,Submodule.mem_inf,LinearMap.mem_ker]
    refine and_congr_right (fun g => ⟨fun z => ?_,fun z => ?_⟩)
    · funext i
      change Z i p = 0
      by_contra n
      exact n ((g.1.1 i p).trans (congrFun z ⟨i,commuting_column_support h m g n⟩))
    funext i
    exact (g.1.1 p i.val).trans (congrFun z i.val)
  have f : (rootExterior G x).map L = ⊤ := by
    refine top_unique ?_
    intro g _
    have c : ∀ i : S, ∃ u v, circuit G p u i.val v :=
      fun i => circuit_of_across h (mem_far.mp i.property).2.1
    choose u v w using c
    let W := fun i : S => evenImpulse p i.val (u i) (v i)
    refine ⟨∑ i : S, g i • W i,Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (commuting_impulse h m i.property (w i))),?_⟩
    funext j
    change (∑ i : S, g i • W i) p j.val = g j
    unfold W
    rw [Matrix.sum_apply,sum_eq_single j]
    · rw [Matrix.smul_apply,boundaryTurn_impulse_row (w j),ite_eq_left rfl,smul_eq_mul,mul_one]
    · intro i _ n
      rw [Matrix.smul_apply,boundaryTurn_impulse_row (w i),
        ite_eq_right (fun a => n (Subtype.ext a)),smul_zero]
    · simp
  have z := image_dimension (rootExterior G x) L
  rw [k,f,finrank_top,finrank_pi,Fintype.card_coe,commuting_exterior_dimension h] at z
  have r : S.card = 51 := far_size h m
  omega

theorem commuting_short_rank (h : G.IsSRGWith 99 14 1 2) (m : p ∈ across G x) :
    shortRank G x p + finrank 𝔽 (rootShort G x 1 p) = 1020 := by
  have e : rootShort G x 1 p = shortExterior G x p ⊓ LinearMap.ker (rootTests G x) := by
    rw [rootShort,commuting_initial h,shortExterior,inf_right_comm]
  rw [shortRank,e,image_dimension,commuting_short_variables h m]

theorem commuting_short_target (h : G.IsSRGWith 99 14 1 2) (m : p ∈ across G x)
    (r : 978 ≤ shortRank G x p) :
    finrank ℚ (commutingPairs G x) ≤ 90 ∧ finrank ℚ (squareSpace G) ≤ 550 := by
  have t := (commuting_reduction h x 1).trans (commuting_shortening h m 1)
  have u := commuting_short_rank h m
  have v : finrank ℚ (commutingPairs G x) ≤ 90 := by omega
  exact ⟨v,commuting_threshold h v⟩

end Conway99.Correspondence
