module

public import Conway99.WindowFaces

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest Module

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v : V} {W : Matrix V V ℚ}

def measureTurns (c : Corners G) (s : Finset (Face G)) :
    Matrix V V ℚ →ₗ[ℚ] (↥s → ℚ) where
  toFun W L := W (c.x L.val) (c.y L.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def remoteTurns (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {W | W ∈ turns G ∧ ∀ i j, (G.Adj x i ∨ G.Adj y i) → W i j = 0}
  add_mem' := fun p q => ⟨(turns G).add_mem p.1 q.1,fun i j a => by
    rw [Matrix.add_apply,p.2 i j a,q.2 i j a,add_zero]⟩
  zero_mem' := ⟨(turns G).zero_mem,fun _ _ _ => rfl⟩
  smul_mem' := fun c _ p => ⟨(turns G).smul_mem c p.1,fun i j a => by
    rw [Matrix.smul_apply,p.2 i j a,smul_zero]⟩

def remoteRotations (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  (remoteTurns G x y).map (boundary G)

lemma turn_triangle_zero (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    (p : W ∈ turns G) (L : Face G) (f : W (c.x L) (c.y L) = 0)
    (i j : V) (m : i ∈ L.val) (n : j ∈ L.val) : W i j = 0 := by
  obtain ⟨a,b,d⟩ := c.sides L
  have q : Opposed G (commutator G W) := by
    rw [← (turns_signs h p).1]
    exact (turns_signs h p).2.1
  have g : W (c.y L) (c.z L) = 0 := (same_turn h p.1 q a b d).symm.trans f
  have k : W (c.z L) (c.x L) = 0 := (same_turn h p.1 q d a.symm b.symm).symm.trans g
  have r (i j) (w : W i j = 0) : W j i = 0 := by rw [skew_apply p.1,w,neg_zero]
  have z (i) : W i i = 0 := p.1.2 (G.loopless.irrefl i)
  simp only [c.points L,mem_insert,mem_singleton] at m n
  rcases m with rfl|rfl|rfl <;> rcases n with rfl|rfl|rfl <;>
    first | exact z _ | exact f | exact g | exact k | exact r _ _ f | exact r _ _ g | exact r _ _ k

lemma measure_forces_remote (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (x y : V) :
    turns G ⊓ LinearMap.ker (measureTurns c (windowFaces G x y)) ≤ remoteTurns G x y := by
  rintro W ⟨p,q⟩
  refine ⟨p,fun i j a => ?_⟩
  by_cases b : G.Adj i j
  · obtain ⟨k,d,e⟩ := Diagonal.triangle h b
    let L : Face G := ⟨{i,j,k},_root_.SimpleGraph.mem_cliqueFinset_iff.mpr
      (_root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨b,d,e⟩)⟩
    have m : L ∈ windowFaces G x y := by
      simp only [windowFaces,mem_union,nearFaces,mem_filter,mem_univ,true_and,Diagonal.hit_pos]
      exact a.imp (fun g => ⟨i,by simp [L],g⟩) (fun g => ⟨i,by simp [L],g⟩)
    have t : measureTurns c (windowFaces G x y) W = 0 := q
    exact turn_triangle_zero h c p L (congrFun t ⟨L,m⟩) i j (by simp [L]) (by simp [L])
  exact p.1.2 b

lemma remote_measured (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (x y : V) :
    remoteTurns G x y ⊓ LinearMap.ker (measureTurns c (windowFaces G x y)ᶜ) = ⊥ := by
  apply bot_unique
  rintro W ⟨⟨p,r⟩,q⟩
  apply (Submodule.mem_bot ℚ).mpr
  ext i j
  by_cases b : G.Adj i j
  · obtain ⟨k,d,e⟩ := Diagonal.triangle h b
    let L : Face G := ⟨{i,j,k},_root_.SimpleGraph.mem_cliqueFinset_iff.mpr
      (_root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨b,d,e⟩)⟩
    by_cases m : L ∈ windowFaces G x y
    · simp only [windowFaces,mem_union,nearFaces,mem_filter,mem_univ,true_and,Diagonal.hit_pos] at m
      have z (t) (l : t ∈ L.val) (u : G.Adj x t ∨ G.Adj y t) : W i j = 0 := by
        have a : W j k = W i j := (same_turn h p.1 (by
          rw [← (turns_signs h p).1]
          exact (turns_signs h p).2.1) b d e).symm
        simp only [L,mem_insert,mem_singleton] at l
        rcases l with rfl|rfl|rfl
        · exact r _ _ u
        · exact a.symm.trans (r _ _ u)
        · rw [← a,skew_apply p.1,r _ _ u,neg_zero]
      exact m.elim (fun ⟨t,l,v⟩ => z t l (Or.inl v)) (fun ⟨t,l,v⟩ => z t l (Or.inr v))
    have s : measureTurns c (windowFaces G x y)ᶜ W = 0 := q
    exact turn_triangle_zero h c p L (congrFun s ⟨L,mem_compl.mpr m⟩) i j
      (by simp [L]) (by simp [L])
  exact p.1.2 b

theorem remote_turn_rank (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    finrank ℚ (remoteTurns G x y) = 80 := by
  obtain ⟨c⟩ := corners_exist G
  have r := restrict_rank (turns G) (measureTurns c (windowFaces G x y))
  have s := restrict_rank (remoteTurns G x y) (measureTurns c (windowFaces G x y)ᶜ)
  have f := (turns G |>.map (measureTurns c (windowFaces G x y))).finrank_le
  have g := (remoteTurns G x y |>.map (measureTurns c (windowFaces G x y)ᶜ)).finrank_le
  have t := Submodule.finrank_mono (measure_forces_remote h c x y)
  rw [remote_measured h,finrank_bot] at s
  rw [turns_dimension h] at r
  rw [finrank_pi,Fintype.card_coe,window_faces_count h e] at f
  rw [finrank_pi,Fintype.card_coe,window_outside_count h e] at g
  omega

theorem remote_rotation_rank (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    finrank ℚ (remoteRotations G x y) = 80 := by
  have k : remoteTurns G x y ⊓ LinearMap.ker (boundary G) = ⊥ := by
    apply bot_unique
    rintro W ⟨p,q⟩
    have t : boundary G W = 0 := q
    rw [(turns_signs h p.1).1] at t
    exact (Submodule.mem_bot ℚ).mpr (skew_commuting_zero h p.1.1 t)
  have f := restrict_rank (remoteTurns G x y) (boundary G)
  rwa [k,finrank_bot,add_zero,remote_turn_rank h e] at f

theorem remote_hidden (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    remoteRotations G x y ≤ windowHidden G x y := by
  rintro Y ⟨W,p,rfl⟩
  apply window_hidden_iff.mpr
  refine ⟨(turns_signs h p.1).2,fun i j a b => ?_⟩
  have r (u : V) : W u j = 0 := by rw [skew_apply p.1.1,p.2 j _ b,neg_zero]
  rw [(turns_signs h p.1).1,commutator_apply,Matrix.sub_apply]
  simp [Matrix.mul_apply,p.2 i _ a,r]

noncomputable def windowExcess (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  finrank ℚ ((windowHidden G x y).map (remoteRotations G x y).mkQ)

noncomputable def windowDeficit (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  263 - finrank ℚ ((squareSpace G).map (windowRead G x y))

theorem window_hidden_rank (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    finrank ℚ (windowHidden G x y) = 80 + windowExcess G x y := by
  have t := restrict_rank (windowHidden G x y) (remoteRotations G x y).mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (remote_hidden h x y),remote_rotation_rank h e] at t
  exact t.symm.trans (Nat.add_comm _ _)

theorem window_identity (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    finrank ℚ (squareSpace G) + windowDeficit G x y = 343 + windowExcess G x y := by
  have t := restrict_rank (squareSpace G) (windowRead G x y)
  change _ + finrank ℚ (windowHidden G x y) = _ at t
  rw [window_hidden_rank h e] at t
  have r := window_rank h e
  unfold windowDeficit
  omega

theorem window_targets (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj u v) (d : windowDeficit G x y ≤ 42) (f : windowExcess G u v ≤ 57) :
    301 ≤ finrank ℚ (squareSpace G) ∧ finrank ℚ (squareSpace G) ≤ 400 := by
  have b := window_identity h e
  have g := window_identity h a
  omega

end Conway99.Correspondence
