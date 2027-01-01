module

public import Conway99.EdgeSection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

lemma turn_decomposition (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    primitive c ⊔ (turns G).map (boundary G) = squareSpace G ∧
    Module.finrank ℚ (primitive c) + 231 = Module.finrank ℚ (squareSpace G) := by
  have p : primitive c ⊔ (turns G).map (boundary G) ≤ squareSpace G := by
    refine sup_le inf_le_left ?_
    rintro _ ⟨W,q,rfl⟩
    exact (turns_signs h q).2
  have z : primitive c ⊓ (turns G).map (boundary G) = ⊥ := by
    apply bot_unique
    rintro _ ⟨s,⟨W,t,rfl⟩⟩
    have d := (turns_signs h t).1
    change boundary G W ∈ primitive c at s
    rw [d] at s
    exact (Submodule.mem_bot ℚ).mpr (d.trans (cyclic_zero h t.1 s))
  have a := Submodule.finrank_sup_add_finrank_inf_eq (primitive c) ((turns G).map (boundary G))
  rw [z,finrank_bot,add_zero,turns_boundary h] at a
  have b := restrict_rank (squareSpace G) (curl c)
  have f := ((squareSpace G).map (curl c)).finrank_le
  rw [Module.finrank_pi,face_count h] at f
  change _ + Module.finrank ℚ (primitive c) = _ at b
  have u := Submodule.finrank_mono p
  exact ⟨Submodule.eq_of_le_of_finrank_le p (by omega),by omega⟩

lemma square_span (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    squareSpace G ⊔ outputs G = primitive c ⊔ outputs G := by
  have t : (turns G).map (boundary G) ≤ outputs G := by
    rintro _ ⟨W,p,rfl⟩
    exact ⟨W,p.1,rfl⟩
  rw [← (turn_decomposition h c).1,sup_assoc,sup_eq_right.mpr t]

lemma residual_le_balanced (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    residual c ≤ balancedSpace G :=
  fun _ p => ⟨residual_signs h p,fun _ _ => residual_edge h p,fun _ _ _ _ => residual_equal h p⟩

lemma residual_condition (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    X ∈ residual c ↔ Balanced G X ∧ ∃ Y ∈ closeSpace G, shift G X = shift G Y := by
  refine ⟨fun p => ⟨residual_le_balanced h c p,residual_shift h p⟩,?_⟩
  rintro ⟨p,Y,m,e⟩
  refine ⟨?_,LinearMap.mem_ker.mpr ?_⟩
  · have t := relative_signs h p m e
    rw [square_span h c] at t
    exact t
  apply LinearMap.ext
  rintro ⟨_,⟨W,q,rfl⟩⟩
  exact p.perpendicular h q

theorem residual_exact (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    Module.finrank ℚ (residual c) + 231 + Module.finrank ℚ (edgeKernel G) =
      Module.finrank ℚ (squareSpace G) + Module.finrank ℚ (silent G) := by
  have a := restrict_rank (primitive c ⊔ outputs G) (pairing (outputs G))
  have b := ((primitive c ⊔ outputs G).map (pairing (outputs G))).finrank_le
  rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at b
  change _ + Module.finrank ℚ (residual c) = _ at a
  have d := Submodule.finrank_sup_add_finrank_inf_eq (squareSpace G) (outputs G)
  rw [square_span h c] at d
  have r : residual c ⊔ outputs G ≤ primitive c ⊔ outputs G := sup_le inf_le_left le_sup_right
  have f := Submodule.finrank_mono r
  have t := Submodule.finrank_sup_add_finrank_inf_eq (residual c) (outputs G)
  have z : residual c ⊓ outputs G = ⊥ :=
    bot_unique ((inf_le_inf_right _ (residual_le_balanced h c)).trans (balanced_outputs h).le)
  rw [z,finrank_bot,add_zero] at t
  have u := square_outputs h
  omega

theorem primitive_exact (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    Module.finrank ℚ (primitive c) + 231 = Module.finrank ℚ (squareSpace G) :=
  (turn_decomposition h c).2

theorem square_lower (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) + Module.finrank ℚ (silent G) ≤
      Module.finrank ℚ (balancedSpace G) + 231 + Module.finrank ℚ (edgeKernel G) := by
  obtain ⟨c⟩ := corners_exist G
  have a := residual_exact h c
  have d := Submodule.finrank_mono (residual_le_balanced h c)
  omega

end Conway99.Correspondence
