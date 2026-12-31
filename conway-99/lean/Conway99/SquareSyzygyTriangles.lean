module

public import Conway99.SquareSyzygySides

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

local notation "M" => squareSpace G
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "Q" => signs G
local notation "U" => modeImage G

variable {P : Submodule ℚ (Matrix V V ℚ)}
local notation "T" => squareSyzygyTriples G
local notation "L" => squareSyzygyAt H P
local notation "B" => squareSyzygyMap G H P
local notation "B₁" => squareSyzygyMap G H (U)
local notation "B₂" => squareSyzygyMap G H (Q)

variable {X : ↥H → P}

local notation "τ" => squareSyzygyTerm H P

open Diagonal
local notation "A" => G.adjMatrix ℚ
local notation "e₀" => squareSyzygyNullity G H
local notation "c₀" => squareSyzygyCorank G H
local notation "e₁" => squareSyzygyNullity G univ
local notation "c₁" => squareSyzygyCorank G univ

variable {C : Corners G}

noncomputable def squareSyzygyFace (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) : Face G :=
  ⟨{x,y,Classical.choose (Diagonal.triangle h e)}, _root_.SimpleGraph.mem_cliqueFinset_iff.mpr
    (_root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨e,Classical.choose_spec (Diagonal.triangle h e)⟩)⟩

lemma squareSyzygy_face (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z) {s : Face G} (t : s.val = {x,y,z}) :
    squareSyzygyFace h e = s := by
  apply Subtype.ext
  obtain ⟨f,g⟩ := Classical.choose_spec (Diagonal.triangle h e)
  change ({x,y,Classical.choose (Diagonal.triangle h e)} : Finset V) = _
  rw [Diagonal.unique h e f g a b,t]

noncomputable def squareSyzygySection (h : G.IsSRGWith 99 14 1 2) (v : Face G → ℚ)
    (s : ↥(squareSyzygyTriples G)) : ℚ :=
  (∑ i ∈ s.val, ∑ j ∈ s.val, if e : G.Adj i j then v (squareSyzygyFace h e) else 0) / 72

lemma squareSyzygy_section (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) {s : Face G}
    (t : s.val = {x,y,z}) (v : Face G → ℚ) :
    squareSyzygySide G x y z (squareSyzygySection h v) = v s / 3 := by
  have r : squareSyzygyFace h e = s := squareSyzygy_face h e a b t
  have l : squareSyzygyFace h e.symm = s := squareSyzygy_face h e.symm b a
    (by rw [t,insert_comm])
  have d : (exterior G z x y).card = 12 := twelve_side h a e b.symm
  trans ∑ _ ∈ exterior G z x y, (v s + v s) / 72
  · apply sum_congr rfl
    intro i m
    obtain ⟨p,q,f,g,k⟩ := squareSyzygy_attach h e a b m
    rw [dite_eq_left k]
    have f' : ¬ G.Adj i x := fun w => f w.symm
    have g' : ¬ G.Adj i y := fun w => g w.symm
    simp [squareSyzygySection,e.ne,p,q,f,g,f',g',e,e.symm,r,l]
  rw [sum_const,d,nsmul_eq_mul]
  norm_num
  ring

theorem squareSyzygy_surjective (h : G.IsSRGWith 99 14 1 2)
    (C : Corners G) : Function.Surjective (squareSyzygyTriangles C) := by
  intro v
  refine ⟨squareSyzygySection h v,?_⟩
  funext s
  obtain ⟨e,a,b⟩ := C.sides s
  have f : s.val = {C.y s,C.z s,C.x s} := by
    rw [C.points]; ext i; simp only [mem_insert,mem_singleton]; tauto
  have g : s.val = {C.z s,C.x s,C.y s} := by
    rw [C.points]; ext i; simp only [mem_insert,mem_singleton]; tauto
  rw [squareSyzygyTriangles,LinearMap.pi_apply,LinearMap.add_apply,LinearMap.add_apply,
    squareSyzygy_section h e a b (C.points s),squareSyzygy_section h b e.symm a.symm f,
    squareSyzygy_section h a.symm b.symm e g]
  ring

theorem squareSyzygy_corank (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    231 ≤ squareSyzygyCorank G H := by
  obtain ⟨c⟩ := corners_exist G
  let f := squareSyzygyTriangles c
  have a := f.finrank_range_add_finrank_ker
  have d : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr (squareSyzygy_surjective h c)
  rw [d,finrank_top,Module.finrank_pi,face_count h] at a
  have b := (LinearMap.range (squareSyzygyMap G H (U))).finrank_quotient_add_finrank
  have v := Submodule.finrank_mono (squareSyzygy_triangles_zero (H:=H) h
    (squareSyzygy_mode h) c)
  change finrank ℚ (LinearMap.range (squareSyzygyMap G H (U))) ≤ finrank ℚ (LinearMap.ker f) at v
  unfold squareSyzygyCorank
  omega

theorem squareSyzygy_floor (h : G.IsSRGWith 99 14 1 2) (b : e₁ ≤ 4982) :
    450 ≤ m₀ :=
  squareSyzygy_lower h (by have a := squareSyzygy_corank h univ; omega)

end Conway99.Correspondence
