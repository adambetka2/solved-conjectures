module

public import Conway99.ResidueReduction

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
local notation "T₇" => residueKernel G

variable {X : Matrix V V 𝔽} {x y u v : V}

local notation "S₇" => PrismRank.seidel G
local notation "A₇" => G.adjMatrix 𝔽
local notation "H₇" => residueMerged G
local notation "U₇" => residueOverlap G

variable {R W B : Matrix V V 𝔽} {z : V}

local notation "D₇" => residueArcs G

local notation "W₇" => residueWedge (residueOverlap G)
local notation "L₇" => LinearMap.mulRight 𝔽 (PrismRank.seidel G)

local notation "J₇" => residueRestrictions G

def residueSigns (G : _root_.SimpleGraph V) : Submodule 𝔽 (Matrix V V 𝔽) where
  carrier := {X | X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ ⦃i j⦄, G.Adj i j → X i j = 0) ∧
    ∀ ⦃i j k l⦄, circuit G i j k l → X i k = -X j l}
  zero_mem' := ⟨Matrix.isSymm_zero,fun _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ _ => by simp⟩
  add_mem' := by
    rintro X Y ⟨a,b,c,d⟩ ⟨p,q,r,s⟩
    exact ⟨a.add p,fun i => by rw [Matrix.add_apply,b,q,zero_add],
      fun i j e => by rw [Matrix.add_apply,c e,r e,zero_add],
      fun i j k l m => by rw [Matrix.add_apply,Matrix.add_apply,d m,s m,neg_add]⟩
  smul_mem' := by
    rintro f X ⟨a,b,c,d⟩
    exact ⟨a.smul f,fun i => by rw [Matrix.smul_apply,b,smul_zero],
      fun i j e => by rw [Matrix.smul_apply,c e,smul_zero],
      fun i j k l m => by rw [Matrix.smul_apply,Matrix.smul_apply,d m,smul_neg]⟩

def residueTrim (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End 𝔽 (Matrix V V 𝔽) where
  toFun X := Matrix.of fun i j => if G.Adj i j then 0 else X i j
  map_add' X Z := by
    ext i j
    simp only [Matrix.of_apply,Matrix.add_apply]
    split <;> simp
  map_smul' c X := by
    ext i j
    simp only [Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply]
    split <;> simp

omit [Fintype V] [DecidableEq V] in
lemma residue_trim_close (X : Matrix V V 𝔽) : residueTrim G X - X ∈ D₇ := by
  intro i j e
  change (if G.Adj i j then 0 else X i j) - X i j = 0
  rw [ite_eq_right e,sub_self]

omit [Fintype V] [DecidableEq V] in
lemma residue_trim_symm (s : X.IsSymm) : (residueTrim G X).IsSymm := by
  ext i j
  change (if G.Adj j i then 0 else X j i) = if G.Adj i j then 0 else X i j
  simp only [G.adj_comm j i,s.apply i j]

lemma residue_trim_signs (h : G.IsSRGWith 99 14 1 2) (p : X ∈ residueExtended G) :
    residueTrim G X ∈ residueSigns G := by
  obtain ⟨s,a,_,b⟩ := residue_extended_law h p
  refine ⟨residue_trim_symm s,fun i => ?_,fun i j e => ?_,fun i j k l m => ?_⟩
  · change (if G.Adj i i then 0 else X i i) = 0
    rw [a,ite_self]
  · exact ite_eq_left e
  change (if G.Adj i k then 0 else X i k) = -(if G.Adj j l then 0 else X j l)
  rw [ite_eq_right (m.missing h),ite_eq_right (m.rot.missing h),b m]

theorem residue_sign_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (residueSigns G) ≤ 2079 := by
  have t (r : ↥(residueSites G)) : ∃ p ∈ separated G, corners G p = r.val :=
    mem_image.mp r.2
  choose pick a b using t
  let f : (residueSigns G) →ₗ[𝔽] (↥(residueSites G) → 𝔽) :=
    { toFun X r := X.val (pick r).1 (pick r).2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have d : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨X,p⟩ e
    apply Subtype.ext
    ext i j
    change X i j = 0
    by_cases q : i = j
    · subst j
      exact p.2.1 i
    by_cases g : G.Adj i j
    · exact p.2.2.1 g
    obtain ⟨u,v,c⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨q,g⟩)
    have m : (i,j) ∈ separated G :=
      mem_filter.mpr ⟨mem_univ _,Diagonal.mem_across.mpr ⟨q,g⟩⟩
    let r : ↥(residueSites G) := ⟨corners G (i,j),mem_image_of_mem _ m⟩
    have o : pick r ∈ (separated G).filter (fun k => corners G k = corners G (i,j)) :=
      mem_filter.mpr ⟨a r,b r⟩
    rw [corner_pairs h c,mem_insert,mem_insert,mem_insert,mem_singleton] at o
    have z : X (pick r).1 (pick r).2 = 0 := congrFun e r
    rcases o with l | l | l | l
    · rw [l] at z
      exact z
    · rw [l] at z
      exact (p.1.apply j i).trans z
    · rw [l] at z
      rw [p.2.2.2 c,show X u v = 0 from z,neg_zero]
    · rw [l] at z
      rw [p.2.2.2 c,p.1.apply v u,show X v u = 0 from z,neg_zero]
  have z := LinearMap.finrank_le_finrank_of_injective d
  rw [finrank_pi,Fintype.card_coe,residue_sites_card h] at z
  exact z

end Conway99.Correspondence
