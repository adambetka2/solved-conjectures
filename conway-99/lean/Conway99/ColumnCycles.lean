module

public import Conway99.TriangleRotation

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Diagonal Module

section Fibers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma four_per_class (S : Submodule ℚ (ι → ℚ))
    (h : ∀ a : ι, ∃ b c d : ι, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      S.mkQ (Pi.single a 1) = S.mkQ (Pi.single b 1) ∧
      S.mkQ (Pi.single a 1) = S.mkQ (Pi.single c 1) ∧
      S.mkQ (Pi.single a 1) = S.mkQ (Pi.single d 1)) :
    4 * finrank ℚ ((ι → ℚ) ⧸ S) ≤ Fintype.card ι := by
  classical
  let f := S.mkQ ∘ ⇑(Pi.basisFun ℚ ι)
  let t := univ.image f
  have z : Submodule.span ℚ (t : Set ((ι → ℚ) ⧸ S)) = ⊤ := by
    rw [show t = univ.image f from rfl,Finset.coe_image,Finset.coe_univ,Set.image_univ,
      show f = S.mkQ ∘ ⇑(Pi.basisFun ℚ ι) from rfl,Set.range_comp,Submodule.span_image,
      Module.Basis.span_eq,Submodule.map_top,LinearMap.range_eq_top.mpr S.mkQ_surjective]
  have r := finrank_span_le_card (R := ℚ) (t : Set ((ι → ℚ) ⧸ S))
  rw [z,finrank_top,Finset.toFinset_coe] at r
  have b : Fintype.card ι = ∑ y ∈ t, #{a : ι | f a = y} := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f := f) fun a m => mem_image_of_mem f m
  rw [b]
  calc
    _ ≤ 4 * t.card := Nat.mul_le_mul_left 4 r
    _ = ∑ _y ∈ t, 4 := by simp [Nat.mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun y p => ?_
      obtain ⟨a,_,rfl⟩ := mem_image.mp p
      obtain ⟨b,c,d,ab,ac,ad,bc,bd,cd,eb,ec,ed⟩ := h a
      have l : ({a,b,c,d} : Finset ι) ⊆ (univ.filter fun j : ι => f j = f a) := by
        intro j m
        simp only [mem_insert,mem_singleton] at m
        rw [mem_filter]
        refine ⟨mem_univ _,?_⟩
        simp only [f,Function.comp_apply,Pi.basisFun_apply]
        rcases m with rfl|rfl|rfl|rfl
        · rfl
        · exact eb.symm
        · exact ec.symm
        exact ed.symm
      have k := card_le_card l
      simpa [ab,ac,ad,bc,bd,cd] using k

end Fibers

def columnMoves (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (rotations G).map (readColumn G x)

noncomputable def siteClass (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (u : ↥(across G x)) := (columnMoves G x).mkQ (Pi.single u 1)

lemma site_eq (h : G.IsSRGWith 99 14 1 2) {s t : ↥(across G x)}
    (a : G.Adj x i) (e : G.Adj i s) (f : G.Adj i t) (g : G.Adj s t) :
    siteClass G x s = siteClass G x t := by
  apply sub_eq_zero.mp
  rw [siteClass,siteClass,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine ⟨boundary G (triangleTurn i s t),⟨_,triangle_turn h e f g,rfl⟩,?_⟩
  funext j
  change boundary G (triangleTurn i s t) j x = _
  rw [rotate_column h e f g a s.property t.property]
  simp only [Pi.sub_apply,Pi.single_apply,Subtype.val_inj]

lemma paired_site (h : G.IsSRGWith 99 14 1 2) {s : ↥(across G x)}
    (a : G.Adj x i) (e : G.Adj i s) :
    ∃ t : ↥(across G x), G.Adj i t ∧ G.Adj s t ∧ siteClass G x s = siteClass G x t := by
  obtain ⟨u,b,d⟩ := triangle h e
  have m : u ∈ across G x := by
    apply mem_across.mpr
    have q := (mem_across.mp s.property).2
    refine ⟨fun l => q (l.symm ▸ d.symm),fun n => ?_⟩
    exact (mem_across.mp s.property).1 (unique h b a.symm n.symm e d.symm)
  exact ⟨⟨u,m⟩,b,d,site_eq h a e b d⟩

lemma class_neighbors (h : G.IsSRGWith 99 14 1 2) (s : ↥(across G x)) :
    ∃ t w : ↥(across G x), G.Adj s t ∧ G.Adj s w ∧ t ≠ w ∧ ¬G.Adj t w ∧
      siteClass G x s = siteClass G x t ∧ siteClass G x s = siteClass G x w := by
  obtain ⟨l,m⟩ := mem_across.mp s.property
  obtain ⟨i,j,n,a,b,d,e,_⟩ := two_parents h l m
  obtain ⟨t,f,g,p⟩ := paired_site h a b.symm
  obtain ⟨w,r,k,q⟩ := paired_site h d e.symm
  refine ⟨t,w,g,k,?_,?_,p,q⟩
  · intro y
    subst w
    exact n (unique h g b f.symm e r.symm)
  intro y
  have v := unique h g b f.symm k y
  exact (mem_across.mp w.property).2 (v ▸ a)

theorem column_dimension (h : G.IsSRGWith 99 14 1 2) (x : V) :
    63 ≤ finrank ℚ (columnMoves G x) := by
  have t := four_per_class (columnMoves G x) (by
    intro s
    obtain ⟨a,b,e,f,n,w,i,j⟩ := class_neighbors h s
    obtain ⟨c,d,u,v,o,_,k,l⟩ := class_neighbors h a
    by_cases p : s = c
    · subst c
      exact ⟨a,b,d,fun g => e.ne (congrArg Subtype.val g),fun g => f.ne (congrArg Subtype.val g),
        o,n,fun g => v.ne (congrArg Subtype.val g),fun g => w (g.symm ▸ v),i,j,i.trans l⟩
    exact ⟨a,b,c,fun g => e.ne (congrArg Subtype.val g),fun g => f.ne (congrArg Subtype.val g),
      p,n,fun g => u.ne (congrArg Subtype.val g),fun g => w (g.symm ▸ u),i,j,i.trans k⟩)
  have a := (columnMoves G x).finrank_quotient_add_finrank
  rw [Module.finrank_pi,Fintype.card_coe,count_across h] at a
  rw [Fintype.card_coe,count_across h] at t
  omega

end Conway99.Correspondence
