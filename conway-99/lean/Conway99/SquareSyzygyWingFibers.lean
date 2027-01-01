module

public import Conway99.SquareSyzygyPathFibers

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X : Matrix V V ℚ} {w c d l r : V}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G

variable {h : G.IsSRGWith 99 14 1 2}
local notation "T" => squareSyzygyTriples G

lemma squareSyzygy_wing_unique (h : G.IsSRGWith 99 14 1 2)
    (t : Corner G x a b) (p : Corner G y c d)
    (e : ({c,mate h y c,d} : Finset V) = {a,mate h x a,b}) :
    y = x ∧ d = b ∧ (c = a ∨ c = mate h x a) := by
  have v := mate_adj h t.1
  have w := mate_adj h p.1
  have g : d = b := by
    have l : d ∈ ({a,mate h x a,b} : Finset V) := by rw [← e]; simp
    have u (i : V) (m : i ∈ ({a,mate h x a,b} : Finset V)) : ¬ G.Adj d i :=
      squareSyzygy_isolated p.2.2.2 (p.left h).2.2.2 (e.symm ▸ m)
    simp only [mem_insert,mem_singleton] at l
    rcases l with r|r|r
    · exact (u _ (by simp) (r.symm ▸ v.2 : G.Adj d (mate h x a))).elim
    · exact (u a (by simp) (by rw [r]; exact v.2.symm)).elim
    exact r
  subst d
  have m : ({c,mate h y c,b} : Finset V) = {b,a,mate h x a} := by
    rw [e]; ext; simp only [mem_insert,mem_singleton]; tauto
  have l := squareSyzygy_pair_in (x:=b) (a:=a) (b:=mate h x a) (c:=c) (d:=mate h y c)
    (by rw [← m]; simp) (by rw [← m]; simp) p.2.2.1 (p.left h).2.2.1 w.2.ne
  rcases l with ⟨z,k⟩|⟨z,k⟩
  · have u : G.Adj y a := z ▸ p.1
    have o : G.Adj y (mate h x a) := by rw [← k]; exact w.1
    exact ⟨unique h v.2 u.symm o.symm t.1.symm v.1.symm,rfl,.inl z⟩
  have u : G.Adj y (mate h x a) := z ▸ p.1
  have o : G.Adj y a := by rw [← k]; exact w.1
  exact ⟨unique h v.2 o.symm u.symm t.1.symm v.1.symm,rfl,.inr z⟩

lemma squareSyzygy_wing_fiber (h : G.IsSRGWith 99 14 1 2) (t : Corner G x a b) :
    ((sites G).filter fun p => squareSyzygyWingRow h p = {a,mate h x a,b}) =
      {(x,a,b),(x,mate h x a,b)} := by
  ext ⟨y,c,d⟩
  rw [mem_filter,squareSyzygy_mem_sites,mem_insert,mem_singleton]
  constructor
  · rintro ⟨p,e⟩
    obtain ⟨rfl,rfl,z⟩ := squareSyzygy_wing_unique h t p e
    exact z.imp (fun q => by rw [q]) (fun q => by rw [q])
  rintro (e|e) <;> cases e
  · exact ⟨t,rfl⟩
  refine ⟨t.left h,?_⟩
  change ({mate h x a,mate h x (mate h x a),b} : Finset V) = _
  rw [mate_mate h t.1,insert_comm]

theorem squareSyzygy_wings_count (h : G.IsSRGWith 99 14 1 2) :
    (squareSyzygyWings h).card = 8316 := by
  have d : Set.MapsTo (squareSyzygyWingRow h) ↑(sites G) ↑(squareSyzygyWings h) := by
    intro p e
    change squareSyzygyWingRow h p ∈ (sites G).image (squareSyzygyWingRow h)
    exact mem_image.mpr ⟨p,e,rfl⟩
  have m := card_eq_sum_card_fiberwise d
  have l (i) (t : i ∈ squareSyzygyWings h) :
      ((sites G).filter fun p => squareSyzygyWingRow h p = i).card = 2 := by
    obtain ⟨⟨x,a,b⟩,q,rfl⟩ := mem_image.mp t
    have p := squareSyzygy_mem_sites.mp q
    change ((sites G).filter fun p => squareSyzygyWingRow h p = {a,mate h x a,b}).card = 2
    rw [squareSyzygy_wing_fiber h p,card_pair (by simp [(mate_adj h p.1).2.ne])]
  rw [sum_congr rfl l,sum_const,smul_eq_mul,sites_count h] at m
  omega

noncomputable def squareSyzygyFree (h : G.IsSRGWith 99 14 1 2) :=
  squareSyzygyTriples G \ (squareSyzygyPaths G ∪ squareSyzygyWings h)

theorem squareSyzygy_free_count (h : G.IsSRGWith 99 14 1 2) :
    (squareSyzygyFree h).card = 139986 := by
  rw [squareSyzygyFree,card_sdiff_of_subset (union_subset (squareSyzygy_paths_subset h)
    (squareSyzygy_wings_subset h)),card_union_of_disjoint (squareSyzygy_local_disjoint h),
    squareSyzygy_paths_count h,squareSyzygy_wings_count h,squareSyzygy_count h]

end Conway99.Correspondence
