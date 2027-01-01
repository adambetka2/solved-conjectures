module

public import Conway99.SquareSyzygyLocalTriples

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

omit [Fintype V] [DecidableRel G.Adj] in
lemma squareSyzygy_path_center (t : Corner G x a b)
    (m : i ∈ ({x,a,b} : Finset V)) (n : i ≠ x) : G.Adj x i := by
  simp only [mem_insert,mem_singleton] at m
  exact (m.resolve_left n).elim (fun k => k.symm ▸ t.1) (fun k => k.symm ▸ t.2.1)

omit [Fintype V] [DecidableRel G.Adj] in
lemma squareSyzygy_path_same (t : Corner G x a b) (p : Corner G y c d)
    (e : ({y,c,d} : Finset V) = {x,a,b}) : y = x := by
  have l : y ∈ ({x,a,b} : Finset V) := by rw [← e]; simp
  simp only [mem_insert,mem_singleton] at l
  rcases l with rfl|rfl|rfl
  · rfl
  · exact (t.2.2.2 (squareSyzygy_path_center p (i := b)
      (by rw [e]; simp) t.2.2.1.symm)).elim
  exact (t.2.2.2 (squareSyzygy_path_center p (i := a)
    (by rw [e]; simp) t.2.2.1).symm).elim

omit [Fintype V] in
lemma squareSyzygy_pair_in (l : c ∈ ({x,a,b} : Finset V))
    (m : d ∈ ({x,a,b} : Finset V)) (u : c ≠ x) (v : d ≠ x) (n : c ≠ d) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  simp only [mem_insert,mem_singleton] at l m
  rcases l.resolve_left u with s|s <;> rcases m.resolve_left v with t|t
  · exact (n (s.trans t.symm)).elim
  · exact .inl ⟨s,t⟩
  · exact .inr ⟨s,t⟩
  exact (n (s.trans t.symm)).elim

lemma squareSyzygy_path_fiber (t : Corner G x a b) :
    ((sites G).filter fun p => squareSyzygyPathRow p = {x,a,b}) =
      {(x,a,b),(x,b,a)} := by
  ext ⟨y,c,d⟩
  rw [mem_filter,squareSyzygy_mem_sites,mem_insert,mem_singleton]
  constructor
  · rintro ⟨p,e⟩
    change ({y,c,d} : Finset V) = {x,a,b} at e
    have z := squareSyzygy_path_same t p e
    subst y
    have q := squareSyzygy_pair_in (x:=x) (a:=a) (b:=b) (c:=c) (d:=d)
      (by rw [← e]; simp) (by rw [← e]; simp) p.1.ne.symm p.2.1.ne.symm p.2.2.1
    simpa only [Prod.mk.injEq,true_and] using q
  rintro (e|e) <;> cases e
  · exact ⟨t,rfl⟩
  exact ⟨t.swap,by change ({x,b,a} : Finset V) = _; rw [pair_comm b a]⟩

theorem squareSyzygy_paths_count (h : G.IsSRGWith 99 14 1 2) :
    (squareSyzygyPaths G).card = 8316 := by
  have d : Set.MapsTo (squareSyzygyPathRow (V := V)) ↑(sites G) ↑(squareSyzygyPaths G) := by
    intro p e
    change squareSyzygyPathRow p ∈ (sites G).image squareSyzygyPathRow
    exact mem_image.mpr ⟨p,e,rfl⟩
  have m := card_eq_sum_card_fiberwise d
  have l (i) (t : i ∈ squareSyzygyPaths G) :
      ((sites G).filter fun p => squareSyzygyPathRow p = i).card = 2 := by
    obtain ⟨⟨x,a,b⟩,q,rfl⟩ := mem_image.mp t
    have p := squareSyzygy_mem_sites.mp q
    change ((sites G).filter fun p => squareSyzygyPathRow p = {x,a,b}).card = 2
    rw [squareSyzygy_path_fiber p,card_pair (by simp [p.2.2.1])]
  rw [sum_congr rfl l,sum_const,smul_eq_mul,sites_count h] at m
  omega

end Conway99.Correspondence
