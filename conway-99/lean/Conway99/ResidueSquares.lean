module

public import Conway99.ResidueAlternating
public import Conway99.SurfaceIdentity
public import Conway99.BalancedMargins

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def residueSites (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (separated G).image (corners G)

theorem residue_sites_card (h : G.IsSRGWith 99 14 1 2) :
    (residueSites G).card = 2079 := by
  have a : 8316 = (residueSites G).card * 4 := by
    rw [← separated_card h,card_eq_sum_card_image (corners G),← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun t m => ?_
    obtain ⟨⟨x,y⟩,mp,rfl⟩ := mem_image.mp m
    obtain ⟨u,v,c⟩ := corner_circuit h mp
    rw [corner_pairs h c]
    have d1 := c.1
    have d2 := c.2.1
    have d3 := c.2.2.1.ne
    have d4 := c.2.2.2.1.ne
    have d5 := c.2.2.2.2.1.ne
    have d6 := c.2.2.2.2.2.ne
    rw [card_insert_of_notMem (by simp [d1,d3,d6.symm]),
      card_insert_of_notMem (by simp [d4.symm,d5]),card_insert_of_notMem (by simp [d2]),
      card_singleton]
  omega

def residueSpread (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (↥(residueSites G) → 𝔽) →ₗ[𝔽] (V × V → 𝔽) where
  toFun := fun f p => if m : p ∈ separated G then
    f ⟨corners G p,mem_image_of_mem _ m⟩ else 0
  map_add' := by
    intro f g
    funext p
    by_cases m : p ∈ separated G <;> simp [m]
  map_smul' := by
    intro a f
    funext p
    by_cases m : p ∈ separated G <;> simp [m]

def residueFlat (V : Type*) : Matrix V V ℚ ≃ₗ[ℚ] (V × V → ℚ) where
  toFun := fun X i => X i.1 i.2
  invFun := fun f => Matrix.of fun i j => f (i,j)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def residueDual (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  residueLift ((squareDual G).map (residueFlat V).toLinearMap)

def residueValues (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (residueDual G).comap (residueSpread G)

lemma residue_dual_lift {w : V × V → 𝔽} (p : w ∈ residueDual G) :
    ∃ (X : Matrix V V ℚ) (z : V × V → ℤ), X ∈ squareDual G ∧
      (∀ i j, X i j = (z (i,j) : ℚ)) ∧ ∀ i j, (z (i,j) : 𝔽) = w (i,j) := by
  obtain ⟨z,⟨X,a,b⟩,c⟩ := p
  exact ⟨X,z,a,fun i j => congrFun b (i,j),fun i j => c (i,j)⟩

lemma residue_dual_equal (h : G.IsSRGWith 99 14 1 2) {w : V × V → 𝔽}
    (p : w ∈ residueDual G) {s t : V × V} (a : s ∈ separated G) (b : t ∈ separated G)
    (e : corners G s = corners G t) : w s = w t := by
  obtain ⟨X,z,r,i,j⟩ := residue_dual_lift p
  obtain ⟨m,_,_,o,_⟩ := (dual_iff h).mp r
  obtain ⟨x,y⟩ := t
  obtain ⟨u,v,q⟩ := corner_circuit h b
  have c : s ∈ (separated G).filter (fun k => corners G k = corners G (x,y)) :=
    mem_filter.mpr ⟨a,e⟩
  rw [corner_pairs h q,mem_insert,mem_insert,mem_insert,mem_singleton] at c
  have d : X s.1 s.2 = X x y := by
    rcases c with rfl | rfl | rfl | rfl
    · rfl
    · exact m.apply x y
    · exact (o q).symm
    · exact (m.apply u v).trans (o q).symm
  rw [i,i] at d
  have f : z s = z (x,y) := by exact_mod_cast d
  rw [← j s.1 s.2,← j x y,f]

lemma residue_dual_zero (h : G.IsSRGWith 99 14 1 2) {w : V × V → 𝔽}
    (p : w ∈ residueDual G) {s : V × V} (m : s ∉ separated G) : w s = 0 := by
  obtain ⟨X,z,r,i,j⟩ := residue_dual_lift p
  obtain ⟨_,d,a,_,_⟩ := (dual_iff h).mp r
  obtain ⟨x,y⟩ := s
  have e : X x y = 0 := by
    by_cases k : x = y
    · rw [k,d]
    exact a (by_contra fun n => m (mem_filter.mpr ⟨mem_univ _,Diagonal.mem_across.mpr ⟨k,n⟩⟩))
  rw [i] at e
  have f : z (x,y) = 0 := by exact_mod_cast e
  rw [← j,f,Int.cast_zero]

theorem residue_values_lower (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + 67 ≤ finrank 𝔽 (residueValues G) := by
  have e : residueDual G ≤ LinearMap.range (residueSpread G) := by
    intro w p
    refine ⟨fun t => w (Classical.choose (mem_image.mp t.2)),?_⟩
    funext s
    by_cases a : s ∈ separated G
    · let t : ↥(residueSites G) := ⟨corners G s,mem_image_of_mem _ a⟩
      have m := Classical.choose_spec (mem_image.mp t.2)
      exact (dite_eq_left a).trans (residue_dual_equal h p m.1 a m.2)
    exact (dite_eq_right a).trans (residue_dual_zero h p a).symm
  have b := Submodule.finrank_map_le (residueSpread G) (residueValues G)
  rw [residueValues,Submodule.map_comap_eq_of_le e] at b
  rw [← dual_square_identity h,← LinearEquiv.finrank_map_eq (residueFlat V) (squareDual G)]
  exact (residue_lift_dimension _).trans b

end Conway99.Correspondence
