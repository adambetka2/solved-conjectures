module

public import Conway99.CommutingTests

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2


local notation "O" => across G x
local notation "P" => boundaryTurnExteriorPairs G (singleton x : Finset V)
local notation "Q" => boundaryTurnExterior G (singleton x : Finset V)

lemma commuting_outer (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    outerPoints G {x} = across G x := by
  ext i
  simp [outer_mem,ne_comm,_root_.SimpleGraph.adj_comm]

lemma commuting_far (m : p ∈ O) :
    boundaryTurnOutside G {x} p = far G x p := by
  ext q
  rw [boundaryTurnOutside,commuting_outer,mem_filter,mem_inter,mem_far]
  constructor
  · rintro ⟨⟨a,b⟩,s⟩
    exact ⟨a,b,fun y l e => (mem_across.mp (s (mem_common.mpr ⟨(mem_common.mp l).2,e⟩))).2
      (mem_common.mp l).1⟩
  rintro ⟨a,b,c⟩
  refine ⟨⟨a,b⟩,fun y l => mem_across.mpr ⟨?_,fun e =>
    c y (mem_common.mpr ⟨e,(mem_common.mp l).1⟩) (mem_common.mp l).2⟩⟩
  rintro rfl
  exact (mem_across.mp m).2 (mem_common.mp l).1.symm

theorem commuting_squares (h : G.IsSRGWith 99 14 1 2) :
    (boundaryTurnExterior G {x}).card = 1071 := by
  have t : Set.MapsTo (corners G) (P : Set (V × V)) (Q : Set (Finset V)) :=
    fun _ e => mem_image_of_mem _ e
  have r := boundaryTurn_exterior_pairs (G := G) (H := {x})
  rw [commuting_outer,sum_congr rfl (fun p m => by rw [commuting_far m,far_size h m] :
    ∀ p ∈ O, (boundaryTurnOutside G {x} p).card = 51),sum_const,smul_eq_mul,count_across h,
    card_eq_sum_card_fiberwise t,sum_congr rfl (fun _ m => boundaryTurn_exterior_four h m),
    sum_const,smul_eq_mul] at r
  omega

lemma commuting_support (h : G.IsSRGWith 99 14 1 2) {Z : Matrix V V 𝔽}
    (m : Z ∈ rootExterior G x) (t : Z i j ≠ 0) : (i,j) ∈ P := by
  have g : (i,j) ∈ separated G := mem_filter.mpr ⟨mem_univ _,mem_across.mpr
    ⟨fun d => t (by change i = j at d; subst j; exact m.1.2.1 _),fun e => t (m.1.2.2.1 _ _ e)⟩⟩
  have k (a b : V) (w : Z a b ≠ 0) : a ∈ O ∧ b ∈ O :=
    ⟨by_contra fun n => w ((m.1.1 a b).trans (m.2 a n b)),by_contra fun n => w (m.2 b n a)⟩
  obtain ⟨u,v,q⟩ := corner_circuit h g
  have b := k u v (fun z => t ((m.1.2.2.2 _ _ _ _ q).trans z))
  refine mem_filter.mpr ⟨g,?_⟩
  rw [commuting_outer,corners_circuit h q]
  exact insert_subset (k i j t).1 (insert_subset (k i j t).2
    (insert_subset b.1 (singleton_subset_iff.mpr b.2)))

lemma commuting_values (h : G.IsSRGWith 99 14 1 2) (f : Finset V → 𝔽) :
    ∃ Z ∈ evenSpace G, ∀ z ∈ separated G, Z z.1 z.2 = f (corners G z) := by
  obtain ⟨d,r⟩ := diagonalLift_choice_exists h
  let L : evenSpace G →ₗ[𝔽] (↥(diagonalLiftFaces G) → 𝔽) :=
    { toFun := fun Z s => Z.val (d s.val).1 (d s.val).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have eq (Z : evenSpace G) (z : V × V) (w : z ∈ separated G) :
      Z.val z.1 z.2 = L Z ⟨corners G z,mem_image_of_mem _ w⟩ := by
    obtain ⟨a,b⟩ := r _ (mem_image_of_mem (corners G) w)
    exact corners_value h Z.property w a b.symm
  have inj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro Z m
    apply Subtype.ext
    ext i j
    by_cases e : (i,j) ∈ separated G
    · exact (eq Z _ e).trans (congrFun m _)
    by_cases q : i = j
    · subst j; exact Z.property.2.1 _
    exact Z.property.2.2.1 i j (by_contra fun n => e (mem_filter.mpr
      ⟨mem_univ _,mem_across.mpr ⟨q,n⟩⟩))
  have a : finrank 𝔽 (evenSpace G) = finrank 𝔽 (↥(diagonalLiftFaces G) → 𝔽) := by
    rw [even_dimension_exact h,finrank_pi,Fintype.card_coe,diagonalLift_faces_card h]
  obtain ⟨Z,t⟩ := (LinearEquiv.ofInjectiveOfFinrankEq L inj a).surjective (fun s => f s.val)
  change L Z = _ at t
  exact ⟨Z.val,Z.property,fun z w => (eq Z z w).trans (congrFun t _)⟩


theorem commuting_exterior_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (rootExterior G x) = 1071 := by
  let L := (boundaryTurnRestriction G {x}).domRestrict (rootExterior G x)
  have inj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro Z m
    apply Subtype.ext
    ext i j
    by_contra e
    exact e ((boundaryTurn_restriction_zero h Z.property.1).mp m _ (commuting_support h Z.property e))
  have sur : Function.Surjective L := by
    intro w
    obtain ⟨Z,m,u⟩ := commuting_values h (boundaryTurnWeight Q w)
    have a : Z ∈ rootExterior G x := by
      refine ⟨m,fun j n i => ?_⟩
      by_cases d : i = j
      · subst j; exact m.2.1 _
      by_cases e : G.Adj i j
      · exact m.2.2.1 i j e
      have l : (i,j) ∈ separated G := mem_filter.mpr ⟨mem_univ _,mem_across.mpr ⟨d,e⟩⟩
      refine (u _ l).trans (dite_eq_right fun t => ?_)
      obtain ⟨y,f,b⟩ := mem_image.mp t
      have g := (mem_filter.mp f).2
      rw [b,commuting_outer] at g
      exact n (g (by simp [corners]))
    refine ⟨⟨Z,a⟩,?_⟩
    funext s
    obtain ⟨r,c⟩ := boundaryTurn_representative s
    refine (u _ (mem_filter.mp r).1).trans ?_
    rw [c]
    exact dite_eq_left s.property
  have t := (LinearEquiv.ofBijective L ⟨inj,sur⟩).finrank_eq
  rwa [finrank_pi,Fintype.card_coe,commuting_squares h] at t

theorem commuting_rank (h : G.IsSRGWith 99 14 1 2) (x : V) :
    rootRank G x + finrank 𝔽 (rootResidues G x 1) = 1071 := by
  rw [rootRank,commuting_initial h,image_dimension,commuting_exterior_dimension h]

theorem commuting_rank_bound (h : G.IsSRGWith 99 14 1 2) (x : V) :
    rootRank G x + finrank ℚ (commutingPairs G x) ≤ 1071 := by
  have a := commuting_rank h x
  have b := commuting_reduction h x 1
  omega

theorem commuting_rank_target (h : G.IsSRGWith 99 14 1 2) (r : 981 ≤ rootRank G x) :
    finrank ℚ (commutingPairs G x) ≤ 90 ∧ finrank ℚ (squareSpace G) ≤ 550 := by
  have a := commuting_rank_bound h x
  have b : finrank ℚ (commutingPairs G x) ≤ 90 := by omega
  exact ⟨b,commuting_threshold h b⟩

end Conway99.Correspondence
