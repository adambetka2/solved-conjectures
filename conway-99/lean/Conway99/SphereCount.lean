module

public import Conway99.SphereClasses
public import Conway99.SurfaceIdentity

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b k : V} {K : Finset V}

local notation "𝔽" => ZMod 2
local notation "N" => _root_.SimpleGraph.neighborFinset G

noncomputable def pieces (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Finset (crossing G u v).ConnectedComponent :=
  open Classical in
  (G.neighborFinset u ∪ G.neighborFinset v).image (crossing G u v).connectedComponentMk

noncomputable def pieceSet (G : _root_.SimpleGraph V) (u v : V)
    (c : (crossing G u v).ConnectedComponent) : Finset V :=
  open Classical in univ.filter fun a => (crossing G u v).connectedComponentMk a = c

noncomputable def splittings (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ p ∈ separated G, ((pieces G p.1 p.2).card - 1)

abbrev sphereClasses (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  ↥(sphereCocycles G) ⧸ ((edgeChains G).map (perimeter G)).comap (sphereCocycles G).subtype

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma piece_member (c : (crossing G u v).ConnectedComponent) :
    a ∈ pieceSet G u v c ↔ (crossing G u v).connectedComponentMk a = c := by
  simp [pieceSet]

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma piece_saturated (c : (crossing G u v).ConnectedComponent) :
    Saturated G u v (pieceSet G u v c) := by
  intro a b e
  rw [piece_member,piece_member,_root_.SimpleGraph.ConnectedComponent.sound e.reachable]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma saturated_reachable (s : Saturated G u v K) (r : (crossing G u v).Reachable a b) :
    a ∈ K ↔ b ∈ K := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => rfl
  | cons e _ i => exact (s _ _ e).trans i

lemma sphere_pieces (s : Saturated G u v K) (Y : Matrix V V 𝔽) :
    sphereSum G u v K Y = ∑ c ∈ pieces G u v with pieceSet G u v c ⊆ K,
      sphereSum G u v (pieceSet G u v c) Y := by
  classical
  let κ := (crossing G u v).connectedComponentMk
  have inside {a : V} (m : a ∈ K) : pieceSet G u v (κ a) ⊆ K := fun b n =>
    (saturated_reachable s (_root_.SimpleGraph.ConnectedComponent.exact
      ((piece_member _).mp n))).mpr m
  have part (B : Finset V) (l : B ⊆ N u ∪ N v) (f : V → 𝔽) : ∑ a ∈ B ∩ K, f a =
      ∑ c ∈ pieces G u v with pieceSet G u v c ⊆ K, ∑ a ∈ B ∩ pieceSet G u v c, f a := by
    rw [← sum_fiberwise_of_maps_to (g := κ)
      (t := (pieces G u v).filter fun c => pieceSet G u v c ⊆ K) fun a m => ?_]
    · refine sum_congr rfl fun c m => sum_congr ?_ fun _ _ => rfl
      ext a
      rw [mem_filter,mem_inter,mem_inter,piece_member]
      constructor
      · rintro ⟨⟨p,-⟩,q⟩
        exact ⟨p,q⟩
      · rintro ⟨p,q⟩
        exact ⟨⟨p,(mem_filter.mp m).2 ((piece_member _).mpr q)⟩,q⟩
    · have n := mem_inter.mp m
      exact mem_filter.mpr ⟨mem_image_of_mem _ (l n.1),inside n.2⟩
  change (∑ a ∈ N u ∩ K, Y a v) + ∑ a ∈ N v ∩ K, Y u a = _
  rw [part _ subset_union_left,part _ subset_union_right,← sum_add_distrib]
  rfl

lemma sphere_swap {Y : Matrix V V 𝔽} (p : ∀ x y, Y x y = Y y x) :
    sphereSum G u v K Y = sphereSum G v u K Y := by
  change (∑ a ∈ N u ∩ K, Y a v) + ∑ a ∈ N v ∩ K, Y u a =
    (∑ a ∈ N v ∩ K, Y a u) + ∑ a ∈ N u ∩ K, Y v a
  rw [add_comm]
  exact congrArg₂ _ (sum_congr rfl fun a _ => p u a) (sum_congr rfl fun a _ => p a v)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma crossing_swap : crossing G u v = crossing G v u := by
  ext a b
  exact and_congr_right fun _ => Or.comm

lemma pieces_swap : (pieces G u v).card = (pieces G v u).card := by
  classical
  have g (H L : _root_.SimpleGraph V) (B C : Finset V) (p : H = L) (q : B = C) :
      (B.image H.connectedComponentMk).card = (C.image L.connectedComponentMk).card := by
    subst p q; rfl
  unfold pieces
  convert g _ _ _ _ (crossing_swap (G := G) (u := u) (v := v)) (union_comm (N u) (N v))

theorem sphere_generators (h : G.IsSRGWith 99 14 1 2) {ι : Type*} [Fintype ι]
    (φ : ι → Matrix V V (ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (r : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ c₀ ∈ pieces G u v, ∀ c ∈ pieces G u v, c ≠ c₀ →
      ∀ Y ∈ secondCocycles G, (∀ i, φ i Y = 0) → sphereSum G u v (pieceSet G u v c) Y = 0) :
    finrank (ZMod 2) (secondClasses G) ≤ finrank (ZMod 2) (sphereClasses G) + Fintype.card ι := by
  classical
  let Ψ : Matrix V V 𝔽 →ₗ[𝔽] (ι → 𝔽) := LinearMap.pi φ
  have k : secondCocycles G ⊓ LinearMap.ker Ψ ≤ sphereCocycles G := by
    rintro Y ⟨m,w⟩
    refine ⟨m.1,fun u v K n f s => ?_⟩
    have z : bracket G Y = 0 := LinearMap.mem_ker.mp m.2
    obtain ⟨c₀,m₀,o⟩ := r u v n f
    have other (c : _) (d : c ∈ (pieces G u v).erase c₀) :
        sphereSum G u v (pieceSet G u v c) Y = 0 :=
      o c (mem_of_mem_erase d) (ne_of_mem_erase d) Y m (congrFun (LinearMap.mem_ker.mp w))
    have t := sphere_pieces (G := G) (u := u) (v := v) (K := univ) (fun _ _ _ => by simp) Y
    rw [sphere_total,z,Matrix.zero_apply,filter_true_of_mem fun _ _ => subset_univ _,
      ← add_sum_erase _ _ m₀,sum_eq_zero other,add_zero] at t
    rw [sphere_pieces s]
    refine sum_eq_zero fun c d => ?_
    by_cases i : c = c₀
    · rw [i,← t]
    · exact other c (mem_erase.mpr ⟨i,(mem_filter.mp d).1⟩)
  have a := image_dimension (secondCocycles G) Ψ
  have b := Submodule.finrank_mono k
  have c := quotient_dimension (perimeters_second h)
  have d := quotient_dimension (perimeters_sphere h)
  have e : finrank 𝔽 ((secondCocycles G).map Ψ) ≤ Fintype.card ι := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_fintype_fun_eq_card]
  unfold secondClasses sphereClasses
  omega

theorem sphere_split (h : G.IsSRGWith 99 14 1 2) :
    2 * finrank (ZMod 2) (secondClasses G) ≤
      2 * finrank (ZMod 2) (sphereClasses G) + splittings G := by
  classical
  let e := Fintype.equivFin V
  let I := (separated G).filter fun p => e p.1 < e p.2
  have full (p : V × V) : (pieces G p.1 p.2).Nonempty := by
    have d : (N p.1).Nonempty := by
      rw [← card_pos,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq]
      norm_num
    exact (d.mono subset_union_left).image _
  choose β mβ using full
  let J := I.sigma fun p => (pieces G p.1 p.2).erase (β p)
  have c := sphere_generators h
    (fun q : J => sphereSum G q.1.1.1 q.1.1.2 (pieceSet G q.1.1.1 q.1.1.2 q.1.2)) fun u v n f => by
    have mem {u v : V} (n : u ≠ v) (f : ¬ G.Adj u v) : (u,v) ∈ separated G :=
      mem_filter.mpr ⟨mem_univ _,Diagonal.mem_across.mpr ⟨n,f⟩⟩
    rcases lt_or_gt_of_ne (e.injective.ne n) with l|l
    · refine ⟨β (u,v),mβ (u,v),fun c m n' Y _ w => ?_⟩
      exact w ⟨⟨(u,v),c⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem n f,l⟩,mem_erase.mpr ⟨n',m⟩⟩⟩
    · have s : crossing G v u = crossing G u v := crossing_swap
      have g : (v,u) ∈ I := mem_filter.mpr ⟨mem n.symm fun t => f t.symm,l⟩
      have key (H : _root_.SimpleGraph V) (i : crossing G v u = H) :
          ∃ c₀ ∈ (N u ∪ N v).image H.connectedComponentMk,
            ∀ c ∈ (N u ∪ N v).image H.connectedComponentMk, c ≠ c₀ →
            ∀ Y ∈ secondCocycles G,
              (∀ q : J, sphereSum G q.1.1.1 q.1.1.2 (pieceSet G q.1.1.1 q.1.1.2 q.1.2) Y = 0) →
              sphereSum G u v (univ.filter fun a => H.connectedComponentMk a = c) Y = 0 := by
        subst i
        have q : pieces G v u = (N u ∪ N v).image (crossing G v u).connectedComponentMk := by
          unfold pieces
          rw [union_comm]
        refine ⟨β (v,u),q ▸ mβ (v,u),fun c m n' Y y w => ?_⟩
        have o := w ⟨⟨(v,u),c⟩,mem_sigma.mpr ⟨g,mem_erase.mpr ⟨n',q.symm ▸ m⟩⟩⟩
        have a : (univ.filter fun a => (crossing G v u).connectedComponentMk a = c) =
            pieceSet G v u c := by
          ext a
          rw [piece_member,mem_filter]
          exact and_iff_right (mem_univ a)
        rw [sphere_swap y.1.1,a]
        exact o
      convert key _ s using 1
      unfold pieces pieceSet
      congr!
  have d : Fintype.card J = ∑ p ∈ I, ((pieces G p.1 p.2).card - 1) := by
    rw [Fintype.card_coe,card_sigma]
    exact sum_congr rfl fun p _ => card_erase_of_mem (mβ p)
  have t : 2 * ∑ p ∈ I, ((pieces G p.1 p.2).card - 1) ≤ splittings G := by
    let f (p : V × V) := (pieces G p.1 p.2).card - 1
    let L := (separated G).filter fun p => ¬ e p.1 < e p.2
    have m : splittings G = ∑ p ∈ I, f p + ∑ p ∈ L, f p :=
      (sum_filter_add_sum_filter_not (separated G) (fun p => e p.1 < e p.2) f).symm
    have n : ∑ p ∈ I, f p ≤ ∑ p ∈ L, f p := by
      have r : ∑ p ∈ I, f p = ∑ p ∈ I.image Prod.swap, f p := by
        rw [sum_image fun _ _ _ _ q => Prod.swap_injective q]
        exact sum_congr rfl fun p _ => congrArg (fun k => k - 1) pieces_swap
      rw [r]
      refine sum_le_sum_of_subset fun p m => ?_
      obtain ⟨⟨u,v⟩,q,rfl⟩ := mem_image.mp m
      have a := mem_filter.mp q
      have b := Diagonal.mem_across.mp (mem_filter.mp a.1).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Diagonal.mem_across.mpr
        ⟨b.1.symm,fun t => b.2 t.symm⟩⟩,a.2.asymm⟩
    rw [m,two_mul]
    exact Nat.add_le_add_left n _
  omega

theorem sphere_bound (h : G.IsSRGWith 99 14 1 2) :
    2 * finrank ℚ (squareSpace G) + 2 * finrank (ZMod 2) (firstClasses G) ≤
      506 + 2 * finrank (ZMod 2) (sphereClasses G) + splittings G := by
  have a := square_surface_bound h
  have d := sphere_split h
  omega

theorem sphere_supply (h : G.IsSRGWith 99 14 1 2) :
    70 + 2 * finrank (ZMod 2) (firstClasses G) ≤
      2 * finrank (ZMod 2) (sphereClasses G) + splittings G := by
  have a := (edge_gap_bounds h).2.2.2
  have b := sphere_bound h
  omega

end Conway99.Correspondence
