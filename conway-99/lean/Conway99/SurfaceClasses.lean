module

public import Conway99.ParityRank
public import Conway99.EdgeGap

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b k : V}

local notation "𝔽" => ZMod 2
local notation "A" => G.adjMatrix (ZMod 2)
local notation "D" => bracket G

def edgeChains (G : _root_.SimpleGraph V) : Submodule (ZMod 2) (Matrix V V (ZMod 2)) where
  carrier := {W | (∀ x y, W x y = W y x) ∧ ∀ x y, ¬ G.Adj x y → W x y = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨a,b⟩ ⟨a',b'⟩
    exact ⟨fun x y => by simp [a x y,a' x y],fun x y e => by simp [b x y e,b' x y e]⟩
  smul_mem' := by
    rintro r X ⟨a,b⟩
    exact ⟨fun x y => by simp [a x y],fun x y e => by simp [b x y e]⟩

def faceChains (G : _root_.SimpleGraph V) : Submodule (ZMod 2) (Matrix V V (ZMod 2)) where
  carrier := {Y | (∀ x y, Y x y = Y y x) ∧ (∀ x, Y x x = 0) ∧
    (∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → Y x y = Y y z) ∧
    ∀ x u y v, circuit G x u y v → Y x y = Y u v}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩
    exact ⟨fun x y => by simp [a x y,a' x y],fun x => by simp [b,b'],
      fun x y z e f g => by simp [c x y z e f g,c' x y z e f g],
      fun x u y v k => by simp [d x u y v k,d' x u y v k]⟩
  smul_mem' := by
    rintro r X ⟨a,b,c,d⟩
    exact ⟨fun x y => by simp [a x y],fun x => by simp [b],
      fun x y z e f g => by simp [c x y z e f g],fun x u y v k => by simp [d x u y v k]⟩

def cut (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (V → ZMod 2) →ₗ[ZMod 2] Matrix V V (ZMod 2) where
  toFun f := Matrix.of fun x y => if G.Adj x y then f x + f y else 0
  map_add' f g := by
    ext x y
    simp only [Matrix.of_apply,Matrix.add_apply,Pi.add_apply]
    split
    · ring
    · rw [add_zero]
  map_smul' r f := by
    ext x y
    simp only [Matrix.of_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split
    · ring
    · rw [mul_zero]

def perimeter (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V (ZMod 2) →ₗ[ZMod 2] Matrix V V (ZMod 2) := LinearMap.id + bracket G

def firstCocycles (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  edgeChains G ⊓ LinearMap.ker (perimeter G)

def secondCocycles (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  faceChains G ⊓ LinearMap.ker (bracket G)

local notation "∂" => perimeter G

omit [DecidableEq V] in
lemma bracket_value (X : Matrix V V 𝔽) (x y : V) : D X x y =
    (∑ w ∈ G.neighborFinset x, X w y) + ∑ w ∈ G.neighborFinset y, X x w := by
  change (A * X + X * A) x y = _
  rw [Matrix.add_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
    _root_.SimpleGraph.mul_adjMatrix_apply]

lemma edge_bracket {W : Matrix V V 𝔽} (p : W ∈ edgeChains G) (x y : V) : D W x y =
    ∑ w ∈ Diagonal.common G x y, (W x w + W w y) := by
  have s : ∑ w ∈ G.neighborFinset x, W w y = ∑ w ∈ Diagonal.common G x y, W w y := by
    symm
    refine sum_subset inter_subset_left fun w m n => p.2 _ _ fun e => n ?_
    exact Diagonal.mem_common.mpr ⟨by simpa using m,e.symm⟩
  have t : ∑ w ∈ G.neighborFinset y, W x w = ∑ w ∈ Diagonal.common G x y, W x w := by
    symm
    refine sum_subset inter_subset_right fun w m n => p.2 _ _ fun e => n ?_
    exact Diagonal.mem_common.mpr ⟨e,by simpa using m⟩
  rw [bracket_value,s,t,sum_add_distrib,add_comm]

lemma triangle_common_set (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) (f : G.Adj x z)
    (g : G.Adj y z) : Diagonal.common G x y = {z} := by
  ext w
  rw [Diagonal.mem_common,mem_singleton]
  exact ⟨fun m => Diagonal.unique h e m.1 m.2 f g,fun m => m ▸ ⟨f,g⟩⟩

lemma triangle_perimeter (h : G.IsSRGWith 99 14 1 2) {W : Matrix V V 𝔽} (p : W ∈ edgeChains G)
    (e : G.Adj x y) (f : G.Adj x z) (g : G.Adj y z) :
    ∂ W x y = W x y + (W x z + W z y) := by
  change W x y + D W x y = _
  rw [edge_bracket p,triangle_common_set h e f g,sum_singleton]

lemma round_perimeter (h : G.IsSRGWith 99 14 1 2) {W : Matrix V V 𝔽} (p : W ∈ edgeChains G)
    (q : circuit G x u y v) : ∂ W x y = W x u + W u y + (W x v + W v y) := by
  change W x y + D W x y = _
  rw [edge_bracket p,q.parents h,sum_pair q.2.1,p.2 _ _ (q.missing h),zero_add]

lemma perimeter_face (h : G.IsSRGWith 99 14 1 2) {W : Matrix V V 𝔽} (p : W ∈ edgeChains G) :
    ∂ W ∈ faceChains G := by
  have s := p.1
  have t (x y : V) : ∂ W x y = ∂ W y x := by
    change W x y + D W x y = W y x + D W y x
    rw [s x y,bracket_value,bracket_value,add_comm (∑ w ∈ G.neighborFinset y, W w x)]
    have a : ∑ w ∈ G.neighborFinset x, W w y = ∑ w ∈ G.neighborFinset x, W y w :=
      sum_congr rfl fun w _ => s w y
    have b : ∑ w ∈ G.neighborFinset y, W x w = ∑ w ∈ G.neighborFinset y, W w x :=
      sum_congr rfl fun w _ => s x w
    rw [a,b]
  refine ⟨t,fun x => ?_,fun x y z e f g => ?_,fun x u y v q => ?_⟩
  · change W x x + D W x x = 0
    rw [p.2 _ _ (G.loopless.irrefl x),zero_add,bracket_value]
    have l : ∑ w ∈ G.neighborFinset x, W w x = ∑ w ∈ G.neighborFinset x, W x w :=
      sum_congr rfl fun w _ => s w x
    rw [l,two_same]
  · rw [triangle_perimeter h p e g f,triangle_perimeter h p f e.symm g.symm,s z y,s y x]
    ring
  · rw [round_perimeter h p q,round_perimeter h p q.rot,s u x,s v y]
    ring

lemma perimeter_closed (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V 𝔽) : D (∂ X) = 0 := by
  change D (X + D X) = 0
  rw [map_add,bracket_twice h,matrix_same]

omit [Fintype V] [DecidableEq V] in
lemma cut_edges (f : V → 𝔽) : cut G f ∈ edgeChains G := by
  refine ⟨fun x y => ?_,fun x y e => ?_⟩
  · change (if G.Adj x y then f x + f y else 0) = if G.Adj y x then f y + f x else 0
    simp only [G.adj_comm x y,add_comm]
  · change (if G.Adj x y then f x + f y else 0) = 0
    exact ite_eq_right e

lemma cut_closed (h : G.IsSRGWith 99 14 1 2) (f : V → 𝔽) : ∂ (cut G f) = 0 := by
  have p := cut_edges (G := G) f
  have q := perimeter_face h p
  have c {x y : V} (e : G.Adj x y) : cut G f x y = f x + f y := ite_eq_left e
  ext x y
  rw [Matrix.zero_apply]
  by_cases e : G.Adj x y
  · obtain ⟨z,a,b⟩ := Diagonal.triangle h e
    rw [triangle_perimeter h p e a b,c e,c a,c b.symm]
    linear_combination two_same (f x) + two_same (f y) + two_same (f z)
  by_cases n : x = y
  · rw [n]; exact q.2.1 y
  obtain ⟨u,v,s⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,e⟩)
  rw [round_perimeter h p s,c s.2.2.1,c s.2.2.2.1,c s.2.2.2.2.2.symm,c s.2.2.2.2.1.symm]
  linear_combination two_same (f x) + two_same (f y) + two_same (f u) + two_same (f v)

lemma cuts_first (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.range (cut G) ≤ firstCocycles G := by
  rintro _ ⟨f,rfl⟩
  exact ⟨cut_edges f,LinearMap.mem_ker.mpr (cut_closed h f)⟩

lemma perimeters_second (h : G.IsSRGWith 99 14 1 2) :
    (edgeChains G).map (perimeter G) ≤ secondCocycles G := by
  rintro _ ⟨W,p,rfl⟩
  exact ⟨perimeter_face h p,LinearMap.mem_ker.mpr (perimeter_closed h W)⟩

abbrev firstClasses (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  ↥(firstCocycles G) ⧸ (LinearMap.range (cut G)).comap (firstCocycles G).subtype

abbrev secondClasses (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  ↥(secondCocycles G) ⧸ ((edgeChains G).map (perimeter G)).comap (secondCocycles G).subtype

lemma cocycles_balanced (h : G.IsSRGWith 99 14 1 2) :
    secondCocycles G = balancedPairs G ⊓ LinearMap.ker (bracket G) := by
  ext Y
  constructor
  · rintro ⟨p,q⟩
    exact ⟨⟨p.1,p.2.1,p.2.2.2⟩,q⟩
  · intro p
    refine ⟨⟨p.1.1,p.1.2.1,fun x y z e f g => ?_,p.1.2.2⟩,p.2⟩
    exact (triangle_constant h p g e f.symm).symm.trans (p.1.1 z y)

def edgeCoordinates (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    edgeChains G ≃ₗ[ZMod 2] (G.edgeSet → ZMod 2) where
  toFun W e := Sym2.lift ⟨fun x y => W.1 x y,W.2.1⟩ e.1
  invFun g := ⟨Matrix.of fun x y => if e : G.Adj x y then g ⟨s(x,y),e⟩ else 0,by
    refine ⟨fun x y => ?_,fun x y e => dite_eq_right e⟩
    simp only [Matrix.of_apply]
    by_cases e : G.Adj x y
    · rw [dite_eq_left e,dite_eq_left e.symm]
      exact congrArg g (Subtype.ext Sym2.eq_swap)
    · rw [dite_eq_right e,dite_eq_right fun f => e f.symm]⟩
  map_add' X Y := by
    funext ⟨e,m⟩
    induction e using Sym2.ind with
    | _ x y => rfl
  map_smul' r X := by
    funext ⟨e,m⟩
    induction e using Sym2.ind with
    | _ x y => rfl
  left_inv W := by
    apply Subtype.ext
    ext x y
    change (if e : G.Adj x y then W.1 x y else 0) = W.1 x y
    by_cases e : G.Adj x y
    · rw [dite_eq_left e]
    · rw [dite_eq_right e,W.2.2 _ _ e]
  right_inv g := by
    funext ⟨e,m⟩
    induction e using Sym2.ind with
    | _ x y => exact dite_eq_left ((_root_.SimpleGraph.mem_edgeSet G).mp m)

omit [DecidableEq V] in
lemma edge_dimension (h : G.IsSRGWith 99 14 1 2) : finrank 𝔽 (edgeChains G) = 693 := by
  rw [LinearEquiv.finrank_eq (edgeCoordinates G),Module.finrank_fintype_fun_eq_card,
    ← _root_.SimpleGraph.edgeFinset_card]
  have s := _root_.SimpleGraph.sum_degrees_eq_twice_card_edges G
  simp only [h.regular.degree_eq,sum_const,card_univ,h.card,smul_eq_mul] at s
  omega

lemma cut_kernel (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.ker (cut G) = Submodule.span 𝔽 {fun _ : V => (1 : 𝔽)} := by
  ext f
  rw [Submodule.mem_span_singleton]
  constructor
  · intro m
    have z : cut G f = 0 := LinearMap.mem_ker.mp m
    have e {x y : V} (e : G.Adj x y) : f x = f y := by
      have t := congrFun (congrFun z x) y
      change (if G.Adj x y then f x + f y else 0) = 0 at t
      rw [ite_eq_left e] at t
      exact CharTwo.add_eq_zero.mp t
    have p : 0 < Fintype.card V := by rw [h.card]; norm_num
    obtain ⟨o⟩ := Fintype.card_pos_iff.mp p
    refine ⟨f o,?_⟩
    funext x
    change f o * 1 = f x
    rw [mul_one]
    by_cases a : o = x
    · rw [a]
    by_cases b : G.Adj o x
    · exact e b
    obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨a,b⟩)
    exact (e q.2.2.1).trans (e q.2.2.2.1)
  · rintro ⟨r,rfl⟩
    rw [LinearMap.mem_ker]
    ext x y
    change (if G.Adj x y then r * 1 + r * 1 else 0) = 0
    split
    · exact two_same _
    · rfl

lemma cut_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (LinearMap.range (cut G)) = 98 := by
  have a := LinearMap.finrank_range_add_finrank_ker (cut G)
  have n : (fun _ : V => (1 : 𝔽)) ≠ 0 := by
    have p : 0 < Fintype.card V := by rw [h.card]; norm_num
    obtain ⟨o⟩ := Fintype.card_pos_iff.mp p
    exact fun e => one_ne_zero (congrFun e o)
  rw [cut_kernel h,finrank_span_singleton n,Module.finrank_fintype_fun_eq_card,h.card] at a
  omega

lemma quotient_dimension {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {M N : Submodule (ZMod 2) E} (l : N ≤ M) :
    finrank 𝔽 (↥M ⧸ N.comap M.subtype) + finrank 𝔽 N = finrank 𝔽 M := by
  have a := Submodule.finrank_quotient_add_finrank (N.comap M.subtype)
  have b : finrank 𝔽 (N.comap M.subtype) = finrank 𝔽 N := by
    rw [← Submodule.finrank_map_subtype_eq M,Submodule.map_comap_subtype,inf_eq_right.mpr l]
  rwa [b] at a

theorem surface_bound (h : G.IsSRGWith 99 14 1 2) :
    finrank (ZMod 2) (paritySpace G) + finrank (ZMod 2) (firstClasses G) ≤
      253 + finrank (ZMod 2) (secondClasses G) := by
  have a := quotient_dimension (cuts_first h)
  have b := quotient_dimension (perimeters_second h)
  have c := image_dimension (edgeChains G) (perimeter G)
  have d := commuting_dimension h
  have e := even_dimension h
  change finrank 𝔽 ((edgeChains G).map (perimeter G)) + finrank 𝔽 (firstCocycles G) = _ at c
  rw [← cocycles_balanced h,← parity_even] at d
  rw [cut_dimension h] at a
  rw [edge_dimension h] at c
  unfold firstClasses secondClasses
  omega

theorem square_surface_bound (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + finrank (ZMod 2) (firstClasses G) ≤
      253 + finrank (ZMod 2) (secondClasses G) := by
  have a := parity_dimension G
  have b := surface_bound h
  omega

theorem surface_classes (h : G.IsSRGWith 99 14 1 2) :
    35 + finrank (ZMod 2) (firstClasses G) ≤ finrank (ZMod 2) (secondClasses G) := by
  have a := (edge_gap_bounds h).2.2.2
  have b := square_surface_bound h
  omega

end Conway99.Correspondence
