module

public import Conway99.KernelLoad
public import Conway99.EdgeNine
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X : Matrix V V ℚ} {x y u v z : V} {I : Type*}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V

structure ClosedPolygons (G : _root_.SimpleGraph V) (w : V → V → I → ℚ) : Prop where
  symm : ∀ x y, w x y = w y x
  edge : ∀ ⦃x y⦄, ¬ G.Adj x y → w x y = 0
  triangle : ∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → G.Adj z x → w x y + w y z + w z x = 0
  square : ∀ ⦃x u y v⦄, circuit G x u y v → w x u + w u y + w y v + w v x = 0

def component (w : V → V → I → ℚ) (i : I) : Matrix V V ℚ := Matrix.of fun x y => w x y i

omit [DecidableEq V] in
lemma shift_adjacent (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm)
    (o : ∀ ⦃x y⦄, ¬ G.Adj x y → X x y = 0) (a : G.Adj x y) (b : G.Adj y z) (c : G.Adj z x) :
    shift G X x y = X x y + X y z + X z x := by
  have m : ∀ t, G.Adj x t → G.Adj t y → t = z := fun t p q => by
    have e := h.of_adj x y a
    rw [Fintype.card_eq_one_iff] at e
    obtain ⟨r,f⟩ := e
    have i := f ⟨t,p,q.symm⟩
    have j := f ⟨z,c.symm,b⟩
    exact congrArg Subtype.val (i.trans j.symm)
  have l : (A * X) x y = X y z := by
    rw [Matrix.mul_apply,sum_eq_single z]
    · rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_left c.symm,one_mul,s.apply y z]
    · intro t _ n
      rw [_root_.SimpleGraph.adjMatrix_apply]
      split_ifs with p
      · rw [one_mul]
        exact o fun q => n (m t p q)
      rw [zero_mul]
    · simp
  have r : (X * A) x y = X z x := by
    rw [Matrix.mul_apply,sum_eq_single z]
    · rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_left b.symm,mul_one,s.apply x z]
    · intro t _ n
      rw [_root_.SimpleGraph.adjMatrix_apply]
      split_ifs with p
      · rw [mul_one]
        exact o fun q => n (m t q p)
      rw [mul_zero]
    · simp
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,l,r]
  ring

lemma far_vertex (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    ∃ z, (x ≠ z ∧ ¬ G.Adj x z) ∧ y ≠ z ∧ ¬ G.Adj y z := by
  by_contra! p
  have c : (univ : Finset V) ⊆
      insert x (insert y (G.neighborFinset x ∪ G.neighborFinset y)) := by
    intro z _
    simp only [mem_insert,mem_union,_root_.SimpleGraph.mem_neighborFinset]
    by_cases a : x = z
    · exact .inl a.symm
    by_cases b : G.Adj x z
    · exact .inr (.inr (.inl b))
    by_cases e : y = z
    · exact .inr (.inl e.symm)
    exact .inr (.inr (.inr (p z ⟨a,b⟩ e)))
  have a := card_le_card c
  have b := card_insert_le x (insert y (G.neighborFinset x ∪ G.neighborFinset y))
  have e := card_insert_le y (G.neighborFinset x ∪ G.neighborFinset y)
  have f := card_union_le (G.neighborFinset x) (G.neighborFinset y)
  rw [card_univ,h.card] at a
  rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq,h.regular.degree_eq] at f
  omega

theorem polygons_iff (h : G.IsSRGWith 99 14 1 2) (w : V → V → I → ℚ) :
    ClosedPolygons G w ↔ ∀ i, component w i ∈ edgeKernel G := by
  constructor
  · intro p i
    let M := component w i
    have s : M.IsSymm := by
      ext x y
      exact congrFun (p.symm y x) i
    have o : ∀ ⦃x y⦄, ¬ G.Adj x y → M x y = 0 := fun x y a => congrFun (p.edge a) i
    have d : ∀ x, M x x = 0 := fun x => o (G.loopless.irrefl x)
    have e : ∀ x y, x ≠ y → shift G M x y = 0 := by
      intro x y n
      by_cases a : G.Adj x y
      · obtain ⟨⟨z,q⟩,_⟩ := Fintype.card_eq_one_iff.mp (h.of_adj x y a)
        have b : G.Adj y z := q.2
        have c : G.Adj z x := q.1.symm
        rw [shift_adjacent h s o a b c]
        exact congrFun (p.triangle a b c) i
      · obtain ⟨u,v,b,q,r,k,l,_⟩ := two_parents h n a
        have c : circuit G x u y v := ⟨n,b,q,r.symm,l,k.symm⟩
        rw [shift_square h ⟨s,fun _ _ _ f => o f⟩ c]
        exact congrFun (p.square c) i
    let g (x : V) := ∑ y, M x y
    have t : A * shift G M - shift G M * A = (2 : ℚ) • (J * M - M * J) := by
      have q := adjMatrix_sq_rat h
      have a : A * (A * M + M * A + M) - (A * M + M * A + M) * A =
          (A * A + A) * M - M * (A * A + A) := by noncomm_ring
      rw [shift_apply,a,q]
      simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.smul_mul,
        Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
      module
    have k : ∀ x y, x ≠ y → ¬ G.Adj x y → g x = g y := by
      intro x y n a
      have b := congrFun (congrFun t x) y
      have l : (A * shift G M) x y = 0 := by
        rw [Matrix.mul_apply]
        refine sum_eq_zero fun j _ => ?_
        by_cases f : j = y
        · subst j
          rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_right a,zero_mul]
        rw [e j y f,mul_zero]
      have r : (shift G M * A) x y = 0 := by
        rw [Matrix.mul_apply]
        refine sum_eq_zero fun j _ => ?_
        by_cases f : x = j
        · subst j
          rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_right a,mul_zero]
        rw [e x j f,zero_mul]
      have c : (J * M) x y = g y := by
        simp only [Matrix.mul_apply,onesMatrix,Matrix.of_apply,one_mul,g]
        exact sum_congr rfl fun j _ => s.apply y j
      have m : (M * J) x y = g x := by
        simp only [Matrix.mul_apply,onesMatrix,Matrix.of_apply,mul_one,g]
      rw [Matrix.sub_apply,l,r,Matrix.smul_apply,Matrix.sub_apply,c,m,smul_eq_mul] at b
      linarith
    have q : ∀ x y, g x = g y := by
      intro x y
      obtain ⟨z,a,b⟩ := far_vertex h x y
      exact (k x z a.1 a.2).trans (k y z b.1 b.2).symm
    have r (x : V) : shift G M x x = 2 * g x := by
      have a : (M * A) x x = g x := by
        rw [Matrix.mul_apply]
        refine sum_congr rfl fun j _ => ?_
        rw [_root_.SimpleGraph.adjMatrix_apply]
        split_ifs with f
        · rw [mul_one]
        rw [mul_zero,o fun t => f t.symm]
      rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj (G := G) s,a,d,add_zero]
      ring
    have a : (∑ x, g x) = (M * A).trace := by
      rw [Matrix.trace]
      refine sum_congr rfl fun x _ => ?_
      rw [diag_apply,Matrix.mul_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [_root_.SimpleGraph.adjMatrix_apply]
      split_ifs with f
      · rw [mul_one]
      rw [mul_zero,o fun t => f t.symm]
    have b : (shift G M * A).trace = 0 := by
      rw [Matrix.trace]
      refine sum_eq_zero fun x _ => ?_
      rw [diag_apply,Matrix.mul_apply]
      refine sum_eq_zero fun j _ => ?_
      by_cases f : x = j
      · subst j
        rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_right (G.loopless.irrefl x),mul_zero]
      rw [e x j f,zero_mul]
    have c : (shift G M * A).trace = 3 * ∑ x, g x := by
      have f : (M * J).trace = ∑ x, g x := by
        simp only [Matrix.trace,diag_apply,Matrix.mul_apply,onesMatrix,Matrix.of_apply,mul_one,g]
      have t : M.trace = 0 := sum_eq_zero fun x _ => d x
      rw [shift_apply,Matrix.add_mul,Matrix.add_mul,trace_add,trace_add,trace_mul_cycle,
        Matrix.mul_assoc M A A,trace_mul_comm (A * A) M,adjMatrix_sq_rat h]
      simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_add,trace_sub,
        trace_smul,smul_eq_mul,t,f,← a]
      ring
    have n (x : V) : g x = 0 := by
      have i : (∑ y, g y) = 99 * g x := by
        rw [sum_congr rfl fun y _ => q y x,sum_const,card_univ,h.card,nsmul_eq_mul]
        norm_num
      linarith
    refine ⟨⟨s,fun x y _ f => o f⟩,LinearMap.mem_ker.mpr ?_⟩
    ext x y
    by_cases f : x = y
    · subst y
      change shift G M x x = 0
      rw [r,n,mul_zero]
    exact e x y f
  · intro p
    have s (i : I) (x y : V) : w x y i = w y x i := Matrix.IsSymm.apply (p i).1.1 y x
    refine ⟨fun x y => funext fun i => s i x y,fun x y a => funext fun i => ?_,
      fun x y z a b c => funext fun i => ?_,fun x u y v q => funext fun i => ?_⟩
    · by_cases n : x = y
      · subst y
        exact (edge_diagonal h (p i) x).1
      exact (p i).1.2 n a
    · exact edge_triangle h (p i) a c.symm b
    · exact kernel_square h (p i) q

omit [Fintype V] [DecidableEq V] in
lemma component_direction [Fintype I] (w : V → V → I → ℚ) (a : I → ℚ) :
    (∑ i, a i • component w i) = Matrix.of fun x y => a ⬝ᵥ w x y := by
  ext x y
  simp [Matrix.sum_apply,component,dotProduct]

lemma direction_kernel [Fintype I] (h : G.IsSRGWith 99 14 1 2) {w : V → V → I → ℚ}
    (p : ClosedPolygons G w) (a : I → ℚ) :
    (Matrix.of fun x y => a ⬝ᵥ w x y) ∈ edgeKernel G := by
  rw [← component_direction]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((polygons_iff h w).mp p i)

def momentTensor [Fintype I] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → I → ℚ) (r : G.Dart → ℚ) : Matrix I I ℚ :=
  ∑ c : G.Dart, r c • vecMulVec (w c.fst c.snd) (w c.fst c.snd)

omit [DecidableEq V] in
lemma moment_direction [Fintype I] (w : V → V → I → ℚ) (r : G.Dart → ℚ) (a : I → ℚ) :
    a ⬝ᵥ (momentTensor G w r *ᵥ a) = ∑ c : G.Dart, r c * (a ⬝ᵥ w c.fst c.snd)^2 := by
  rw [momentTensor,sum_mulVec,dotProduct_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [smul_mulVec,dotProduct_smul,vecMulVec_mulVec,smul_eq_mul]
  simp only [dotProduct_smul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
  rw [dotProduct_comm (w c.fst c.snd) a]
  ring

theorem load_tensor [Fintype I] (h : G.IsSRGWith 99 14 1 2) {w : V → V → I → ℚ}
    (p : ClosedPolygons G w) (a : I → ℚ) :
    a ⬝ᵥ (momentTensor G w (relationLoad h) *ᵥ a) ≤
      2 * (a ⬝ᵥ (momentTensor G w 1 *ᵥ a)) := by
  rw [moment_direction,moment_direction]
  simpa only [Pi.one_apply,one_mul,Matrix.of_apply] using
    relation_energy h (direction_kernel h p a)

theorem vertex_tensor [Fintype I] (h : G.IsSRGWith 99 14 1 2) {w : V → V → I → ℚ}
    (p : ClosedPolygons G w) (x : V) (a : I → ℚ) :
    60 * ∑ y, (a ⬝ᵥ w x y)^2 ≤ ∑ z, ∑ y, (a ⬝ᵥ w z y)^2 :=
  kernel_spread h (direction_kernel h p a) x

theorem polygon_dimension [Fintype I] (h : G.IsSRGWith 99 14 1 2) {w : V → V → I → ℚ}
    (p : ClosedPolygons G w)
    (s : Submodule.span ℚ {v | ∃ x y, w x y = v} = ⊤) :
    Fintype.card I ≤ Module.finrank ℚ (edgeKernel G) := by
  classical
  let f (i : I) : edgeKernel G := ⟨component w i,(polygons_iff h w).mp p i⟩
  have l : LinearIndependent ℚ f := by
    rw [Fintype.linearIndependent_iff]
    intro a e
    have z : (∑ i, a i • component w i) = 0 := by
      have t := congrArg (Submodule.subtype _) e
      simpa [f] using t
    rw [component_direction] at z
    have q (v : I → ℚ) : a ⬝ᵥ v = 0 := by
      have m : v ∈ Submodule.span ℚ {v | ∃ x y, w x y = v} := s ▸ Submodule.mem_top
      induction m using Submodule.span_induction with
      | mem v m =>
          obtain ⟨x,y,rfl⟩ := m
          exact congrFun (congrFun z x) y
      | zero => exact dotProduct_zero a
      | add u v _ _ c d => rw [dotProduct_add,c,d,add_zero]
      | smul r v _ c => rw [dotProduct_smul,c,smul_zero]
    intro i
    simpa using q (Pi.single i 1)
  exact l.fintype_card_le_finrank

theorem polygon_nine [Fintype I] (h : G.IsSRGWith 99 14 1 2) {w : V → V → I → ℚ}
    (p : ClosedPolygons G w)
    (s : Submodule.span ℚ {v | ∃ x y, w x y = v} = ⊤) : Fintype.card I ≤ 9 :=
  (polygon_dimension h p s).trans (edge_nine h)

theorem polygon_exists (h : G.IsSRGWith 99 14 1 2) :
    ∃ w : V → V → Fin (Module.finrank ℚ (edgeKernel G)) → ℚ,
      ClosedPolygons G w ∧ Submodule.span ℚ {v | ∃ x y, w x y = v} = ⊤ := by
  let b := Module.finBasis ℚ (edgeKernel G)
  let w (x y : V) (i : Fin (Module.finrank ℚ (edgeKernel G))) : ℚ := (b i).val x y
  refine ⟨w,(polygons_iff h w).mpr fun i => (b i).property,?_⟩
  by_contra n
  obtain ⟨f,m,q⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr n)
  apply m
  let a (i : Fin (Module.finrank ℚ (edgeKernel G))) : ℚ := f (Pi.single i 1)
  have e (v : Fin (Module.finrank ℚ (edgeKernel G)) → ℚ) : f v = ∑ i, v i * a i := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum,map_smul,smul_eq_mul,a]
  have z : (∑ i, a i • b i) = 0 := by
    apply Subtype.ext
    ext x y
    have t : f (w x y) = 0 := q (Submodule.subset_span ⟨x,y,rfl⟩)
    rw [e] at t
    simpa [Matrix.sum_apply,w,mul_comm] using t
  have c := Fintype.linearIndependent_iff.mp b.linearIndependent a z
  apply LinearMap.ext
  intro v
  rw [e]
  simp [c]

end Conway99.Correspondence
